#include "vitro.hpp"
#include "swutil.hpp"

#include <hyprland/src/Compositor.hpp>
#include <hyprland/src/animation/AnimationManager.hpp>
#include <hyprland/src/config/shared/actions/ConfigActions.hpp>
#include <hyprland/src/desktop/state/FocusState.hpp>
#include <hyprland/src/desktop/state/LayerState.hpp>
#include <hyprland/src/desktop/state/ViewHitTester.hpp>
#include <hyprland/src/desktop/state/WindowState.hpp>
#include <hyprland/src/desktop/view/window/Window.hpp>
#include <hyprland/src/desktop/view/window/WindowBackend.hpp>
#include <hyprland/src/desktop/view/window/WindowGroupMembership.hpp>
#include <hyprland/src/desktop/view/window/WindowPresentation.hpp>
#include <hyprland/src/helpers/DeformableMesh.hpp>
#include <hyprland/src/input/Keys.hpp>
#include <hyprland/src/layout/LayoutManager.hpp>
#include <hyprland/src/layout/target/Target.hpp>
#include <hyprland/src/managers/fullscreen/FullscreenController.hpp>
#include <hyprland/src/managers/input/InputManager.hpp>
#include <hyprland/src/output/Monitor.hpp>
#include <hyprland/src/pointer/cursor/CursorShapeOverrideController.hpp>
#include <hyprland/src/protocols/LayerShell.hpp>
#include <hyprland/src/render/Context.hpp>
#include <hyprland/src/render/OpenGL.hpp>
#include <hyprland/src/render/Renderer.hpp>
#include <hyprland/src/state/MonitorState.hpp>
#include <hyprland/src/workspace/HLWorkspace.hpp>

#include <cairo/cairo.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <string>
#include <vector>

using namespace vitro;

// Magnetic Liquid Window Fusion & Shared-Divider Groups (co-designed with Claude Opus 5.6).
//
// Core invariants:
//   * Binary split tree (`SFuseGroup`, up to 8 leaves / 15 nodes, explicit `used` flag, stable uint64_t group ID).
//   * Outer-box integer layout (`aw = round((W - gap) * ratio)`, `bw = W - gap - aw`): 0.0 px seam error.
//   * Approach & liquid metaball bridge:
//       - <= 96 px: warm glowing outlines & facing liquid bulges.
//       - <= 44 px: concave elliptical-tangent liquid metaball neck snaps across gap.
//       - >  68 px: hysteresis break releases neck cleanly.
//       - One clear rule: if the liquid neck is connected, releasing fuses.
//   * Zero per-frame texture uploads: ~384-vertex mesh + ONE static 256x1 RGBA ramp texture.
//   * True occlusion clipping in `backdrop = false`: `ctx.saveDrawState()` + `ctx.m_data.damage = clip` for borders,
//     `.damage = &clip` for rects & meshes; rim is cut cleanly along the neck contact span so liquid flows seamlessly!
//   * Shared-divider live resize via `Pointer::Cursor::overrideController`, stock-hyprbars defense, configure pacing,
//     same-axis nesting preservation, double-click 50/50 reset, and middle-click seam cut.

namespace {
    constexpr double   APPROACH_DIST   = 96.0;
    constexpr double   NECK_FORM_DIST  = 44.0;
    constexpr double   NECK_BREAK_DIST = 68.0;
    constexpr double   PULL_BREAK_DIST = 56.0;
    constexpr double   ARM_SPEED_MAX   = 950.0;
    constexpr double   ARM_SLOW_MS     = 65.0;
    constexpr double   INTERIOR_MS     = 100.0;
    constexpr double   SEAM_HIT_PAD    = 3.5;
    constexpr double   HANDLE_W        = 88.0;
    constexpr double   HANDLE_H        = 17.0;
    constexpr double   HANDLE_PAD      = 12.0;
    constexpr double   MIN_LEAF_W      = 120.0;
    constexpr double   MIN_LEAF_H      = 80.0;
    constexpr uint32_t BTN_LEFT_CODE   = 272;
    constexpr uint32_t BTN_MIDDLE_CODE = 274;
    constexpr uint32_t K_LSHIFT        = 42;
    constexpr uint32_t K_RSHIFT        = 54;
    constexpr uint32_t K_LMETA         = 125;
    constexpr uint32_t K_RMETA         = 126;

    // Small fixed-capacity leaf list (avoids heap allocations inside tick/render hot paths).
    struct SLeafList {
        std::array<int8_t, 8> data{};
        int                   n = 0;
        void                  push(int8_t v) {
            if (n < 8)
                data[n++] = v;
        }
        int8_t*       begin() { return data.data(); }
        int8_t*       end() { return data.data() + n; }
        const int8_t* begin() const { return data.data(); }
        const int8_t* end() const { return data.data() + n; }
    };

    double fuseGapPx(const CManager& mgr) {
        if (mgr.m_opt.fuseGap > 0)
            return (double)mgr.m_opt.fuseGap;
        return std::max(2.0, std::round(gapInPx()));
    }

    CBox workAreaInset(const PHLMONITOR& mon) {
        const CBox  wa = swu::workArea(mon);
        const SGaps go = gapOutPx();
        return CBox{
            std::round(wa.x + go.left),
            std::round(wa.y + go.top),
            std::max(200.0, std::round(wa.w - go.left - go.right)),
            std::max(160.0, std::round(wa.h - go.top - go.bottom)),
        };
    }

    PHLMONITOR monitorAtPoint(Vec2 pt) {
        for (const auto& m : State::monitorState()->monitors()) {
            if (!m)
                continue;
            if (pt.x >= m->m_position.x && pt.x < m->m_position.x + m->m_size.x &&
                pt.y >= m->m_position.y && pt.y < m->m_position.y + m->m_size.y)
                return m;
        }
        return nullptr;
    }

    bool windowFixedSize(const PHLWINDOW& w) {
        const auto mn = w->minSize();
        const auto mx = w->maxSize();
        if (!mn || !mx)
            return false;
        return (mx->x > 0 && std::abs(mx->x - mn->x) < 2.0) || (mx->y > 0 && std::abs(mx->y - mn->y) < 2.0);
    }

    bool windowEligibleBase(const CManager& mgr, const PHLWINDOW& w) {
        if (!w || !w->mapped() || w->isHidden() || !w->isFloating())
            return false;
        if (Fullscreen::controller()->isFullscreen(w))
            return false;
        if (w->m_state & Desktop::View::WINDOW_STATE_PINNED)
            return false;
        if (w->grouping().group())
            return false;
        if (windowFixedSize(w))
            return false;
        if (const auto* s = const_cast<CManager&>(mgr).find(w); s && (s->widget || s->boxed || s->parked || s->dead))
            return false;
        return true;
    }

    Vec2 leafMinOuter(const PHLWINDOW& w) {
        double mw = MIN_LEAF_W, mh = MIN_LEAF_H;
        if (w) {
            if (const auto mn = w->minSize()) {
                mw = std::max(mw, mn->x);
                mh = std::max(mh, mn->y);
            }
            const auto res = w->getFullWindowReservedArea();
            mw += res.topLeft.x + res.bottomRight.x;
            mh += res.topLeft.y + res.bottomRight.y;
        }
        return {std::ceil(mw), std::ceil(mh)};
    }

    bool isLeaf(const CManager::SFuseNode& n) {
        return n.used && n.a < 0;
    }

    int8_t allocNode(CManager::SFuseGroup& g) {
        for (int8_t i = 0; i < (int8_t)g.n.size(); ++i) {
            if (!g.n[i].used) {
                g.n[i]      = CManager::SFuseNode{};
                g.n[i].used = true;
                return i;
            }
        }
        return -1;
    }

    void clearNode(CManager::SFuseNode& n) {
        n = CManager::SFuseNode{};
    }

    int findGroupIdx(const CManager& mgr, uint64_t id) {
        if (id == 0)
            return -1;
        for (int i = 0; i < (int)mgr.fuse.groups.size(); ++i)
            if (mgr.fuse.groups[i].id == id)
                return i;
        return -1;
    }

    int countLeaves(const CManager::SFuseGroup& g, int8_t idx) {
        if (idx < 0 || !g.n[idx].used)
            return 0;
        const auto& n = g.n[idx];
        if (n.a < 0)
            return 1;
        return countLeaves(g, n.a) + countLeaves(g, n.b);
    }

    Vec2 subtreeMinOuter(const CManager::SFuseGroup& g, int8_t idx, double gap) {
        if (idx < 0 || !g.n[idx].used)
            return {MIN_LEAF_W, MIN_LEAF_H};
        const auto& n = g.n[idx];
        if (n.a < 0)
            return leafMinOuter(n.win.lock());
        const Vec2 ma = subtreeMinOuter(g, n.a, gap);
        const Vec2 mb = subtreeMinOuter(g, n.b, gap);
        if (n.vert)
            return {ma.x + mb.x + gap, std::max(ma.y, mb.y)};
        return {std::max(ma.x, mb.x), ma.y + mb.y + gap};
    }

    void collectLeaves(const CManager::SFuseGroup& g, int8_t idx, SLeafList& out) {
        if (idx < 0 || !g.n[idx].used)
            return;
        const auto& n = g.n[idx];
        if (n.a < 0) {
            out.push(idx);
            return;
        }
        collectLeaves(g, n.a, out);
        collectLeaves(g, n.b, out);
    }

    // Exact integer outer-box layout down the binary split tree.
    void layoutSubtree(CManager::SFuseGroup& g, int8_t idx, const CBox& box, double gap) {
        if (idx < 0 || !g.n[idx].used)
            return;
        auto& n = g.n[idx];
        n.box   = CBox{std::round(box.x), std::round(box.y), std::max(1.0, std::round(box.w)), std::max(1.0, std::round(box.h))};
        if (n.a < 0)
            return;

        const Vec2 ma = subtreeMinOuter(g, n.a, gap);
        const Vec2 mb = subtreeMinOuter(g, n.b, gap);

        if (n.vert) {
            const double avail = std::max(2.0, n.box.w - gap);
            double       minA  = ma.x;
            double       minB  = mb.x;
            if (minA + minB > avail) {
                const double s = avail / std::max(1.0, minA + minB);
                minA *= s;
                minB *= s;
            }
            const double hi = std::max(minA, avail - minB);
            const double aw = std::round(std::clamp(avail * n.ratio, minA, hi));
            const double bw = std::max(1.0, avail - aw);
            n.ratio         = std::clamp(aw / avail, 0.05, 0.95);
            layoutSubtree(g, n.a, CBox{n.box.x, n.box.y, aw, n.box.h}, gap);
            layoutSubtree(g, n.b, CBox{n.box.x + aw + gap, n.box.y, bw, n.box.h}, gap);
        } else {
            const double avail = std::max(2.0, n.box.h - gap);
            double       minA  = ma.y;
            double       minB  = mb.y;
            if (minA + minB > avail) {
                const double s = avail / std::max(1.0, minA + minB);
                minA *= s;
                minB *= s;
            }
            const double hi = std::max(minA, avail - minB);
            const double ah = std::round(std::clamp(avail * n.ratio, minA, hi));
            const double bh = std::max(1.0, avail - ah);
            n.ratio         = std::clamp(ah / avail, 0.05, 0.95);
            layoutSubtree(g, n.a, CBox{n.box.x, n.box.y, n.box.w, ah}, gap);
            layoutSubtree(g, n.b, CBox{n.box.x, n.box.y + ah + gap, n.box.w, bh}, gap);
        }
    }

    // Clamp/shift group outer box inside work area inset by gaps_out. Returns false if mins cannot fit.
    bool clampOuterToWorkArea(CBox& outer, const Vec2& minSz, const CBox& wa) {
        if (minSz.x > wa.w + 1.0 || minSz.y > wa.h + 1.0)
            return false;
        outer.w = std::round(std::clamp(outer.w, minSz.x, wa.w));
        outer.h = std::round(std::clamp(outer.h, minSz.y, wa.h));
        outer.x = std::round(std::clamp(outer.x, wa.x, wa.x + wa.w - outer.w));
        outer.y = std::round(std::clamp(outer.y, wa.y, wa.y + wa.h - outer.h));
        return true;
    }

    CBox outerToClient(const PHLWINDOW& w, const CBox& outer) {
        const auto   res = w->getFullWindowReservedArea();
        const double cw  = std::max(60.0, std::round(outer.w - res.topLeft.x - res.bottomRight.x));
        const double ch  = std::max(40.0, std::round(outer.h - res.topLeft.y - res.bottomRight.y));
        return CBox{std::round(outer.x + res.topLeft.x), std::round(outer.y + res.topLeft.y), cw, ch};
    }

    void commitLeafAnimated(CManager::SFuseNode& n) {
        const auto w = n.win.lock();
        if (!w || !w->mapped())
            return;
        const auto t = w->layoutTarget();
        if (!t)
            return;
        const CBox cbox = outerToClient(w, n.box);
        if (g_layoutManager)
            g_layoutManager->setTargetGeom(cbox, t);
        else
            t->setPositionGlobal(cbox);
        n.sentSz  = {cbox.w, cbox.h};
        n.sentAt  = Clock::now();
        n.hasSent = true;
    }

    void commitLeafLive(CManager::SFuseNode& n, const Clock::time_point& now, bool forceConfigure) {
        const auto w = n.win.lock();
        if (!w || !w->mapped())
            return;
        const auto t = w->layoutTarget();
        if (!t)
            return;
        const CBox cbox = outerToClient(w, n.box);

        bool sendCfg = forceConfigure;
        if (!sendCfg) {
            const Vector2D rep      = w->backend().reportedSize();
            const bool     caughtUp = !n.hasSent || (std::abs(rep.x - n.sentSz.x) < 2.5 && std::abs(rep.y - n.sentSz.y) < 2.5);
            const double   ageMs    = n.hasSent ? std::chrono::duration<double, std::milli>(now - n.sentAt).count() : 999.0;
            const bool     szDiff   = !n.hasSent || std::abs(cbox.w - n.sentSz.x) >= 1.0 || std::abs(cbox.h - n.sentSz.y) >= 1.0;
            if (szDiff && (caughtUp || ageMs >= 50.0))
                sendCfg = true;
        }

        const uint8_t flags = sendCfg ? 0 : Layout::TARGET_UPDATE_NO_CLIENT_CONFIGURE;
        t->setPositionGlobal(cbox, flags);
        t->warpPositionSize();
        if (sendCfg) {
            n.sentSz  = {cbox.w, cbox.h};
            n.sentAt  = now;
            n.hasSent = true;
        }
    }

    void commitLeafMove(CManager::SFuseNode& n, bool finalCommit) {
        const auto w = n.win.lock();
        if (!w || !w->mapped())
            return;
        const auto t = w->layoutTarget();
        if (!t)
            return;
        const CBox    cbox  = outerToClient(w, n.box);
        const uint8_t flags = finalCommit ? 0 : Layout::TARGET_UPDATE_NO_CLIENT_CONFIGURE;
        t->setPositionGlobal(cbox, flags);
        t->warpPositionSize();
    }

    CBox seamBoxOf(const CManager::SFuseGroup& g, int8_t idx, double gap) {
        const auto& n = g.n[idx];
        const auto& a = g.n[n.a];
        if (n.vert)
            return CBox{a.box.x + a.box.w, n.box.y, gap, n.box.h};
        return CBox{n.box.x, a.box.y + a.box.h, n.box.w, gap};
    }

    // Same-axis nesting preservation: dragging A|B when B=[B1|B2] holds B2's width until B1 hits min, then pushes B2.
    void preserveSameAxisChild(CManager::SFuseGroup& g, int8_t childIdx, bool vert, bool keepNearStart,
                               double oldChildExt, double newChildExt, double gap) {
        if (childIdx < 0 || !g.n[childIdx].used || isLeaf(g.n[childIdx]))
            return;
        auto& c = g.n[childIdx];
        if (c.vert != vert)
            return;
        const double oldAvail = std::max(2.0, oldChildExt - gap);
        const double newAvail = std::max(2.0, newChildExt - gap);
        const Vec2   mA       = subtreeMinOuter(g, c.a, gap);
        const Vec2   mB       = subtreeMinOuter(g, c.b, gap);
        const double minA     = vert ? mA.x : mA.y;
        const double minB     = vert ? mB.x : mB.y;

        if (keepNearStart) {
            const double keepA = oldAvail * c.ratio;
            const double nextA = std::clamp(keepA, minA, std::max(minA, newAvail - minB));
            c.ratio            = std::clamp(nextA / newAvail, 0.05, 0.95);
        } else {
            const double keepB = oldAvail * (1.0 - c.ratio);
            const double nextB = std::clamp(keepB, minB, std::max(minB, newAvail - minA));
            c.ratio            = std::clamp((newAvail - nextB) / newAvail, 0.05, 0.95);
        }
    }

    CBox boxUnion(const CBox& a, const CBox& b) {
        if (a.w <= 0 || a.h <= 0)
            return b;
        if (b.w <= 0 || b.h <= 0)
            return a;
        const double x0 = std::min(a.x, b.x);
        const double y0 = std::min(a.y, b.y);
        const double x1 = std::max(a.x + a.w, b.x + b.w);
        const double y1 = std::max(a.y + a.h, b.y + b.h);
        return CBox{x0, y0, x1 - x0, y1 - y0};
    }

    CBox visualSubtreeBox(const CManager::SFuseGroup& g, int8_t idx) {
        if (idx < 0 || idx >= (int8_t)g.n.size() || !g.n[idx].used)
            return {};
        const auto& n = g.n[idx];
        if (isLeaf(n)) {
            if (const auto w = n.win.lock(); w && w->mapped())
                return visualOuterBoxOf(w);
            return n.box;
        }
        return boxUnion(visualSubtreeBox(g, n.a), visualSubtreeBox(g, n.b));
    }

    bool isAncestorNode(const CManager::SFuseGroup& g, int8_t anc, int8_t node) {
        int8_t cur = node;
        while (cur >= 0 && cur < (int8_t)g.n.size()) {
            if (cur == anc)
                return true;
            cur = g.n[cur].parent;
        }
        return false;
    }

    void pushQuad(std::vector<SMeshRenderVertex>& v, const CBox& ext,
                  Vec2 p0, Vec2 p1, Vec2 p2, Vec2 p3,
                  Vec2 u0, Vec2 u1, Vec2 u2, Vec2 u3) {
        const double invW = 1.0 / std::max(1e-4, ext.w);
        const double invH = 1.0 / std::max(1e-4, ext.h);
        auto         V    = [&](Vec2 p, Vec2 uv) {
            SMeshRenderVertex o;
            o.x = (float)((p.x - ext.x) * invW);
            o.y = (float)((p.y - ext.y) * invH);
            o.u = (float)uv.x;
            o.v = (float)uv.y;
            return o;
        };
        const auto a = V(p0, u0), b = V(p3, u3), c = V(p1, u1), d = V(p2, u2);
        v.push_back(a);
        v.push_back(b);
        v.push_back(c);
        v.push_back(c);
        v.push_back(b);
        v.push_back(d);
    }

    // Concave elliptical-tangent liquid metaball neck mesh (signed outward normals + curvature-clamped halo).
    // Returns the contact span `[contact0, contact1]` along the wall axis so the border pass can melt into it seamlessly!
    void buildLiquidNeckMesh(std::vector<SMeshRenderVertex>& v, const CBox& ext,
                             bool verticalGap, double wall0, double wall1, double s0, double s1,
                             double neckP, double scale, double* contact0Out = nullptr, double* contact1Out = nullptr) {
        const double g  = wall1 - wall0;
        const double Hs = s1 - s0;
        if (g <= 0.5 || Hs <= 6.0 || neckP <= 0.005)
            return;

        const double xm    = (wall0 + wall1) * 0.5;
        const double ym    = (s0 + s1) * 0.5;
        const double H2    = Hs * 0.5;
        const double rx    = std::max(1.0, g * 0.5);
        const double ry    = std::clamp(rx, 1.5, std::max(1.5, H2 * 0.68));
        const double maxHm = std::max(1.5, H2 - ry);
        // Smooth growth from a delicate molten filament up to the full shared edge
        const double hm = vitro::lerp(std::min(maxHm, 2.0), maxHm, std::clamp(neckP, 0.0, 1.0));
        // Curvature radius clamp: strictly prevents outward offset from folding past the center of curvature
        const double kCurv = std::min((rx * rx) / std::max(0.5, ry), (ry * ry) / std::max(0.5, rx));
        const double gw    = std::clamp(0.85 * kCurv, 2.0, 14.0);

        if (contact0Out)
            *contact0Out = ym - hm - ry;
        if (contact1Out)
            *contact1Out = ym + hm + ry;

        auto toPt = [&](double alongGap, double alongSpan) -> Vec2 {
            if (verticalGap)
                return {alongGap * scale, alongSpan * scale};
            return {alongSpan * scale, alongGap * scale};
        };

        constexpr int SEG = 16;
        auto          sample = [&](int i, Vec2& cPt, Vec2& tPt, Vec2& bPt, Vec2& tOut, Vec2& bOut) {
            const double th = -M_PI * 0.5 + M_PI * ((double)i / SEG);
            const double sn = std::sin(th);
            const double cs = std::cos(th);
            const double u  = xm + rx * sn;
            const double yt = (ym - hm - ry) + ry * cs;
            const double yb = (ym + hm + ry) - ry * cs;

            // Outward unit normal of top curve (rx*sn, ry*cs): tangent = (rx*cs, -ry*sn) -> outward UP/OUT = (-ry*sn, -rx*cs)
            double       ntx = -ry * sn;
            double       nty = -rx * cs;
            const double nl  = std::max(1e-4, std::hypot(ntx, nty));
            ntx /= nl;
            nty /= nl;

            const double gxt = std::clamp(u + ntx * gw, wall0 - 1.0, wall1 + 1.0);
            const double gyt = yt + nty * gw;
            const double gxb = std::clamp(u + ntx * gw, wall0 - 1.0, wall1 + 1.0);
            const double gyb = yb - nty * gw;

            cPt  = toPt(u, ym);
            tPt  = toPt(u, yt);
            bPt  = toPt(u, yb);
            tOut = toPt(gxt, gyt);
            bOut = toPt(gxb, gyb);
        };

        Vec2 pc, pt, pb, pto, pbo;
        sample(0, pc, pt, pb, pto, pbo);
        for (int i = 1; i <= SEG; ++i) {
            Vec2 cc, ct, cb, cto, cbo;
            sample(i, cc, ct, cb, cto, cbo);

            // Core interior (warm molten glass u=0.05 -> bright meniscus rim u=0.50)
            pushQuad(v, ext, pc, cc, ct, pt, {0.05, 0.5}, {0.05, 0.5}, {0.50, 0.5}, {0.50, 0.5});
            pushQuad(v, ext, pc, cc, cb, pb, {0.05, 0.5}, {0.05, 0.5}, {0.50, 0.5}, {0.50, 0.5});
            // Outer warm glow (rim u=0.50 -> transparent edge u=0.99)
            pushQuad(v, ext, pt, ct, cto, pto, {0.50, 0.5}, {0.50, 0.5}, {0.99, 0.5}, {0.99, 0.5});
            pushQuad(v, ext, pb, cb, cbo, pbo, {0.50, 0.5}, {0.50, 0.5}, {0.99, 0.5}, {0.99, 0.5});

            pc  = cc;
            pt  = ct;
            pb  = cb;
            pto = cto;
            pbo = cbo;
        }
    }

    // Two facing liquid surface-tension bulges while approaching (cross-fades smoothly into the neck).
    void buildApproachBulgesMesh(std::vector<SMeshRenderVertex>& v, const CBox& ext,
                                 bool verticalGap, double wall0, double wall1, double s0, double s1,
                                 double strength, double scale) {
        const double g  = wall1 - wall0;
        const double Hs = s1 - s0;
        if (g <= 2.0 || Hs <= 12.0 || strength <= 0.01)
            return;

        const double bulge = std::min(g * 0.36, 17.0 * strength);
        const double gw    = std::min(10.0, g * 0.28 + 2.0);
        auto         toPt  = [&](double alongGap, double alongSpan) -> Vec2 {
            if (verticalGap)
                return {alongGap * scale, alongSpan * scale};
            return {alongSpan * scale, alongGap * scale};
        };

        constexpr int SEG = 14;
        auto          addWallBulge = [&](double wall, double dir) {
            auto ptAt = [&](int i, Vec2& base, Vec2& rim, Vec2& out) {
                const double t  = (double)i / SEG;
                const double y  = vitro::lerp(s0, s1, t);
                const double sn = std::sin(t * M_PI);
                const double b  = bulge * sn * sn;
                base            = toPt(wall, y);
                rim             = toPt(wall + dir * b, y);
                out             = toPt(wall + dir * (b + gw * (0.25 + 0.75 * sn)), y);
            };
            Vec2 pb, pr, po;
            ptAt(0, pb, pr, po);
            for (int i = 1; i <= SEG; ++i) {
                Vec2 cb, cr, co;
                ptAt(i, cb, cr, co);
                pushQuad(v, ext, pb, cb, cr, pr, {0.10, 0.5}, {0.10, 0.5}, {0.50, 0.5}, {0.50, 0.5});
                pushQuad(v, ext, pr, cr, co, po, {0.50, 0.5}, {0.50, 0.5}, {0.99, 0.5}, {0.99, 0.5});
                pb = cb;
                pr = cr;
                po = co;
            }
        };

        addWallBulge(wall0, +1.0);
        addWallBulge(wall1, -1.0);
    }

    bool hasKeyIn(const std::vector<uint32_t>& keys, uint32_t k1, uint32_t k2) {
        for (uint32_t k : keys)
            if (k == k1 || k == k2)
                return true;
        return false;
    }

    bool superModHeld(const CManager& mgr) {
        if (hasKeyIn(mgr.fuse.swallowedKeys, K_LMETA, K_RMETA) || hasKeyIn(mgr.m_snapSwallowed, K_LMETA, K_RMETA))
            return true;
        const auto mods = g_pInputManager ? g_pInputManager->getModsFromAllKBs() : Input::HL_MODIFIER_NONE;
        return (mods & Input::HL_MODIFIER_META) != Input::HL_MODIFIER_NONE;
    }

    bool shiftModHeld(const CManager& mgr) {
        if (hasKeyIn(mgr.fuse.swallowedKeys, K_LSHIFT, K_RSHIFT) || hasKeyIn(mgr.m_snapSwallowed, K_LSHIFT, K_RSHIFT))
            return true;
        const auto mods = g_pInputManager ? g_pInputManager->getModsFromAllKBs() : Input::HL_MODIFIER_NONE;
        return (mods & Input::HL_MODIFIER_SHIFT) != Input::HL_MODIFIER_NONE;
    }

    bool fuseModifierActive(const CManager& mgr) {
        if (mgr.m_opt.fuseMode == 0)
            return false;
        if (mgr.m_opt.fuseMode == 1)
            return true; // "always"
        if (mgr.m_opt.fuseMode == 3)
            return shiftModHeld(mgr);
        return superModHeld(mgr);
    }

    // Damage global logical box expanded by `pad`.
    void damageGlobalBox(const PHLMONITOR& mon, const CBox& b, double pad = 20.0) {
        if (!mon || !g_pHyprRenderer || b.w <= 0 || b.h <= 0)
            return;
        CBox d = b;
        d.expand(pad);
        g_pHyprRenderer->damageBox(d);
    }

    // Damage only the 4 thin outer border strips of a box (never its interior!).
    void damageBoxOutline(const PHLMONITOR& mon, const CBox& o, double B = 18.0) {
        if (!mon || !g_pHyprRenderer || o.w <= 0 || o.h <= 0)
            return;
        g_pHyprRenderer->damageBox(CBox{o.x - B, o.y - B, o.w + 2 * B, 2 * B});
        g_pHyprRenderer->damageBox(CBox{o.x - B, o.y + o.h - B, o.w + 2 * B, 2 * B});
        g_pHyprRenderer->damageBox(CBox{o.x - B, o.y - B, 2 * B, o.h + 2 * B});
        g_pHyprRenderer->damageBox(CBox{o.x + o.w - B, o.y - B, 2 * B, o.h + 2 * B});
    }

    // Compute the global logical box of a fused group's curved liquid-glass grab tab.
    // Sits flush against the OUTSIDE of the top border (`y = outer.y - HANDLE_H - 1`, 0 px overlap onto
    // window headers), flipping to the bottom edge if against the top bar.
    // When `customLeftX` is finite, uses that tracked X (clamped cleanly inside the rounded corners of `outer`).
    CBox groupHandleBox(const CBox& outer, const PHLMONITOR& mon, bool* bottomOut = nullptr, double customLeftX = -1e9) {
        const double w    = std::min(HANDLE_W, std::max(58.0, outer.w * 0.42));
        const double h    = HANDLE_H;
        const double minX = outer.x + 16.0;
        const double maxX = std::max(minX, outer.x + outer.w - w - 16.0);
        const double x    = (customLeftX > -1e8) ? std::round(std::clamp(customLeftX, minX, maxX))
                                                 : std::round(outer.x + (outer.w - w) * 0.5);
        bool         bot  = false;
        if (mon) {
            const CBox wa = workAreaInset(mon);
            if (outer.y - h < wa.y + 2.0 && (outer.y + outer.h + h) <= wa.y + wa.h + 12.0)
                bot = true;
        }
        if (bottomOut)
            *bottomOut = bot;
        const double y = bot ? std::round(outer.y + outer.h + 1.0) : std::round(outer.y - h - 1.0);
        return CBox{x, y, std::round(w), h};
    }

    // Current tracked left-X for group `g`'s grab tab (follows cursor smoothly in X, locked while dragging).
    double groupHandleTrackedX(const CManager& mgr, const CManager::SFuseGroup& g) {
        if (mgr.fuse.handleDragging && mgr.fuse.handleGrpId == g.id)
            return g.outer.x + mgr.fuse.handleDragOffX;
        if (mgr.fuse.handleVisId == g.id && mgr.fuse.handleXInit)
            return mgr.fuse.handleX.v;
        return -1e9;
    }

    // Header proximity zone that reveals the curved grab tab (covers all top headers of the group + the tab area).
    CBox groupHeaderRevealZone(const CBox& outer, const PHLMONITOR& mon, bool alreadyOpen) {
        bool         bot = false;
        (void)groupHandleBox(outer, mon, &bot);
        const double extra = alreadyOpen ? 16.0 : 0.0;
        if (!bot) {
            // Above top border (covering tab) down through the titlebar header (~44px)
            return CBox{outer.x - 8.0, outer.y - HANDLE_H - 12.0 - extra, outer.w + 16.0, HANDLE_H + 56.0 + 2.0 * extra};
        }
        return CBox{outer.x - 8.0, outer.y + outer.h - 44.0 - extra, outer.w + 16.0, HANDLE_H + 56.0 + 2.0 * extra};
    }

    void damageGroupPerimeter(const PHLMONITOR& mon, const CManager::SFuseGroup& g, double gap) {
        if (!mon || !g_pHyprRenderer || g.outer.w <= 0 || g.outer.h <= 0)
            return;
        damageBoxOutline(mon, g.outer, 18.0);
        damageGlobalBox(mon, groupHandleBox(g.outer, mon), HANDLE_PAD + 8.0);
        for (int8_t i = 0; i < (int8_t)g.n.size(); ++i) {
            if (g.n[i].used && !isLeaf(g.n[i]) && g.n[i].a >= 0 && g.n[i].b >= 0) {
                CBox s = seamBoxOf(g, i, gap);
                s.expand(12.0);
                g_pHyprRenderer->damageBox(s);
            }
        }
    }

    void rebaseDrag(CManager& mgr, const PHLWINDOW& w, const CBox& newOuter) {
        if (!g_layoutManager || !w)
            return;
        const auto t = w->layoutTarget();
        if (!t)
            return;
        const CBox cbox   = outerToClient(w, newOuter);
        mgr.fuse.rebasing = true;
        g_layoutManager->endDragTarget();
        g_layoutManager->setTargetGeom(cbox, t);
        t->warpPositionSize();
        g_layoutManager->beginDragTarget(t, MBIND_MOVE);
        mgr.fuse.rebasing = false;
    }

    void raiseGroupMembers(const CManager::SFuseGroup& g, void* lastKey) {
        SLeafList leaves;
        collectLeaves(g, g.root, leaves);
        PHLWINDOW lastW;
        for (int8_t li : leaves) {
            const auto w = g.n[li].win.lock();
            if (!w || !w->mapped())
                continue;
            if (g.n[li].key == lastKey) {
                lastW = w;
                continue;
            }
            (void)Config::Actions::alterZOrder("top", w);
        }
        if (lastW)
            (void)Config::Actions::alterZOrder("top", lastW);
    }

    // Stacking index of a window in Hyprland's global window list (-1 if absent).
    int windowStackIdx(void* key) {
        const auto& all = Desktop::windowState()->windows();
        for (int i = 0; i < (int)all.size(); ++i)
            if (all[i].get() == key)
                return i;
        return -1;
    }

    // Minimum stacking index across all leaves in a subtree (so windows stacked between members properly occlude).
    int minSubtreeStackIdx(const CManager::SFuseGroup& g, int8_t idx) {
        SLeafList leaves;
        collectLeaves(g, idx, leaves);
        int mn = 1 << 30;
        for (int8_t li : leaves) {
            const int si = windowStackIdx(g.n[li].key);
            if (si >= 0)
                mn = std::min(mn, si);
        }
        return mn == (1 << 30) ? -1 : mn;
    }

    // Build an occlusion-clipped damage region in monitor-local physical px by subtracting any visible window
    // stacked strictly above `refStackIdx` (excluding windows in `exemptKeys`).
    CRegion buildOccludedDamageAt(const Render::CRenderContext& ctx, const PHLMONITOR& mon, int refStackIdx,
                                  const void* const* exemptKeys, int exemptN) {
        CRegion reg = ctx.m_data.damage;
        if (refStackIdx < 0 || !mon)
            return reg;

        const auto&  all = Desktop::windowState()->windows();
        const double S   = mon->m_scale;
        for (int i = refStackIdx + 1; i < (int)all.size(); ++i) {
            const auto& w = all[i];
            if (!w || !w->mapped() || w->isHidden() || w->m_monitor.lock() != mon)
                continue;
            const bool pinned = bool(w->m_state & Desktop::View::WINDOW_STATE_PINNED);
            if (!pinned && (!w->m_workspace || !w->m_workspace->visible()))
                continue;
            bool exempt = false;
            for (int k = 0; k < exemptN; ++k) {
                if (w.get() == exemptKeys[k]) {
                    exempt = true;
                    break;
                }
            }
            if (exempt)
                continue;
            CBox b = visualOuterBoxOf(w);
            b.x -= mon->m_position.x;
            b.y -= mon->m_position.y;
            b.scale(S);
            reg.subtract(b);
        }
        return reg;
    }

    // Check whether a target window's facing edge is actually visible (not buried underneath another window).
    bool isTargetEdgeVisible(const CBox& tb, int side, const PHLWINDOW& targetW, const PHLWINDOW& dragW) {
        if (!targetW)
            return true; // whole-side group target checked via its leaves
        Desktop::CViewHitTester ht{*Desktop::viewState()};
        const double            inset = 10.0;
        int                     vis   = 0;
        for (int i = 0; i < 3; ++i) {
            const double f = 0.22 + 0.28 * i; // 22%, 50%, 78% along the facing edge
            Vector2D     p;
            if (side == 0) // target's right edge
                p = {tb.x + tb.w - inset, tb.y + tb.h * f};
            else if (side == 1) // target's left edge
                p = {tb.x + inset, tb.y + tb.h * f};
            else if (side == 2) // target's bottom edge
                p = {tb.x + tb.w * f, tb.y + tb.h - inset};
            else // target's top edge
                p = {tb.x + tb.w * f, tb.y + inset};
            const auto hit = ht.windowAt(p, Desktop::View::RESERVED_EXTENTS | Desktop::View::INPUT_EXTENTS | Desktop::View::ALLOW_FLOATING);
            if (!hit || hit == targetW || hit == dragW)
                ++vis;
        }
        return vis >= 2;
    }

    void setFuseCursor(CManager& mgr, const std::string& shape) {
        if (mgr.fuse.cursorShape == shape)
            return;
        mgr.fuse.cursorShape = shape;
        if (!Pointer::Cursor::overrideController)
            return;
        if (shape.empty())
            Pointer::Cursor::overrideController->unsetOverride(Pointer::Cursor::CURSOR_OVERRIDE_SPECIAL_ACTION);
        else
            Pointer::Cursor::overrideController->setOverride(shape, Pointer::Cursor::CURSOR_OVERRIDE_SPECIAL_ACTION);
    }

    void rebuildGroupIndex(CManager& mgr) {
        mgr.fuse.groupOf.clear();
        for (const auto& g : mgr.fuse.groups) {
            SLeafList leaves;
            collectLeaves(g, g.root, leaves);
            for (int8_t li : leaves) {
                if (g.n[li].key)
                    mgr.fuse.groupOf[g.n[li].key] = g.id;
            }
        }
    }

    void endDividerDrag(CManager& mgr, bool commitFinal) {
        if (!mgr.fuse.divDragging)
            return;
        const int    gi  = findGroupIdx(mgr, mgr.fuse.divGrpId);
        const double gap = fuseGapPx(mgr);
        mgr.fuse.divDragging = false;
        mgr.fuse.divDirty    = false;
        mgr.fuse.divGrpId    = 0;
        mgr.fuse.divNode     = -1;
        if (gi >= 0) {
            auto&      g   = mgr.fuse.groups[gi];
            const auto now = Clock::now();
            SLeafList  leaves;
            collectLeaves(g, g.root, leaves);
            for (int8_t li : leaves) {
                if (commitFinal)
                    commitLeafLive(g.n[li], now, true);
                if (const auto w = g.n[li].win.lock())
                    w->backend().setResizing(false);
            }
            if (const auto mon = g.mon.lock()) {
                damageGroupPerimeter(mon, g, gap);
                mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            }
        }
        setFuseCursor(mgr, "");
        if (g_pInputManager)
            g_pInputManager->simulateMouseMovement();
    }

    void endHandleDrag(CManager& mgr, bool commitFinal) {
        if (!mgr.fuse.handleDragging)
            return;
        const int    gi  = findGroupIdx(mgr, mgr.fuse.handleGrpId);
        const double gap = fuseGapPx(mgr);
        mgr.fuse.handleDragging = false;
        mgr.fuse.handleDirty    = false;
        mgr.fuse.handleRaised   = false;
        mgr.fuse.handleGrpId    = 0;
        if (gi >= 0) {
            auto&      g    = mgr.fuse.groups[gi];
            const double gGap = g.gap > 0.5 ? g.gap : gap;
            if (commitFinal) {
                layoutSubtree(g, g.root, g.outer, gGap);
                SLeafList leaves;
                collectLeaves(g, g.root, leaves);
                for (int8_t li : leaves)
                    commitLeafMove(g.n[li], true);
            }
            if (const auto mon = g.mon.lock()) {
                damageGroupPerimeter(mon, g, gGap);
                mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            }
        }
        setFuseCursor(mgr, "");
        if (g_pInputManager)
            g_pInputManager->simulateMouseMovement();
    }

    void removeLeafFromGroup(CManager& mgr, uint64_t grpId, int8_t leafIdx, bool animateSibling) {
        const int gi = findGroupIdx(mgr, grpId);
        if (gi < 0)
            return;
        auto&        g   = mgr.fuse.groups[gi];
        const auto   mon = g.mon.lock();
        const double gap = g.gap > 0.5 ? g.gap : fuseGapPx(mgr);

        if (leafIdx < 0 || !isLeaf(g.n[leafIdx]))
            return;

        if (mgr.fuse.divDragging && mgr.fuse.divGrpId == grpId)
            endDividerDrag(mgr, false);
        if (mgr.fuse.handleDragging && mgr.fuse.handleGrpId == grpId)
            endHandleDrag(mgr, false);

        if (mon) {
            damageGroupPerimeter(mon, g, gap);
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        }

        const int8_t p = g.n[leafIdx].parent;
        clearNode(g.n[leafIdx]);

        if (p < 0 || leafIdx == g.root) {
            mgr.fuse.groups.erase(mgr.fuse.groups.begin() + gi);
            rebuildGroupIndex(mgr);
            return;
        }

        const int8_t sib  = (g.n[p].a == leafIdx) ? g.n[p].b : g.n[p].a;
        const int8_t gp   = g.n[p].parent;
        const CBox   pBox = g.n[p].box;
        clearNode(g.n[p]);

        if (sib < 0 || !g.n[sib].used) {
            mgr.fuse.groups.erase(mgr.fuse.groups.begin() + gi);
            rebuildGroupIndex(mgr);
            return;
        }

        g.n[sib].parent = gp;
        if (gp < 0) {
            g.root = sib;
        } else {
            if (g.n[gp].a == p)
                g.n[gp].a = sib;
            else
                g.n[gp].b = sib;
        }

        if (countLeaves(g, g.root) <= 1) {
            // Dissolve the group cleanly: the lone survivor keeps its current box (never stretches to fill g.outer!).
            mgr.fuse.groups.erase(mgr.fuse.groups.begin() + gi);
            rebuildGroupIndex(mgr);
            return;
        }

        layoutSubtree(g, sib, pBox, gap);
        if (animateSibling) {
            SLeafList subLeaves;
            collectLeaves(g, sib, subLeaves);
            for (int8_t li : subLeaves)
                commitLeafAnimated(g.n[li]);
        }
        rebuildGroupIndex(mgr);
    }

    // Clone subtree rooted at `srcRoot` from `src` into fresh nodes in `dst` (safe thanks to `used` flag!).
    int8_t cloneSubtree(const CManager::SFuseGroup& src, int8_t srcRoot, CManager::SFuseGroup& dst) {
        if (srcRoot < 0 || !src.n[srcRoot].used)
            return -1;
        const int8_t di = allocNode(dst);
        if (di < 0)
            return -1;
        dst.n[di]        = src.n[srcRoot];
        dst.n[di].used   = true;
        dst.n[di].parent = -1;
        dst.n[di].a      = -1;
        dst.n[di].b      = -1;
        if (!isLeaf(src.n[srcRoot])) {
            const int8_t ca = cloneSubtree(src, src.n[srcRoot].a, dst);
            const int8_t cb = cloneSubtree(src, src.n[srcRoot].b, dst);
            dst.n[di].a     = ca;
            dst.n[di].b     = cb;
            if (ca >= 0)
                dst.n[ca].parent = di;
            if (cb >= 0)
                dst.n[cb].parent = di;
        }
        return di;
    }

    void cutSeamInGroup(CManager& mgr, uint64_t grpId, int8_t nodeIdx) {
        const int gi = findGroupIdx(mgr, grpId);
        if (gi < 0)
            return;
        const CManager::SFuseGroup gCopy = mgr.fuse.groups[gi];
        if (nodeIdx < 0 || !gCopy.n[nodeIdx].used || isLeaf(gCopy.n[nodeIdx]))
            return;

        const auto   mon = gCopy.mon.lock();
        const double gap = gCopy.gap > 0.5 ? gCopy.gap : fuseGapPx(mgr);
        if (mon) {
            damageGroupPerimeter(mon, gCopy, gap);
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        }

        const int8_t aIdx = gCopy.n[nodeIdx].a;
        const int8_t bIdx = gCopy.n[nodeIdx].b;
        const int8_t pIdx = gCopy.n[nodeIdx].parent;

        // Cutting the root split: replace group with any >= 2-leaf children.
        if (pIdx < 0 || nodeIdx == gCopy.root) {
            mgr.fuse.groups.erase(mgr.fuse.groups.begin() + gi);
            for (int8_t side : {aIdx, bIdx}) {
                if (countLeaves(gCopy, side) >= 2) {
                    CManager::SFuseGroup ng;
                    ng.id    = mgr.fuse.nextGroupId++;
                    ng.ws    = gCopy.ws;
                    ng.mon   = gCopy.mon;
                    ng.outer = gCopy.n[side].box;
                    ng.gap   = gap;
                    ng.root  = cloneSubtree(gCopy, side, ng);
                    ng.glowA.set(1.0, 140.0, true);
                    layoutSubtree(ng, ng.root, ng.outer, gap);
                    mgr.fuse.groups.push_back(ng);
                }
            }
            rebuildGroupIndex(mgr);
            return;
        }

        // Cutting an interior seam: mutate `g` completely FIRST (no reallocation while referencing `g`!),
        // then push any spun-off multi-leaf group at the end, and raise `B` above `A` so `A` never covers `B`.
        CManager::SFuseGroup spunOff;
        const bool           makeSpun = countLeaves(gCopy, bIdx) >= 2;
        if (makeSpun) {
            spunOff.id    = mgr.fuse.nextGroupId++;
            spunOff.ws    = gCopy.ws;
            spunOff.mon   = gCopy.mon;
            spunOff.outer = gCopy.n[bIdx].box;
            spunOff.gap   = gap;
            spunOff.root  = cloneSubtree(gCopy, bIdx, spunOff);
            spunOff.glowA.set(1.0, 140.0, true);
        }

        {
            auto& g       = mgr.fuse.groups[gi];
            auto  clearSub = [&](int8_t idx, auto& self) -> void {
                if (idx < 0 || !g.n[idx].used)
                    return;
                const int8_t ca = g.n[idx].a, cb = g.n[idx].b;
                clearNode(g.n[idx]);
                self(ca, self);
                self(cb, self);
            };
            clearSub(bIdx, clearSub);

            const CBox cellBox = g.n[nodeIdx].box;
            g.maxed            = false;
            clearNode(g.n[nodeIdx]);
            g.n[aIdx].parent = pIdx;
            if (g.n[pIdx].a == nodeIdx)
                g.n[pIdx].a = aIdx;
            else
                g.n[pIdx].b = aIdx;

            layoutSubtree(g, aIdx, cellBox, gap);
            SLeafList aLeaves;
            collectLeaves(g, aIdx, aLeaves);
            for (int8_t li : aLeaves)
                commitLeafAnimated(g.n[li]);

            if (countLeaves(g, g.root) <= 1)
                mgr.fuse.groups.erase(mgr.fuse.groups.begin() + gi);
        }

        if (makeSpun) {
            spunOff.outer.x += gCopy.n[nodeIdx].vert ? 16.0 : 0.0;
            spunOff.outer.y += gCopy.n[nodeIdx].vert ? 0.0 : 16.0;
            layoutSubtree(spunOff, spunOff.root, spunOff.outer, gap);
            SLeafList sLeaves;
            collectLeaves(spunOff, spunOff.root, sLeaves);
            for (int8_t li : sLeaves)
                commitLeafAnimated(spunOff.n[li]);
            raiseGroupMembers(spunOff, nullptr);
            mgr.fuse.groups.push_back(spunOff);
        } else if (isLeaf(gCopy.n[bIdx])) {
            auto nb = gCopy.n[bIdx];
            nb.box.x += gCopy.n[nodeIdx].vert ? 18.0 : 0.0;
            nb.box.y += gCopy.n[nodeIdx].vert ? 0.0 : 18.0;
            commitLeafAnimated(nb);
            if (const auto bw = nb.win.lock())
                (void)Config::Actions::alterZOrder("top", bw);
        }

        rebuildGroupIndex(mgr);
    }

    struct SSeamHit {
        bool     hit   = false;
        uint64_t grpId = 0;
        int8_t   node  = -1;
        bool     vert  = true;
        CBox     seam;
    };

    SSeamHit findSeamAt(const CManager& mgr, Vec2 pos) {
        SSeamHit out;
        if (mgr.fuse.groups.empty() || mgr.ovActive() || mgr.sw.active || mgr.deskActive())
            return out;

        const auto mon = monitorAtPoint(pos);
        if (!mon)
            return out;

        // Cheap outer-box filter FIRST — avoid running layer hit-tests on every idle pointer move!
        bool anyBoxMatch = false;
        for (const auto& g : mgr.fuse.groups) {
            if (g.suspended || g.mon.lock() != mon)
                continue;
            const auto ws = g.ws.lock();
            if (!ws || !ws->visible())
                continue;
            CBox outerHit = g.outer;
            outerHit.expand(SEAM_HIT_PAD);
            if (outerHit.containsPoint({pos.x, pos.y})) {
                anyBoxMatch = true;
                break;
            }
        }
        if (!anyBoxMatch)
            return out;

        Desktop::CViewHitTester ht{*Desktop::viewState()};
        PHLLS                   foundLayer = nullptr;
        Vector2D                layerCoords;
        ht.layerSurfaceAt({pos.x, pos.y}, &mon->m_layerSurfaceLayers[ZWLR_LAYER_SHELL_V1_LAYER_TOP], &layerCoords, &foundLayer);
        if (foundLayer)
            return out;
        ht.layerSurfaceAt({pos.x, pos.y}, &mon->m_layerSurfaceLayers[ZWLR_LAYER_SHELL_V1_LAYER_OVERLAY], &layerCoords, &foundLayer);
        if (foundLayer)
            return out;

        const auto topW   = ht.windowAt({pos.x, pos.y}, Desktop::View::RESERVED_EXTENTS | Desktop::View::INPUT_EXTENTS | Desktop::View::ALLOW_FLOATING);
        const int  topIdx = topW ? windowStackIdx(topW.get()) : -1;

        int bestStack = -1;
        for (const auto& g : mgr.fuse.groups) {
            if (g.suspended || g.mon.lock() != mon)
                continue;
            const auto ws = g.ws.lock();
            if (!ws || !ws->visible())
                continue;

            CBox outerHit = g.outer;
            outerHit.expand(SEAM_HIT_PAD);
            if (!outerHit.containsPoint({pos.x, pos.y}))
                continue;

            const double gap = g.gap > 0.5 ? g.gap : fuseGapPx(mgr);
            for (int8_t ni = 0; ni < (int8_t)g.n.size(); ++ni) {
                const auto& n = g.n[ni];
                if (!n.used || isLeaf(n) || n.a < 0 || n.b < 0)
                    continue;
                const CBox seam = seamBoxOf(g, ni, gap);
                CBox       hit  = seam;
                if (n.vert) {
                    hit.x -= SEAM_HIT_PAD;
                    hit.w += 2.0 * SEAM_HIT_PAD;
                } else {
                    // Stock hyprbars defense: 0 px pad on the LOWER side of horizontal seams so clicks never hit the
                    // lower window's titlebar and arm a hyprbars drag!
                    hit.y -= SEAM_HIT_PAD;
                    hit.h += SEAM_HIT_PAD;
                }
                if (!hit.containsPoint({pos.x, pos.y}))
                    continue;

                // Compare against the LOWER stacking index of the two sides so a window stacked between A and B occludes the seam.
                const int seamStack = std::min(minSubtreeStackIdx(g, n.a), minSubtreeStackIdx(g, n.b));
                if (seamStack < bestStack)
                    continue;
                if (topW) {
                    const bool inGrp = mgr.fuse.groupOf.contains(topW.get()) && mgr.fuse.groupOf.at(topW.get()) == g.id;
                    if (!inGrp && topIdx > seamStack)
                        continue;
                }

                bestStack = seamStack;
                out.hit   = true;
                out.grpId = g.id;
                out.node  = ni;
                out.vert  = n.vert;
                out.seam  = seam;
            }
        }
        return out;
    }

    struct SHandleHit {
        bool     hit   = false;
        uint64_t grpId = 0;
        CBox     box;
    };

    SHandleHit findHandleAt(const CManager& mgr, Vec2 pos) {
        SHandleHit out;
        if (mgr.fuse.groups.empty() || mgr.ovActive() || mgr.sw.active || mgr.deskActive())
            return out;

        const auto mon = monitorAtPoint(pos);
        if (!mon)
            return out;

        // Cheap handle-box check FIRST (zero layer hit-tests during normal pointer motion!)
        // Only hittable when revealed or actively hovered/dragged.
        bool anyMatch = false;
        for (const auto& g : mgr.fuse.groups) {
            if (g.suspended || g.mon.lock() != mon)
                continue;
            const bool revealed = (mgr.fuse.handleVisId == g.id && mgr.fuse.handleVisA.v > 0.15) ||
                                  (mgr.fuse.handleDragging && mgr.fuse.handleGrpId == g.id);
            if (!revealed)
                continue;
            const auto ws = g.ws.lock();
            if (!ws || !ws->visible())
                continue;
            CBox hb = groupHandleBox(g.outer, mon, nullptr, groupHandleTrackedX(mgr, g));
            hb.expand(4.0);
            if (hb.containsPoint({pos.x, pos.y})) {
                anyMatch = true;
                break;
            }
        }
        if (!anyMatch)
            return out;

        Desktop::CViewHitTester ht{*Desktop::viewState()};
        PHLLS                   foundLayer = nullptr;
        Vector2D                layerCoords;
        ht.layerSurfaceAt({pos.x, pos.y}, &mon->m_layerSurfaceLayers[ZWLR_LAYER_SHELL_V1_LAYER_TOP], &layerCoords, &foundLayer);
        if (foundLayer)
            return out;
        ht.layerSurfaceAt({pos.x, pos.y}, &mon->m_layerSurfaceLayers[ZWLR_LAYER_SHELL_V1_LAYER_OVERLAY], &layerCoords, &foundLayer);
        if (foundLayer)
            return out;

        const auto topW   = ht.windowAt({pos.x, pos.y}, Desktop::View::RESERVED_EXTENTS | Desktop::View::INPUT_EXTENTS | Desktop::View::ALLOW_FLOATING);
        const int  topIdx = topW ? windowStackIdx(topW.get()) : -1;

        int bestStack = -1;
        for (const auto& g : mgr.fuse.groups) {
            if (g.suspended || g.mon.lock() != mon)
                continue;
            const bool revealed = (mgr.fuse.handleVisId == g.id && mgr.fuse.handleVisA.v > 0.15) ||
                                  (mgr.fuse.handleDragging && mgr.fuse.handleGrpId == g.id);
            if (!revealed)
                continue;
            const auto ws = g.ws.lock();
            if (!ws || !ws->visible())
                continue;

            const CBox hb  = groupHandleBox(g.outer, mon, nullptr, groupHandleTrackedX(mgr, g));
            CBox       hit = hb;
            hit.expand(4.0);
            if (!hit.containsPoint({pos.x, pos.y}))
                continue;

            const int grpStack = minSubtreeStackIdx(g, g.root);
            if (grpStack < bestStack)
                continue;
            if (topW) {
                const bool inGrp = mgr.fuse.groupOf.contains(topW.get()) && mgr.fuse.groupOf.at(topW.get()) == g.id;
                if (!inGrp && topIdx > grpStack)
                    continue;
            }

            bestStack = grpStack;
            out.hit   = true;
            out.grpId = g.id;
            out.box   = hb;
        }
        return out;
    }

    bool groupVisibleOn(const CManager::SFuseGroup& g, const PHLMONITOR& mon) {
        if (g.suspended || g.mon.lock() != mon)
            return false;
        const auto ws = g.ws.lock();
        return ws && ws->visible();
    }

    // Double-click on the group grab tab: toggle between the workspace work area and the previous box.
    void toggleGroupFullSize(CManager& mgr, int gi) {
        if (gi < 0 || gi >= (int)mgr.fuse.groups.size())
            return;
        auto&        g    = mgr.fuse.groups[gi];
        const auto   mon  = g.mon.lock();
        const double gGap = g.gap > 0.5 ? g.gap : fuseGapPx(mgr);
        if (!mon)
            return;

        damageGroupPerimeter(mon, g, gGap);
        if (!g.maxed) {
            g.restoreOuter = g.outer;
            g.outer        = workAreaInset(mon);
            g.maxed        = true;
        } else {
            g.outer = g.restoreOuter;
            g.maxed = false;
        }
        layoutSubtree(g, g.root, g.outer, gGap);
        SLeafList leaves;
        collectLeaves(g, g.root, leaves);
        for (int8_t li : leaves)
            commitLeafAnimated(g.n[li]);
        damageGroupPerimeter(mon, g, gGap);
        mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
    }
}

// ---------------------------------------------------------------------------------------------
// Static 256x1 RGBA Ramp Texture (zero per-frame uploads during drag!)

SP<Render::ITexture> CManager::fuseRampTex(bool warm) {
    if (warm && m_fuseRampWarm)
        return m_fuseRampWarm;

    const auto     pal  = boxPalette();
    const uint32_t rgba = (((uint32_t)(pal.accent.r * 255) & 0xFFu) << 24) | (((uint32_t)(pal.accent.g * 255) & 0xFFu) << 16) |
                          (((uint32_t)(pal.accent.b * 255) & 0xFFu) << 8) |
                          (((uint32_t)((pal.bg.r + pal.bg.g + pal.bg.b) * 85.0)) & 0xFFu);
    if (!warm && m_fuseRampAccent && m_fuseRampAccentRgba == rgba)
        return m_fuseRampAccent;

    // 1D profile across u in [0, 1]:
    //   * Omarchy Theme (`!warm`, default): Smoked-crystal dark glass core tinted by active Omarchy theme
    //     `bg`/`accent`, a subtle luminous center energy vein near u=0, a razor-sharp electric meniscus rim
    //     at u=0.50, and a tight cubic-falloff theme-accent outer halo.
    //   * Warm (`warm`): golden amber-cream molten glass fallback.
    constexpr int  W    = 256;
    auto*          surf = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, W, 1);
    unsigned char* dst  = cairo_image_surface_get_data(surf);

    const double accR = std::clamp((double)pal.accent.r, 0.22, 1.0);
    const double accG = std::clamp((double)pal.accent.g, 0.22, 1.0);
    const double accB = std::clamp((double)pal.accent.b, 0.22, 1.0);

    const double bgR = std::clamp((double)pal.bg.r, 0.03, 0.22);
    const double bgG = std::clamp((double)pal.bg.g, 0.03, 0.22);
    const double bgB = std::clamp((double)pal.bg.b, 0.04, 0.24);

    // Smoked crystal glass interior (Omarchy) vs warm honey (Warm)
    const double coreR = warm ? 1.00 : vitro::lerp(bgR, accR, 0.42);
    const double coreG = warm ? 0.86 : vitro::lerp(bgG, accG, 0.42);
    const double coreB = warm ? 0.64 : vitro::lerp(bgB, accB, 0.42);

    const double rimR = warm ? 1.00 : std::min(1.0, accR * 0.62 + 0.38);
    const double rimG = warm ? 0.97 : std::min(1.0, accG * 0.62 + 0.38);
    const double rimB = warm ? 0.90 : std::min(1.0, accB * 0.62 + 0.38);

    const double haloR = warm ? 0.98 : accR;
    const double haloG = warm ? 0.72 : accG;
    const double haloB = warm ? 0.42 : accB;

    for (int x = 0; x < W; ++x) {
        const double u = (double)x / (W - 1);
        double       r = coreR, g = coreG, b = coreB, a = 0.0;
        if (!warm && u < 0.14) {
            // Subtle luminous theme-accent energy filament along the center axis of the liquid bridge
            const double k = std::exp(-((u / 0.09) * (u / 0.09)) * 2.0);
            r              = vitro::lerp(coreR, rimR, k * 0.72);
            g              = vitro::lerp(coreG, rimG, k * 0.72);
            b              = vitro::lerp(coreB, rimB, k * 0.72);
            a              = vitro::lerp(0.46, 0.72, k);
        } else if (u < 0.43) {
            const double t = warm ? (u / 0.43) : ((u - 0.14) / 0.29);
            r              = vitro::lerp(coreR, rimR, warm ? (0.20 + 0.35 * t) : (0.12 + 0.42 * t * t));
            g              = vitro::lerp(coreG, rimG, warm ? (0.20 + 0.35 * t) : (0.12 + 0.42 * t * t));
            b              = vitro::lerp(coreB, rimB, warm ? (0.20 + 0.35 * t) : (0.12 + 0.42 * t * t));
            a              = warm ? vitro::lerp(0.60, 0.78, t * t) : vitro::lerp(0.46, 0.68, t * t);
        } else if (u < 0.55) {
            // Razor-sharp optical meniscus rim centered at u = 0.50
            const double d = (u - 0.50) / 0.05;
            const double k = std::exp(-d * d * 2.6);
            r              = vitro::lerp(accR, rimR, warm ? k : (0.35 + 0.65 * k));
            g              = vitro::lerp(accG, rimG, warm ? k : (0.35 + 0.65 * k));
            b              = vitro::lerp(accB, rimB, warm ? k : (0.35 + 0.65 * k));
            a              = vitro::lerp(warm ? 0.72 : 0.66, 0.98, k);
        } else {
            // Tight, clean cubic outer glow in Omarchy theme accent (no muddy haze!)
            const double t = (u - 0.55) / 0.45;
            const double f = warm ? ((1.0 - t) * (1.0 - t)) : ((1.0 - t) * (1.0 - t) * (1.0 - t));
            r              = haloR;
            g              = haloG;
            b              = haloB;
            a              = (warm ? 0.62 : 0.54) * f;
        }
        const auto pr  = (uint8_t)std::clamp(std::lround(r * a * 255.0), 0L, 255L);
        const auto pg  = (uint8_t)std::clamp(std::lround(g * a * 255.0), 0L, 255L);
        const auto pb  = (uint8_t)std::clamp(std::lround(b * a * 255.0), 0L, 255L);
        const auto pa  = (uint8_t)std::clamp(std::lround(a * 255.0), 0L, 255L);
        dst[x * 4 + 0] = pb;
        dst[x * 4 + 1] = pg;
        dst[x * 4 + 2] = pr;
        dst[x * 4 + 3] = pa;
    }

    cairo_surface_mark_dirty(surf);
    auto tex = g_pHyprRenderer->createTexture(surf);
    cairo_surface_destroy(surf);

    if (warm) {
        m_fuseRampWarm = tex;
        return m_fuseRampWarm;
    }
    m_fuseRampAccent     = tex;
    m_fuseRampAccentRgba = rgba;
    return m_fuseRampAccent;
}

// Curved Omarchy liquid-glass group grab tab (organic concave-shoulder silhouette sitting cleanly
// flush OUTSIDE the group's top/bottom border, zero overlap onto window headers!), cached per (scale, theme, state, side).
SP<Render::ITexture> CManager::fuseHandleTex(double scale, bool warm, int state, bool bottom) {
    const auto     pal   = boxPalette();
    const uint32_t accId = warm ? 0xFAD28FFFu
                                : (((uint32_t)(pal.accent.r * 255) & 0xFFu) << 24) | (((uint32_t)(pal.accent.g * 255) & 0xFFu) << 16) |
                                  (((uint32_t)(pal.accent.b * 255) & 0xFFu) << 8) |
                                  (((uint32_t)((pal.bg.r + pal.bg.g + pal.bg.b) * 85.0)) & 0xFFu);
    const int         scI = (int)std::lround(scale * 100.0);
    const std::string key = "otab:" + std::to_string(scI) + ":" + std::to_string(accId) + ":" + std::to_string(state) + ":" + (bottom ? "b" : "t");
    if (const auto it = m_fuseHandleTex.find(key); it != m_fuseHandleTex.end())
        return it->second;
    if (m_fuseHandleTex.size() > 40)
        m_fuseHandleTex.clear();

    const double pad = HANDLE_PAD;
    const double lw  = HANDLE_W + 2.0 * pad;
    const double lh  = HANDLE_H + 2.0 * pad;
    const int    pw  = std::max(1, (int)std::ceil(lw * scale));
    const int    ph  = std::max(1, (int)std::ceil(lh * scale));

    auto* surf = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, pw, ph);
    auto* cr   = cairo_create(surf);
    cairo_scale(cr, scale, scale);

    if (bottom) {
        cairo_translate(cr, 0.0, lh);
        cairo_scale(cr, 1.0, -1.0);
    }

    const double x0    = pad;
    const double x1    = pad + HANDLE_W;
    const double yBase = pad + HANDLE_H;
    const double lift  = (state == 2) ? 1.4 : (state == 1 ? 0.9 : 0.0);
    const double yTop  = pad + 2.0 - lift;
    const double xm    = (x0 + x1) * 0.5;

    // Organic curved liquid-tab path: smooth C1 concave shoulders sweeping up into a softly arched glass dome,
    // seated cleanly along yBase (which sits 1 px outside the window border — zero header overlap!).
    auto traceTab = [&](double insetY = 0.0) {
        const double yt = yTop + insetY;
        const double yb = yBase;
        cairo_new_path(cr);
        cairo_move_to(cr, x0, yb);
        cairo_curve_to(cr, x0 + 13.0, yb, x0 + 15.0, yt, x0 + 27.0, yt);
        cairo_curve_to(cr, xm - 10.0, yt - 1.1, xm + 10.0, yt - 1.1, x1 - 27.0, yt);
        cairo_curve_to(cr, x1 - 15.0, yt, x1 - 13.0, yb, x1, yb);
        cairo_close_path(cr);
    };

    auto traceRim = [&]() {
        cairo_new_path(cr);
        cairo_move_to(cr, x0 + 1.0, yBase - 0.4);
        cairo_curve_to(cr, x0 + 13.0, yBase - 0.4, x0 + 15.0, yTop, x0 + 27.0, yTop);
        cairo_curve_to(cr, xm - 10.0, yTop - 1.1, xm + 10.0, yTop - 1.1, x1 - 27.0, yTop);
        cairo_curve_to(cr, x1 - 15.0, yTop, x1 - 13.0, yBase - 0.4, x1 - 1.0, yBase - 0.4);
    };

    const double bgR   = std::clamp((double)pal.bg.r, 0.04, 0.18);
    const double bgG   = std::clamp((double)pal.bg.g, 0.04, 0.18);
    const double bgB   = std::clamp((double)pal.bg.b, 0.05, 0.22);
    const double baseR = warm ? 0.99 : std::clamp((double)pal.accent.r, 0.24, 1.0);
    const double baseG = warm ? 0.82 : std::clamp((double)pal.accent.g, 0.24, 1.0);
    const double baseB = warm ? 0.56 : std::clamp((double)pal.accent.b, 0.24, 1.0);

    const double rimR = warm ? 1.00 : std::min(1.0, baseR * 0.58 + 0.42);
    const double rimG = warm ? 0.96 : std::min(1.0, baseG * 0.58 + 0.42);
    const double rimB = warm ? 0.88 : std::min(1.0, baseB * 0.58 + 0.42);

    const double boost = (state == 2) ? 1.32 : (state == 1 ? 1.12 : 0.78);

    // 1. Tight Omarchy theme-accent outer halo hugging the curved liquid silhouette
    cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
    cairo_set_line_join(cr, CAIRO_LINE_JOIN_ROUND);
    for (int p = 3; p >= 1; --p) {
        traceRim();
        cairo_set_source_rgba(cr, baseR, baseG, baseB, (p == 3 ? 0.07 : p == 2 ? 0.14 : 0.24) * boost);
        cairo_set_line_width(cr, p * 2.6);
        cairo_stroke(cr);
    }

    // 2. Omarchy smoked-glass crystal body (`pal.bg` + subtle `pal.accent` refraction)
    traceTab(0.0);
    {
        auto* bg = cairo_pattern_create_linear(0.0, yTop - 1.0, 0.0, yBase);
        cairo_pattern_add_color_stop_rgba(bg, 0.0, bgR + 0.05, bgG + 0.05, bgB + 0.06, state == 0 ? 0.74 : 0.86);
        cairo_pattern_add_color_stop_rgba(bg, 1.0, bgR, bgG, bgB, state == 0 ? 0.66 : 0.78);
        cairo_set_source(cr, bg);
        cairo_fill_preserve(cr);
        cairo_pattern_destroy(bg);
    }
    {
        auto* tint = cairo_pattern_create_linear(0.0, yTop - 1.0, 0.0, yBase);
        cairo_pattern_add_color_stop_rgba(tint, 0.00, rimR, rimG, rimB, state == 2 ? 0.30 : (state == 1 ? 0.22 : 0.14));
        cairo_pattern_add_color_stop_rgba(tint, 0.50, baseR, baseG, baseB, state == 2 ? 0.16 : (state == 1 ? 0.11 : 0.06));
        cairo_pattern_add_color_stop_rgba(tint, 1.00, baseR, baseG, baseB, state == 2 ? 0.22 : (state == 1 ? 0.16 : 0.10));
        cairo_set_source(cr, tint);
        cairo_fill(cr);
        cairo_pattern_destroy(tint);
    }

    // 3. Curved upper specular glass sheen
    {
        cairo_save(cr);
        traceTab(0.6);
        cairo_clip(cr);
        cairo_new_path(cr);
        cairo_move_to(cr, x0 + 21.0, yTop + 1.5);
        cairo_curve_to(cr, xm - 8.0, yTop + 0.4, xm + 8.0, yTop + 0.4, x1 - 21.0, yTop + 1.5);
        cairo_set_source_rgba(cr, 1.0, 1.0, 1.0, state == 0 ? 0.30 : 0.48);
        cairo_set_line_width(cr, 1.15);
        cairo_stroke(cr);
        cairo_restore(cr);
    }

    // 4. Luminous curved optical meniscus rim fading cleanly into the feet
    {
        traceRim();
        auto* rim = cairo_pattern_create_linear(x0, 0.0, x1, 0.0);
        cairo_pattern_add_color_stop_rgba(rim, 0.00, rimR, rimG, rimB, 0.0);
        cairo_pattern_add_color_stop_rgba(rim, 0.16, baseR, baseG, baseB, state == 0 ? 0.72 : 0.94);
        cairo_pattern_add_color_stop_rgba(rim, 0.50, rimR, rimG, rimB, state == 0 ? 0.88 : 1.0);
        cairo_pattern_add_color_stop_rgba(rim, 0.84, baseR, baseG, baseB, state == 0 ? 0.72 : 0.94);
        cairo_pattern_add_color_stop_rgba(rim, 1.00, rimR, rimG, rimB, 0.0);
        cairo_set_source(cr, rim);
        cairo_set_line_width(cr, state == 2 ? 1.55 : 1.25);
        cairo_stroke(cr);
        cairo_pattern_destroy(rim);
    }

    // 5. Sleek tactile grip pill tinted in active Omarchy theme accent
    {
        const double gw = (state == 2) ? 28.0 : (state == 1 ? 25.0 : 20.0);
        const double gh = (state == 2) ? 2.8 : 2.4;
        const double gx = xm - gw * 0.5;
        const double gy = (yTop + yBase) * 0.5 - gh * 0.5 + 0.4;
        const double gr = gh * 0.5;
        cairo_new_sub_path(cr);
        cairo_arc(cr, gx + gw - gr, gy + gr, gr, -M_PI * 0.5, M_PI * 0.5);
        cairo_arc(cr, gx + gr, gy + gr, gr, M_PI * 0.5, M_PI * 1.5);
        cairo_close_path(cr);
        cairo_set_source_rgba(cr, rimR, rimG, rimB, state == 2 ? 1.0 : (state == 1 ? 0.92 : 0.68));
        cairo_fill(cr);
    }

    cairo_destroy(cr);
    cairo_surface_flush(surf);
    auto tex = g_pHyprRenderer->createTexture(surf);
    cairo_surface_destroy(surf);
    m_fuseHandleTex.emplace(key, tex);
    return tex;
}

// ---------------------------------------------------------------------------------------------
// Queries & arbitration with snap.cpp / dragfx.cpp / state.cpp

bool CManager::fuseNeeded() const {
    if (ov.active || sw.active || sw.visual || desk.active)
        return false;
    if (fuse.dragging || fuse.divDragging || fuse.handleDragging || fuse.hasCand || fuse.visCand ||
        fuse.approachA.running || fuse.approachA.v > 0.005 ||
        fuse.hoverA.running || fuse.hoverA.v > 0.005 ||
        fuse.handleHoverA.running || fuse.handleHoverA.v > 0.005 ||
        fuse.handleVisA.running || fuse.handleVisA.v > 0.005 ||
        (fuse.handleXInit && !fuse.handleX.settled(0.3)) ||
        !fuse.neckP.settled(0.008) || fuse.neckP.v > 0.008)
        return true;
    for (const auto& g : fuse.groups) {
        if (!g.suspended) {
            if (const auto ws = g.ws.lock(); ws && ws->visible())
                return true;
        }
    }
    return false;
}

bool CManager::fuseOwnsDrag() const {
    return fuse.inGroupDrag || fuse.rebasing || fuse.neckEngaged || fuse.interiorMode;
}

void* CManager::fuseTargetKey() const {
    return (fuse.hasCand && fuse.candKey) ? fuse.candKey : nullptr;
}

double CManager::fuseCalmFactor(void* key) const {
    if (!key || !fuse.dragging || fuse.dragKey != key)
        return 1.0;
    if (fuse.inGroupDrag)
        return fuse.groupMove ? 0.15 : std::clamp(1.0 - fuse.pullTension * 0.85, 0.15, 1.0);
    const double p = std::clamp(std::max(fuse.neckP.v, fuse.approachA.v * 0.45), 0.0, 1.0);
    return std::clamp(1.0 - p, 0.0, 1.0);
}

// ---------------------------------------------------------------------------------------------
// Key modifier handling

bool CManager::fuseOnKey(uint32_t code, bool press) {
    if (!press) {
        const auto it = std::ranges::find(fuse.swallowedKeys, code);
        if (it == fuse.swallowedKeys.end())
            return false;
        fuse.swallowedKeys.erase(it);
        if (Animation::mgr())
            Animation::mgr()->requestTick();
        return true;
    }

    const bool isSuper = (code == K_LMETA || code == K_RMETA);
    const bool isShift = (code == K_LSHIFT || code == K_RSHIFT);
    if (!isSuper && !isShift)
        return false;

    const bool wantSuper = isSuper && (fuse.inGroupDrag || m_opt.fuseMode == 2);
    const bool wantShift = isShift && (m_opt.fuseMode == 3);
    if (!wantSuper && !wantShift)
        return false;

    bool draggingNow = fuse.dragging;
    if (!draggingNow && g_layoutManager) {
        const auto& dc = g_layoutManager->dragController();
        if (dc && dc->mode() == MBIND_MOVE && !dc->draggingTiled() && dc->target()) {
            const auto w = dc->target()->window();
            if (w && w->isFloating())
                draggingNow = true;
        }
    }
    if (!draggingNow)
        return false;

    const auto mods        = g_pInputManager ? g_pInputManager->getModsFromAllKBs() : Input::HL_MODIFIER_NONE;
    const auto mask        = isShift ? Input::HL_MODIFIER_SHIFT : Input::HL_MODIFIER_META;
    const bool alreadyDown = (mods & mask) != Input::HL_MODIFIER_NONE;
    if (alreadyDown && std::ranges::find(fuse.swallowedKeys, code) == fuse.swallowedKeys.end())
        return false;

    if (std::ranges::find(fuse.swallowedKeys, code) == fuse.swallowedKeys.end())
        fuse.swallowedKeys.push_back(code);
    if (Animation::mgr())
        Animation::mgr()->requestTick();
    return true;
}

// ---------------------------------------------------------------------------------------------
// Drag Tracking: Approach Detection, Liquid Fusion, Elastic Pull/Detach, and Whole-Group Move

void CManager::fuseTrack(const PHLWINDOW& hand, bool draggingTiled) {
    if (fuse.rebasing)
        return;

    // Guard against binds:drag_threshold > 0 momentarily clearing `hand` right after rebaseDrag():
    // if `dragController` still holds the same move target, stay attached cleanly!
    PHLWINDOW effectiveHand = hand;
    if (!effectiveHand && fuse.dragging && !draggingTiled && g_layoutManager) {
        const auto& dc = g_layoutManager->dragController();
        if (dc && dc->mode() == MBIND_MOVE && !dc->draggingTiled() && dc->target()) {
            if (const auto tw = dc->target()->window(); tw && tw.get() == fuse.dragKey)
                effectiveHand = tw;
        }
    }

    const bool eligible = !fuse.divDragging && effectiveHand && !draggingTiled && windowEligibleBase(*this, effectiveHand) &&
                          !ov.active && !sw.active && !desk.active;
    const double gap    = fuseGapPx(*this);
    const auto   now    = Clock::now();

    if (!eligible) {
        if (!fuse.dragging)
            return;

        const auto dragW         = fuse.dragWin.lock();
        const auto mon           = fuse.dragMon.lock();
        bool       committedFuse = false;

        if (fuse.inGroupDrag) {
            const int gi = findGroupIdx(*this, fuse.dragGrpId);
            if (gi >= 0) {
                auto& g = fuse.groups[gi];
                if (fuse.groupMove) {
                    layoutSubtree(g, g.root, g.outer, g.gap > 0.5 ? g.gap : gap);
                    SLeafList leaves;
                    collectLeaves(g, g.root, leaves);
                    for (int8_t li : leaves)
                        commitLeafMove(g.n[li], true);
                } else if (fuse.dragNodeIdx >= 0 && isLeaf(g.n[fuse.dragNodeIdx])) {
                    commitLeafAnimated(g.n[fuse.dragNodeIdx]);
                }
                if (mon) {
                    damageGroupPerimeter(mon, g, g.gap > 0.5 ? g.gap : gap);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
            }
        } else if (fuse.hasCand && (fuse.neckEngaged || fuse.interiorMode) && !boxHint.on &&
                   snap.zone == SSnap::EZone::None && dragW && dragW->mapped() && dragW->isFloating() && mon) {
            const CBox wa      = workAreaInset(mon);
            const CBox dragBox = outerBoxOf(dragW);

            if (fuse.candGrpId == 0) {
                // Case 1: Fusing two standalone floating windows -> create new 2-leaf SFuseGroup
                const auto tgtW = fuse.candWin.lock();
                if (tgtW && tgtW->mapped() && tgtW != dragW && !fuse.groupOf.contains(tgtW.get())) {
                    const CBox tb       = outerBoxOf(tgtW);
                    const bool vert     = (fuse.candSide == 0 || fuse.candSide == 1);
                    const bool newFirst = (fuse.candSide == 1 || fuse.candSide == 3);
                    const Vec2 mTgt     = leafMinOuter(tgtW);
                    const Vec2 mNew     = leafMinOuter(dragW);

                    CBox   outer{};
                    double ratio = 0.5;
                    if (vert) {
                        const double wTgt = std::max(mTgt.x, std::round(tb.w));
                        const double wNew = std::max(mNew.x, std::round(dragBox.w));
                        const double h    = std::max({mTgt.y, mNew.y, std::round(tb.h)});
                        outer.w           = wTgt + gap + wNew;
                        outer.h           = h;
                        outer.x           = newFirst ? (tb.x - gap - wNew) : tb.x;
                        outer.y           = tb.y;
                        ratio             = (newFirst ? wNew : wTgt) / std::max(2.0, wTgt + wNew);
                    } else {
                        const double hTgt = std::max(mTgt.y, std::round(tb.h));
                        const double hNew = std::max(mNew.y, std::round(dragBox.h));
                        const double w    = std::max({mTgt.x, mNew.x, std::round(tb.w)});
                        outer.w           = w;
                        outer.h           = hTgt + gap + hNew;
                        outer.x           = tb.x;
                        outer.y           = newFirst ? (tb.y - gap - hNew) : tb.y;
                        ratio             = (newFirst ? hNew : hTgt) / std::max(2.0, hTgt + hNew);
                    }

                    const Vec2 minTot = vert ? Vec2{mTgt.x + mNew.x + gap, std::max(mTgt.y, mNew.y)}
                                             : Vec2{std::max(mTgt.x, mNew.x), mTgt.y + mNew.y + gap};
                    if (clampOuterToWorkArea(outer, minTot, wa)) {
                        SFuseGroup ng;
                        ng.id    = fuse.nextGroupId++;
                        ng.ws    = dragW->m_workspace;
                        ng.mon   = mon;
                        ng.outer = outer;
                        ng.gap   = gap;
                        ng.root  = allocNode(ng);

                        const int8_t idxA = allocNode(ng);
                        const int8_t idxB = allocNode(ng);
                        const int8_t idxNew = newFirst ? idxA : idxB;
                        const int8_t idxTgt = newFirst ? idxB : idxA;

                        ng.n[ng.root].vert  = vert;
                        ng.n[ng.root].ratio = std::clamp(ratio, 0.15, 0.85);
                        ng.n[ng.root].a     = idxA;
                        ng.n[ng.root].b     = idxB;

                        ng.n[idxTgt].parent = ng.root;
                        ng.n[idxTgt].win    = tgtW;
                        ng.n[idxTgt].key    = tgtW.get();
                        ng.n[idxTgt].preW   = tb.w;
                        ng.n[idxTgt].preH   = tb.h;

                        ng.n[idxNew].parent = ng.root;
                        ng.n[idxNew].win    = dragW;
                        ng.n[idxNew].key    = dragW.get();
                        ng.n[idxNew].preW   = dragBox.w;
                        ng.n[idxNew].preH   = dragBox.h;

                        forgetSnapSaved(tgtW.get());
                        forgetSnapSaved(dragW.get());

                        layoutSubtree(ng, ng.root, ng.outer, gap);
                        commitLeafAnimated(ng.n[idxTgt]);
                        commitLeafAnimated(ng.n[idxNew]);
                        raiseGroupMembers(ng, dragW.get());

                        ng.glowA.set(1.0, 0.0, true);
                        ng.pulse = 1.0;

                        fuse.groups.push_back(ng);
                        rebuildGroupIndex(*this);
                        damageGroupPerimeter(mon, fuse.groups.back(), gap);
                        committedFuse = true;
                    }
                }
            } else {
                // Case 2: Attaching to a leaf OR whole side of an existing SFuseGroup
                const int gi = findGroupIdx(*this, fuse.candGrpId);
                if (gi >= 0 && countLeaves(fuse.groups[gi], fuse.groups[gi].root) < 8) {
                    auto&        g        = fuse.groups[gi];
                    const double gGap     = g.gap > 0.5 ? g.gap : gap;
                    const bool   vert     = (fuse.candSide == 0 || fuse.candSide == 1);
                    const bool   newFirst = (fuse.candSide == 1 || fuse.candSide == 3);
                    const Vec2   mNew     = leafMinOuter(dragW);

                    if (fuse.candWholeSide) {
                        const SFuseGroup backup   = g;
                        const int8_t     newSplit = allocNode(g);
                        const int8_t     newLeaf  = allocNode(g);
                        if (newSplit >= 0 && newLeaf >= 0) {
                            const int8_t oldRoot = g.root;
                            g.n[newLeaf].parent  = newSplit;
                            g.n[newLeaf].win     = dragW;
                            g.n[newLeaf].key     = dragW.get();
                            g.n[newLeaf].preW    = dragBox.w;
                            g.n[newLeaf].preH    = dragBox.h;

                            g.n[oldRoot].parent  = newSplit;
                            g.n[newSplit].vert   = vert;
                            g.n[newSplit].a      = newFirst ? newLeaf : oldRoot;
                            g.n[newSplit].b      = newFirst ? oldRoot : newLeaf;
                            g.root               = newSplit;

                            CBox outer = g.outer;
                            if (vert) {
                                const double wNew = std::max(mNew.x, std::round(dragBox.w));
                                outer.w           = g.outer.w + gGap + wNew;
                                outer.x           = newFirst ? (g.outer.x - gGap - wNew) : g.outer.x;
                                g.n[newSplit].ratio = std::clamp((newFirst ? wNew : g.outer.w) / std::max(2.0, g.outer.w + wNew), 0.15, 0.85);
                            } else {
                                const double hNew = std::max(mNew.y, std::round(dragBox.h));
                                outer.h           = g.outer.h + gGap + hNew;
                                outer.y           = newFirst ? (g.outer.y - gGap - hNew) : g.outer.y;
                                g.n[newSplit].ratio = std::clamp((newFirst ? hNew : g.outer.h) / std::max(2.0, g.outer.h + hNew), 0.15, 0.85);
                            }

                            const Vec2 exactMin = subtreeMinOuter(g, g.root, gGap);
                            if (clampOuterToWorkArea(outer, exactMin, wa)) {
                                g.outer = outer;
                                g.maxed = false;
                                forgetSnapSaved(dragW.get());
                                layoutSubtree(g, g.root, g.outer, gGap);
                                SLeafList leaves;
                                collectLeaves(g, g.root, leaves);
                                for (int8_t li : leaves)
                                    commitLeafAnimated(g.n[li]);
                                raiseGroupMembers(g, dragW.get());
                                g.pulse = 1.0;
                                rebuildGroupIndex(*this);
                                damageGroupPerimeter(mon, g, gGap);
                                committedFuse = true;
                            } else {
                                g = backup;
                            }
                        } else {
                            g = backup;
                        }
                    } else if (fuse.candNodeIdx >= 0 && isLeaf(g.n[fuse.candNodeIdx])) {
                        // Exact transactional leaf split: insert, measure exact `subtreeMinOuter`, roll back if it can't fit!
                        const SFuseGroup backup   = g;
                        const int8_t     tgtIdx   = fuse.candNodeIdx;
                        const CBox       cellBox  = g.n[tgtIdx].box;
                        const Vec2       mTgt     = leafMinOuter(g.n[tgtIdx].win.lock());
                        const Vec2       minNeed  = vert ? Vec2{mTgt.x + mNew.x + gGap, std::max(mTgt.y, mNew.y)}
                                                         : Vec2{std::max(mTgt.x, mNew.x), mTgt.y + mNew.y + gGap};
                        const bool       fitsCell = (cellBox.w >= minNeed.x - 1.0 && cellBox.h >= minNeed.y - 1.0);

                        const int8_t newSplit = allocNode(g);
                        const int8_t newLeaf  = allocNode(g);
                        if (newSplit >= 0 && newLeaf >= 0) {
                            const int8_t pIdx    = g.n[tgtIdx].parent;
                            g.n[newLeaf].parent  = newSplit;
                            g.n[newLeaf].win     = dragW;
                            g.n[newLeaf].key     = dragW.get();
                            g.n[newLeaf].preW    = dragBox.w;
                            g.n[newLeaf].preH    = dragBox.h;

                            g.n[tgtIdx].parent   = newSplit;
                            g.n[newSplit].parent = pIdx;
                            g.n[newSplit].vert   = vert;
                            g.n[newSplit].ratio  = 0.5;
                            g.n[newSplit].a      = newFirst ? newLeaf : tgtIdx;
                            g.n[newSplit].b      = newFirst ? tgtIdx : newLeaf;

                            if (pIdx < 0)
                                g.root = newSplit;
                            else if (g.n[pIdx].a == tgtIdx)
                                g.n[pIdx].a = newSplit;
                            else
                                g.n[pIdx].b = newSplit;

                            CBox tryOuter = g.outer;
                            if (!fitsCell) {
                                if (vert && cellBox.w < minNeed.x) {
                                    const double dw = minNeed.x - cellBox.w;
                                    tryOuter.w += dw;
                                    if (newFirst)
                                        tryOuter.x -= dw;
                                }
                                if (!vert && cellBox.h < minNeed.y) {
                                    const double dh = minNeed.y - cellBox.h;
                                    tryOuter.h += dh;
                                    if (newFirst)
                                        tryOuter.y -= dh;
                                }
                            }

                            const Vec2 exactMin = subtreeMinOuter(g, g.root, gGap);
                            if (fitsCell || clampOuterToWorkArea(tryOuter, exactMin, wa)) {
                                if (!fitsCell)
                                    g.outer = tryOuter;
                                g.maxed = false;
                                forgetSnapSaved(dragW.get());
                                layoutSubtree(g, g.root, g.outer, gGap);
                                if (fitsCell) {
                                    commitLeafAnimated(g.n[tgtIdx]);
                                    commitLeafAnimated(g.n[newLeaf]);
                                } else {
                                    SLeafList leaves;
                                    collectLeaves(g, g.root, leaves);
                                    for (int8_t li : leaves)
                                        commitLeafAnimated(g.n[li]);
                                }
                                raiseGroupMembers(g, dragW.get());
                                g.pulse = 1.0;
                                rebuildGroupIndex(*this);
                                damageGroupPerimeter(mon, g, gGap);
                                committedFuse = true;
                            } else {
                                g = backup;
                            }
                        } else {
                            g = backup;
                        }
                    }
                }
            }
        }

        if (mon && fuse.lastNeckDamage.w > 0)
            damageGlobalBox(mon, fuse.lastNeckDamage, 24.0);

        fuse.dragging     = false;
        fuse.dragKey      = nullptr;
        fuse.inGroupDrag  = false;
        fuse.dragGrpId    = 0;
        fuse.dragNodeIdx  = -1;
        fuse.groupMove    = false;
        fuse.raisedOnce   = false;
        fuse.pullTension  = 0.0;
        fuse.hasCand      = false;
        fuse.neckEngaged  = false;
        fuse.interiorMode = false;
        if (committedFuse) {
            // Seamless handoff: the group's persistent internal liquid seam takes over at full pulse=1.0!
            fuse.visCand = false;
            fuse.neckP   = {};
            fuse.approachA.set(0.0, 0.0, true);
            fuse.dragWin.reset();
        } else {
            // Keep `visCand` & `dragWin` alive briefly while neckP & approachA fade smoothly!
            fuse.neckP.target = 0.0;
            fuse.approachA.set(0.0, 130.0, !animationsOn());
        }
        if (mon)
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        return;
    }

    const auto mp  = g_pInputManager->getMouseCoordsInternal();
    const Vec2 pt{mp.x, mp.y};
    auto       mon = monitorAtPoint(pt);
    if (!mon)
        mon = effectiveHand->m_monitor.lock();
    if (!mon)
        return;

    const CBox outer = outerBoxOf(effectiveHand);

    if (!fuse.dragging || fuse.dragKey != effectiveHand.get()) {
        fuse.dragging        = true;
        fuse.dragKey         = effectiveHand.get();
        fuse.dragWin         = effectiveHand;
        fuse.dragMon         = mon;
        fuse.dragStartTL     = {outer.x, outer.y};
        fuse.dragStartCursor = pt;
        fuse.lastCursor      = pt;
        fuse.dragSpeed       = 0.0;
        fuse.dragStartAt     = now;
        fuse.slowSince       = now;
        fuse.lastMoveAt      = now;
        fuse.hasCand         = false;
        fuse.visCand         = false;
        fuse.neckEngaged     = false;
        fuse.interiorMode    = false;
        fuse.neckP           = {};
        fuse.pullTension     = 0.0;
        fuse.inGroupDrag     = false;
        fuse.dragGrpId       = 0;
        fuse.dragNodeIdx     = -1;
        fuse.groupMove       = false;
        fuse.raisedOnce      = false;

        if (const auto it = fuse.groupOf.find(effectiveHand.get()); it != fuse.groupOf.end()) {
            const int gi = findGroupIdx(*this, it->second);
            if (gi >= 0 && !fuse.groups[gi].suspended) {
                auto&  g       = fuse.groups[gi];
                int8_t foundLi = -1;
                for (int8_t i = 0; i < (int8_t)g.n.size(); ++i) {
                    if (isLeaf(g.n[i]) && g.n[i].key == effectiveHand.get()) {
                        foundLi = i;
                        break;
                    }
                }
                if (foundLi >= 0) {
                    fuse.inGroupDrag   = true;
                    fuse.dragGrpId     = g.id;
                    fuse.dragNodeIdx   = foundLi;
                    fuse.grpStartOuter = g.outer;
                    fuse.pullOriginTL  = {g.n[foundLi].box.x, g.n[foundLi].box.y};
                    const bool sup     = superModHeld(*this);
                    fuse.groupMove     = m_opt.fuseDragGroup ? !sup : sup;
                }
            }
        }
    } else {
        const double moveDt = std::max(0.002, std::chrono::duration<double>(now - fuse.lastMoveAt).count());
        const double stepD  = std::hypot(pt.x - fuse.lastCursor.x, pt.y - fuse.lastCursor.y);
        const double instV  = stepD / moveDt;
        fuse.dragSpeed      = vitro::lerp(fuse.dragSpeed, instV, std::clamp(moveDt * 18.0, 0.1, 1.0));
        if (fuse.dragSpeed > ARM_SPEED_MAX)
            fuse.slowSince = now;
        fuse.lastCursor = pt;
        fuse.lastMoveAt = now;
    }
    fuse.dragMon = mon;

    // ---- Branch A: Dragging a window ALREADY in a fused group ----
    if (fuse.inGroupDrag) {
        const int gi = findGroupIdx(*this, fuse.dragGrpId);
        if (gi < 0) {
            fuse.inGroupDrag = false;
            return;
        }
        auto&        g    = fuse.groups[gi];
        const double gGap = g.gap > 0.5 ? g.gap : gap;

        // Pressing SUPER mid-pull before break converts seamlessly into a whole-group move!
        const bool sup = superModHeld(*this);
        if (!fuse.groupMove && !m_opt.fuseDragGroup && sup) {
            fuse.groupMove       = true;
            fuse.grpStartOuter   = g.outer;
            fuse.dragStartCursor = pt;
            fuse.pullTension     = 0.0;
        }

        const double dx = pt.x - fuse.dragStartCursor.x;
        const double dy = pt.y - fuse.dragStartCursor.y;

        if (fuse.groupMove) {
            if (!fuse.raisedOnce) {
                raiseGroupMembers(g, effectiveHand.get());
                fuse.raisedOnce = true;
            }
            const double nextX = std::round(fuse.grpStartOuter.x + dx);
            const double nextY = std::round(fuse.grpStartOuter.y + dy);
            const bool   moved = (nextX != g.outer.x || nextY != g.outer.y);
            if (moved)
                damageGroupPerimeter(mon, g, gGap);
            g.outer.x = nextX;
            g.outer.y = nextY;
            layoutSubtree(g, g.root, g.outer, gGap);

            SLeafList leaves;
            collectLeaves(g, g.root, leaves);
            for (int8_t li : leaves)
                commitLeafMove(g.n[li], false);

            if (moved) {
                damageGroupPerimeter(mon, g, gGap);
                mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            }
            return;
        }

        // Elastic pull-to-detach mode:
        const double d = std::hypot(dx, dy);
        if (d < PULL_BREAK_DIST) {
            const double T     = PULL_BREAK_DIST;
            const double scale = (d > 1e-3) ? (T * (1.0 - 1.0 / (0.55 * d / T + 1.0))) / d : 0.0;
            const double ex    = fuse.pullOriginTL.x + dx * scale;
            const double ey    = fuse.pullOriginTL.y + dy * scale;
            placeOuterNow(effectiveHand, ex, ey);
            fuse.pullTension = std::clamp(d / T, 0.0, 1.0);
            damageGroupPerimeter(mon, g, gGap);
            damageBoxOutline(mon, outer, 20.0);
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            return;
        }

        // Break threshold reached! Detach leaf, collapse parent, and restore pre-fuse size via rebaseDrag().
        const int8_t   li    = fuse.dragNodeIdx;
        const double   preW  = (li >= 0) ? g.n[li].preW : outer.w;
        const double   preH  = (li >= 0) ? g.n[li].preH : outer.h;
        const CBox     curB  = outerBoxOf(effectiveHand);
        const uint64_t grpId = fuse.dragGrpId;

        removeLeafFromGroup(*this, grpId, li, true);

        fuse.inGroupDrag = false;
        fuse.dragGrpId   = 0;
        fuse.dragNodeIdx = -1;
        fuse.pullTension = 0.0;

        if (preW >= MIN_LEAF_W && preH >= MIN_LEAF_H &&
            (std::abs(preW - curB.w) > 8.0 || std::abs(preH - curB.h) > 8.0)) {
            const double fracX = std::clamp((pt.x - curB.x) / std::max(1.0, curB.w), 0.10, 0.90);
            const double offY  = std::clamp(pt.y - curB.y, 4.0, std::max(4.0, preH - 16.0));
            const CBox   restored{std::round(pt.x - preW * fracX), std::round(pt.y - offY), std::round(preW), std::round(preH)};
            rebaseDrag(*this, effectiveHand, restored);
        }
        return;
    }

    // ---- Branch B: Dragging a FREE floating window — scan for liquid fusion candidates ----
    const bool modeOk = fuseModifierActive(*this);
    const CBox wa     = workAreaInset(mon);
    // Only yield to top-edge widget/minimize or active screen-edge stretch preview (NEVER block merely because
    // the dragged window's far edge hangs below/beside the work area while bringing its titlebar under a tall window!).
    const bool   blockedByEdge = boxHint.on || snap.zone != SSnap::EZone::None;
    const double slowMs        = std::chrono::duration<double, std::milli>(now - fuse.slowSince).count();
    const bool   armed         = fuse.neckEngaged || fuse.interiorMode || (fuse.dragSpeed <= ARM_SPEED_MAX && slowMs >= ARM_SLOW_MS);

    if (!modeOk || blockedByEdge || !armed) {
        if (fuse.hasCand || fuse.neckEngaged || fuse.interiorMode) {
            if (fuse.lastNeckDamage.w > 0)
                damageGlobalBox(mon, fuse.lastNeckDamage, 24.0);
            fuse.hasCand      = false;
            fuse.neckEngaged  = false;
            fuse.interiorMode = false;
            fuse.neckP.target = 0.0;
            fuse.approachA.set(0.0, 110.0, !animationsOn());
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        }
        return;
    }

    struct SCand {
        bool         valid     = false;
        int          side      = 0;
        uint64_t     grpId     = 0;
        int8_t       nodeIdx   = -1;
        bool         wholeSide = false;
        void*        key       = nullptr;
        PHLWINDOWREF win;
        CBox         targetBox;
        double       gap       = 999.0;
        double       iou       = 0.0;
        double       span0     = 0.0, span1 = 0.0;
        double       score     = 1e9;
    };

    SCand        best;
    const double maxSearch = fuse.neckEngaged ? NECK_BREAK_DIST : APPROACH_DIST;

    auto evalEdge = [&](const CBox& tb, uint64_t grpId, int8_t nodeIdx, bool wholeSide, void* key, const PHLWINDOW& win,
                        double iouBonus, uint8_t sideMask = 0x0F) {
        const double gaps[4] = {
            outer.x - (tb.x + tb.w),
            tb.x - (outer.x + outer.w),
            outer.y - (tb.y + tb.h),
            tb.y - (outer.y + outer.h),
        };
        for (int side = 0; side < 4; ++side) {
            if (!(sideMask & (1u << side)))
                continue;
            const double gDist = gaps[side];
            // Allow slight overlap up to -20 px (common when dragging up toward a tall window's bottom edge)
            if (gDist < -20.0 || gDist > maxSearch)
                continue;
            const bool   vert = (side == 0 || side == 1);
            const double a0   = vert ? outer.y : outer.x;
            const double a1   = vert ? (outer.y + outer.h) : (outer.x + outer.w);
            const double b0   = vert ? tb.y : tb.x;
            const double b1   = vert ? (tb.y + tb.h) : (tb.x + tb.w);
            const double ov0  = std::max(a0, b0);
            const double ov1  = std::min(a1, b1);
            const double ov   = ov1 - ov0;
            if (ov < 36.0)
                continue;
            const double un     = std::max(1.0, std::max(a1, b1) - std::min(a0, b0));
            const double iou    = ov / un;
            const double minLen = std::max(1.0, std::min(a1 - a0, b1 - b0));
            if (ov / minLen < 0.22)
                continue;

            const bool   sameCand = fuse.hasCand && fuse.candSide == side && fuse.candGrpId == grpId &&
                                    fuse.candNodeIdx == nodeIdx && fuse.candWholeSide == wholeSide && fuse.candKey == key;
            const double effGap   = std::max(0.0, gDist);
            const double score    = effGap - (iou + iouBonus) * 42.0 - (sameCand ? 12.0 : 0.0);
            if (score >= best.score)
                continue;

            // Verify target facing edge is actually visible (not buried behind another window!)
            if (win && !isTargetEdgeVisible(tb, side, win, effectiveHand))
                continue;

            best.valid     = true;
            best.side      = side;
            best.grpId     = grpId;
            best.nodeIdx   = nodeIdx;
            best.wholeSide = wholeSide;
            best.key       = key;
            best.win       = win;
            best.targetBox = tb;
            best.gap       = std::max(2.0, gDist);
            best.iou       = iou;
            best.span0     = ov0;
            best.span1     = ov1;
            best.score     = score;
        }
    };

    // 1. Standalone floating windows on same monitor & workspace
    for (const auto& o : Desktop::windowState()->windows()) {
        if (!o || o == effectiveHand || !windowEligibleBase(*this, o))
            continue;
        if (o->m_monitor.lock() != mon || o->m_workspace != effectiveHand->m_workspace)
            continue;
        if (fuse.groupOf.contains(o.get()))
            continue;
        evalEdge(visualOuterBoxOf(o), 0, -1, false, o.get(), o, 0.0);
    }

    // 2. Leaves AND whole outer sides of existing groups
    for (const auto& g : fuse.groups) {
        if (g.suspended || g.mon.lock() != mon || g.ws.lock() != effectiveHand->m_workspace)
            continue;
        if (countLeaves(g, g.root) >= 8)
            continue;
        SLeafList leaves;
        collectLeaves(g, g.root, leaves);
        for (int8_t li : leaves) {
            const auto lw = g.n[li].win.lock();
            if (!lw || lw == effectiveHand || !lw->mapped())
                continue;
            const CBox& gb = g.n[li].box;
            // ONLY test exposed exterior edges of this leaf — NEVER internal seams already occupied by a sibling!
            uint8_t mask = 0;
            if (std::abs((gb.x + gb.w) - (g.outer.x + g.outer.w)) <= 3.5)
                mask |= (1u << 0); // Right
            if (std::abs(gb.x - g.outer.x) <= 3.5)
                mask |= (1u << 1); // Left
            if (std::abs((gb.y + gb.h) - (g.outer.y + g.outer.h)) <= 3.5)
                mask |= (1u << 2); // Bottom
            if (std::abs(gb.y - g.outer.y) <= 3.5)
                mask |= (1u << 3); // Top
            if (mask)
                evalEdge(visualOuterBoxOf(lw), g.id, li, false, lw.get(), lw, 0.0, mask);
        }
        // Whole outer side only wins when clearly spanning across multiple leaves (strong -0.28 bias so dragging
        // under one column splits that leaf into B/C instead of wrapping the entire group!).
        evalEdge(g.outer, g.id, g.root, true, nullptr, nullptr, -0.28);
    }

    // 3. Interior split zone on existing group leaves:
    //    Dragging a window directly over the bottom 36% or top 36% of a leaf inside a group splits that leaf
    //    cleanly (e.g. placing window 3 below window 2 in a tall [1 | 2] group without needing empty space below!).
    bool      foundInterior = false;
    uint64_t  intGrpId      = 0;
    int8_t    intNode       = -1;
    int       intSide       = 0;
    CBox      intTargetBox{}, intPreviewBox{};
    void*     intKey = nullptr;
    PHLWINDOW intWin;

    if (!best.valid || !fuse.neckEngaged) {
        for (const auto& g : fuse.groups) {
            if (g.suspended || g.mon.lock() != mon || g.ws.lock() != effectiveHand->m_workspace || countLeaves(g, g.root) >= 8)
                continue;
            const double gGap = g.gap > 0.5 ? g.gap : gap;
            SLeafList    leaves;
            collectLeaves(g, g.root, leaves);
            for (int8_t li : leaves) {
                const auto lw = g.n[li].win.lock();
                if (!lw || lw == effectiveHand || !lw->mapped())
                    continue;
                const CBox lb = g.n[li].box;
                if (!lb.containsPoint({pt.x, pt.y}))
                    continue;
                const double freeR = (wa.x + wa.w) - (lb.x + lb.w);
                const double freeL = lb.x - wa.x;
                const double limX  = std::min(160.0, lb.w * 0.35);
                const double bandX = lb.w * 0.28;
                const double bandY = lb.h * 0.36;

                int pick = -1;
                // Bottom/Top split zones work whenever cursor enters lower/upper 36% of any grouped leaf!
                if (pt.y >= lb.y + lb.h - bandY)
                    pick = 2; // Bottom half (B / C)
                else if (pt.y <= lb.y + bandY)
                    pick = 3; // Top half (C / B)
                else if (freeR < limX && pt.x >= lb.x + lb.w - bandX)
                    pick = 0; // Right half when tight against right screen edge
                else if (freeL < limX && pt.x <= lb.x + bandX)
                    pick = 1; // Left half when tight against left screen edge

                if (pick >= 0) {
                    foundInterior   = true;
                    intGrpId        = g.id;
                    intNode         = li;
                    intSide         = pick;
                    intTargetBox    = lb;
                    intKey          = lw.get();
                    intWin          = lw;
                    const double hw = std::round((lb.w - gGap) * 0.5);
                    const double hh = std::round((lb.h - gGap) * 0.5);
                    if (pick == 0)
                        intPreviewBox = {lb.x + lb.w - hw, lb.y, hw, lb.h};
                    else if (pick == 1)
                        intPreviewBox = {lb.x, lb.y, hw, lb.h};
                    else if (pick == 2)
                        intPreviewBox = {lb.x, lb.y + lb.h - hh, lb.w, hh};
                    else
                        intPreviewBox = {lb.x, lb.y, lb.w, hh};
                    break;
                }
            }
            if (foundInterior)
                break;
        }
    }

    // If the cursor is clearly inside a grouped leaf's bottom/top split zone (and no exterior neck is closer
    // than 20 px), prefer the interior split zone so dragging a 3rd window onto the bottom half of B always splits B!
    if (foundInterior && (!best.valid || best.gap > 20.0))
        best.valid = false;

    if (best.valid) {
        const bool sameCand = fuse.hasCand && fuse.candGrpId == best.grpId && fuse.candNodeIdx == best.nodeIdx &&
                              fuse.candSide == best.side && fuse.candKey == best.key && !fuse.interiorMode;
        fuse.hasCand        = true;
        fuse.visCand        = true;
        fuse.interiorMode   = false;
        fuse.candSide       = best.side;
        fuse.candGrpId      = best.grpId;
        fuse.candNodeIdx    = best.nodeIdx;
        fuse.candWholeSide  = best.wholeSide;
        fuse.candKey        = best.key;
        fuse.candWin        = best.win;
        fuse.candTargetBox  = best.targetBox;
        fuse.candGap        = best.gap;
        fuse.candSpan0      = best.span0;
        fuse.candSpan1      = best.span1;

        if (!sameCand)
            fuse.neckEngaged = (best.gap <= NECK_FORM_DIST);
        else if (!fuse.neckEngaged && best.gap <= NECK_FORM_DIST)
            fuse.neckEngaged = true;
        else if (fuse.neckEngaged && best.gap > NECK_BREAK_DIST)
            fuse.neckEngaged = false;

        if (fuse.neckEngaged) {
            const double closeness = 1.0 - std::clamp((best.gap - gap) / std::max(1.0, NECK_BREAK_DIST - gap), 0.0, 1.0);
            fuse.neckP.target      = 0.36 + 0.64 * closeness;
        } else {
            fuse.neckP.target = 0.0;
        }

        const double wantA = 1.0 - std::clamp((best.gap - NECK_FORM_DIST) / std::max(1.0, APPROACH_DIST - NECK_FORM_DIST), 0.0, 1.0);
        const double tgtA  = fuse.neckEngaged ? 1.0 : std::clamp(wantA * 0.92, 0.15, 0.95);
        if (std::abs(fuse.approachA.to - tgtA) > 0.02)
            fuse.approachA.set(tgtA, 95.0, !animationsOn());

        // Damage ONLY the neck strip + two thin outlines (never full interiors of both windows!)
        const bool   vGap = (best.side == 0 || best.side == 1);
        const double n0   = (best.side == 0) ? (best.targetBox.x + best.targetBox.w) :
                            (best.side == 1) ? (outer.x + outer.w) :
                            (best.side == 2) ? (best.targetBox.y + best.targetBox.h) : (outer.y + outer.h);
        const double n1   = (best.side == 0) ? outer.x :
                            (best.side == 1) ? best.targetBox.x :
                            (best.side == 2) ? outer.y : best.targetBox.y;
        const CBox neckB  = vGap ? CBox{std::min(n0, n1), best.span0, std::abs(n1 - n0) + 4.0, best.span1 - best.span0}
                                 : CBox{best.span0, std::min(n0, n1), best.span1 - best.span0, std::abs(n1 - n0) + 4.0};
        if (fuse.lastNeckDamage.w > 0)
            damageGlobalBox(mon, fuse.lastNeckDamage, 24.0);
        damageGlobalBox(mon, neckB, 24.0);
        damageBoxOutline(mon, outer, 18.0);
        damageBoxOutline(mon, best.targetBox, 18.0);
        fuse.lastNeckDamage = neckB;
        mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
    } else if (foundInterior) {
        const bool sameInt = fuse.hasCand && fuse.candGrpId == intGrpId && fuse.candNodeIdx == intNode && fuse.candSide == intSide;
        if (!sameInt) {
            fuse.interiorSince = now;
            fuse.interiorMode  = false;
        }
        fuse.hasCand        = true;
        fuse.visCand        = true;
        fuse.candGrpId      = intGrpId;
        fuse.candNodeIdx    = intNode;
        fuse.candSide       = intSide;
        fuse.candWholeSide  = false;
        fuse.candKey        = intKey;
        fuse.candWin        = intWin;
        fuse.candTargetBox  = intTargetBox;
        fuse.candPreviewBox = intPreviewBox;
        fuse.neckEngaged    = false;
        fuse.neckP.target   = 0.0;
        const double dwell  = std::chrono::duration<double, std::milli>(now - fuse.interiorSince).count();
        if (dwell >= INTERIOR_MS) {
            fuse.interiorMode = true;
            if (fuse.approachA.to < 0.99)
                fuse.approachA.set(1.0, 110.0, !animationsOn());
            if (fuse.lastNeckDamage.w > 0)
                damageGlobalBox(mon, fuse.lastNeckDamage, 24.0);
            damageGlobalBox(mon, intPreviewBox, 20.0);
            fuse.lastNeckDamage = intPreviewBox;
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        } else {
            // Keep ticking while dwelling so the preview appears even if pointer stops moving!
            if (Animation::mgr())
                Animation::mgr()->requestTick();
        }
    } else {
        if (fuse.hasCand || fuse.neckEngaged || fuse.interiorMode) {
            if (fuse.lastNeckDamage.w > 0)
                damageGlobalBox(mon, fuse.lastNeckDamage, 24.0);
            fuse.hasCand      = false;
            fuse.neckEngaged  = false;
            fuse.interiorMode = false;
            fuse.neckP.target = 0.0;
            fuse.approachA.set(0.0, 120.0, !animationsOn());
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Shared Divider Pointer Events

bool CManager::fuseOnMove(Vec2 pos) {
    if (fuse.handleDragging) {
        fuse.handleCursor = pos;
        fuse.handleDirty  = true;
        if (Animation::mgr())
            Animation::mgr()->requestTick();
        return true;
    }
    if (fuse.divDragging) {
        fuse.divCursor = pos;
        fuse.divDirty  = true;
        if (Animation::mgr())
            Animation::mgr()->requestTick();
        return true;
    }

    // Never interfere with hover/cursor during any active Hyprland drag (tiled drag, resize, etc.)
    const bool hyprDragging = g_layoutManager && g_layoutManager->dragController() && g_layoutManager->dragController()->target();
    if (fuse.groups.empty() || fuse.dragging || hyprDragging || ov.active || sw.active || desk.active) {
        if (!fuse.cursorShape.empty())
            setFuseCursor(*this, "");
        if (fuse.hoverValid) {
            fuse.hoverValid = false;
            fuse.hoverA.set(0.0, 120.0, !animationsOn());
            if (Animation::mgr())
                Animation::mgr()->requestTick();
        }
        if (fuse.handleHover) {
            fuse.handleHover = false;
            fuse.handleHoverA.set(0.0, 120.0, !animationsOn());
            if (Animation::mgr())
                Animation::mgr()->requestTick();
        }
        if (fuse.handleVisA.to > 0.01) {
            fuse.handleVisA.set(0.0, 140.0, !animationsOn());
            if (Animation::mgr())
                Animation::mgr()->requestTick();
        }
        return false;
    }

    // Check whether the cursor is near the header of any visible fused group (reveals the curved grab tab
    // smoothly AND slides it horizontally along the top/bottom edge to stay right under the user's hand!).
    {
        const auto mon      = monitorAtPoint(pos);
        uint64_t   revealId = 0;
        CBox       revealOuter{};
        if (mon) {
            int bestStack = -1;
            for (const auto& g : fuse.groups) {
                if (g.suspended || g.mon.lock() != mon)
                    continue;
                const auto ws = g.ws.lock();
                if (!ws || !ws->visible())
                    continue;
                const bool already = (fuse.handleVisId == g.id && fuse.handleVisA.to > 0.5);
                const CBox rz      = groupHeaderRevealZone(g.outer, mon, already);
                if (!rz.containsPoint({pos.x, pos.y}))
                    continue;
                const int st = minSubtreeStackIdx(g, g.root);
                if (st >= bestStack) {
                    bestStack   = st;
                    revealId    = g.id;
                    revealOuter = g.outer;
                }
            }
        }
        if (revealId != 0) {
            const double w    = std::min(HANDLE_W, std::max(58.0, revealOuter.w * 0.42));
            const double minX = revealOuter.x + 16.0;
            const double maxX = std::max(minX, revealOuter.x + revealOuter.w - w - 16.0);
            const double tgtX = std::clamp(pos.x - w * 0.5, minX, maxX);

            const bool freshGroup = (fuse.handleVisId != revealId) || (fuse.handleVisA.v <= 0.02 && fuse.handleVisA.to <= 0.02);
            if (fuse.handleVisId != revealId) {
                if (fuse.handleVisId != 0 && fuse.handleVisBox.w > 0) {
                    const int pgi = findGroupIdx(*this, fuse.handleVisId);
                    if (pgi >= 0)
                        if (const auto pm = fuse.groups[pgi].mon.lock())
                            damageGlobalBox(pm, fuse.handleVisBox, HANDLE_PAD + 10.0);
                }
                fuse.handleVisId = revealId;
            }
            if (freshGroup || !fuse.handleXInit) {
                // Spawn directly above the cursor's X so it emerges right at hand without flying across the screen!
                fuse.handleX.v      = tgtX;
                fuse.handleX.vel    = 0.0;
                fuse.handleX.target = tgtX;
                fuse.handleXInit    = true;
            } else {
                fuse.handleX.target = tgtX;
            }

            const CBox revealBox = groupHandleBox(revealOuter, mon, nullptr, fuse.handleX.v);
            fuse.handleVisBox    = revealBox;
            if (fuse.handleVisA.to < 0.99) {
                fuse.handleVisA.set(1.0, 150.0 * slowmo(), !animationsOn());
                if (mon) {
                    damageGlobalBox(mon, revealBox, HANDLE_PAD + 10.0);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
            }
            if (Animation::mgr())
                Animation::mgr()->requestTick();
        } else if (fuse.handleVisA.to > 0.01) {
            fuse.handleVisA.set(0.0, 175.0 * slowmo(), !animationsOn());
            if (Animation::mgr())
                Animation::mgr()->requestTick();
            if (const int pgi = findGroupIdx(*this, fuse.handleVisId); pgi >= 0) {
                if (const auto pm = fuse.groups[pgi].mon.lock()) {
                    damageGlobalBox(pm, fuse.handleVisBox, HANDLE_PAD + 10.0);
                    pm->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
            }
        }
    }

    // Check curved liquid-glass group grab handle first (only active while revealed)
    const SHandleHit hHit = findHandleAt(*this, pos);
    if (hHit.hit) {
        setFuseCursor(*this, "grab");
        const bool changed = !fuse.handleHover || fuse.handleHoverId != hHit.grpId;
        fuse.handleHover    = true;
        fuse.handleHoverId  = hHit.grpId;
        fuse.handleHoverBox = hHit.box;
        if (fuse.handleHoverA.to < 0.99)
            fuse.handleHoverA.set(1.0, 90.0, !animationsOn());
        if (fuse.hoverValid) {
            fuse.hoverValid = false;
            fuse.hoverA.set(0.0, 100.0, !animationsOn());
        }
        if (changed || fuse.handleHoverA.running) {
            if (Animation::mgr())
                Animation::mgr()->requestTick();
            const int gi = findGroupIdx(*this, hHit.grpId);
            if (gi >= 0) {
                if (const auto mon = fuse.groups[gi].mon.lock()) {
                    damageGlobalBox(mon, hHit.box, HANDLE_PAD + 8.0);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
            }
        }
        return false;
    }

    if (fuse.handleHover) {
        const CBox     oldHb    = fuse.handleHoverBox;
        const uint64_t oldGrpId = fuse.handleHoverId;
        fuse.handleHover        = false;
        fuse.handleHoverA.set(0.0, 120.0, !animationsOn());
        if (Animation::mgr())
            Animation::mgr()->requestTick();
        const int gi = findGroupIdx(*this, oldGrpId);
        if (gi >= 0) {
            if (const auto mon = fuse.groups[gi].mon.lock()) {
                damageGlobalBox(mon, oldHb, HANDLE_PAD + 8.0);
                mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            }
        }
    }

    const SSeamHit hit = findSeamAt(*this, pos);
    if (hit.hit) {
        setFuseCursor(*this, hit.vert ? "ew-resize" : "ns-resize");
        const bool changed = !fuse.hoverValid || fuse.hoverGrpId != hit.grpId || fuse.hoverNode != hit.node;
        fuse.hoverValid    = true;
        fuse.hoverGrpId    = hit.grpId;
        fuse.hoverNode     = hit.node;
        fuse.hoverVert     = hit.vert;
        fuse.hoverSeam     = hit.seam;
        if (fuse.hoverA.to < 0.99)
            fuse.hoverA.set(1.0, 90.0, !animationsOn());
        if (changed || fuse.hoverA.running) {
            if (Animation::mgr())
                Animation::mgr()->requestTick();
            const int gi = findGroupIdx(*this, hit.grpId);
            if (gi >= 0) {
                if (const auto mon = fuse.groups[gi].mon.lock()) {
                    damageGlobalBox(mon, hit.seam, 14.0);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
            }
        }
    } else {
        if (!fuse.cursorShape.empty())
            setFuseCursor(*this, "");
        if (fuse.hoverValid) {
            const CBox     oldSeam  = fuse.hoverSeam;
            const uint64_t oldGrpId = fuse.hoverGrpId;
            fuse.hoverValid         = false;
            fuse.hoverA.set(0.0, 120.0, !animationsOn());
            if (Animation::mgr())
                Animation::mgr()->requestTick();
            const int gi = findGroupIdx(*this, oldGrpId);
            if (gi >= 0) {
                if (const auto mon = fuse.groups[gi].mon.lock()) {
                    damageGlobalBox(mon, oldSeam, 14.0);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
            }
        }
    }
    return false;
}

bool CManager::fuseOnButton(bool press, uint32_t button, Vec2 pos) {
    if (!press) {
        if (fuse.swallowedBtn != 0xFFFFFFFF && button == fuse.swallowedBtn) {
            fuse.swallowedBtn = 0xFFFFFFFF;
            if (fuse.divDragging)
                endDividerDrag(*this, true);
            if (fuse.handleDragging)
                endHandleDrag(*this, true);
            return true;
        }
        return false;
    }

    // While dragging a divider or group handle, swallow secondary presses instead of overwriting `swallowedBtn`!
    if (fuse.divDragging || fuse.handleDragging)
        return true;

    if (button != BTN_LEFT_CODE && button != BTN_MIDDLE_CODE)
        return false;

    // 1. Curved liquid-glass group grab handle: left-drag moves the ENTIRE group; double-click toggles full size;
    //    middle-click ungroups it cleanly!
    {
        const SHandleHit hHit = findHandleAt(*this, pos);
        const int        hgi  = hHit.hit ? findGroupIdx(*this, hHit.grpId) : -1;
        if (hgi >= 0) {
            fuse.swallowedBtn = button;
            if (button == BTN_MIDDLE_CODE) {
                setFuseCursor(*this, "");
                fuse.handleHover = false;
                auto&        g   = fuse.groups[hgi];
                const auto   mon = g.mon.lock();
                const double gGap = g.gap > 0.5 ? g.gap : fuseGapPx(*this);
                if (mon) {
                    damageGroupPerimeter(mon, g, gGap);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
                fuse.groups.erase(fuse.groups.begin() + hgi);
                rebuildGroupIndex(*this);
                return true;
            }
            // Double-click (< 320 ms on the same group's tab) -> toggle full workspace size.
            const auto   now = Clock::now();
            const double ms  = std::chrono::duration<double, std::milli>(now - fuse.lastHandleClickAt).count();
            if (ms < 320.0 && fuse.lastHandleClickGrpId == hHit.grpId) {
                fuse.lastHandleClickGrpId = 0;
                toggleGroupFullSize(*this, hgi);
                return true;
            }
            fuse.lastHandleClickAt    = now;
            fuse.lastHandleClickGrpId = hHit.grpId;

            auto& g                  = fuse.groups[hgi];
            fuse.handleDragging      = true;
            fuse.handleGrpId         = hHit.grpId;
            fuse.handleGrabStart     = pos;
            fuse.handleCursor        = pos;
            fuse.handleGrpStartOuter = g.outer;
            fuse.handleDragOffX      = hHit.box.x - g.outer.x;
            fuse.handleDirty         = false;
            fuse.handleRaised        = false;
            setFuseCursor(*this, "grabbing");
            if (const auto mon = g.mon.lock()) {
                damageGroupPerimeter(mon, g, g.gap > 0.5 ? g.gap : fuseGapPx(*this));
                mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            }
            if (Animation::mgr())
                Animation::mgr()->requestTick();
            return true;
        }
    }

    const SSeamHit hit = findSeamAt(*this, pos);
    const int      gi  = hit.hit ? findGroupIdx(*this, hit.grpId) : -1;
    if (gi < 0)
        return false;

    fuse.swallowedBtn = button;

    if (button == BTN_MIDDLE_CODE) {
        setFuseCursor(*this, "");
        fuse.hoverValid = false;
        cutSeamInGroup(*this, hit.grpId, hit.node);
        return true;
    }

    // Double-click (< 320 ms on same seam) -> reset ratio to 50/50!
    const auto   now = Clock::now();
    const double ms  = std::chrono::duration<double, std::milli>(now - fuse.lastClickAt).count();
    if (ms < 320.0 && fuse.lastClickGrpId == hit.grpId && fuse.lastClickNode == hit.node) {
        fuse.lastClickGrpId = 0;
        fuse.lastClickNode  = -1;
        auto&        g      = fuse.groups[gi];
        const double gGap   = g.gap > 0.5 ? g.gap : fuseGapPx(*this);
        g.n[hit.node].ratio = 0.5;
        layoutSubtree(g, hit.node, g.n[hit.node].box, gGap);
        SLeafList leaves;
        collectLeaves(g, hit.node, leaves);
        for (int8_t li : leaves)
            commitLeafAnimated(g.n[li]);
        if (const auto mon = g.mon.lock()) {
            damageGroupPerimeter(mon, g, gGap);
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        }
        return true;
    }
    fuse.lastClickAt    = now;
    fuse.lastClickGrpId = hit.grpId;
    fuse.lastClickNode  = hit.node;

    // Begin live shared-divider drag
    auto& g          = fuse.groups[gi];
    fuse.divDragging = true;
    fuse.divGrpId    = hit.grpId;
    fuse.divNode     = hit.node;
    fuse.divVert     = hit.vert;
    fuse.divCursor   = pos;
    fuse.divDirty    = false;
    const double mid = hit.vert ? (hit.seam.x + hit.seam.w * 0.5) : (hit.seam.y + hit.seam.h * 0.5);
    fuse.divGrabOff  = (hit.vert ? pos.x : pos.y) - mid;
    setFuseCursor(*this, hit.vert ? "ew-resize" : "ns-resize");

    SLeafList leaves;
    collectLeaves(g, hit.node, leaves);
    for (int8_t li : leaves) {
        if (const auto w = g.n[li].win.lock())
            w->backend().setResizing(true);
    }

    // Stock hyprbars / border-resize defense: cancel any drag started on a group member
    if (g_layoutManager) {
        const auto& dc = g_layoutManager->dragController();
        if (dc && dc->target()) {
            if (const auto tw = dc->target()->window(); tw && fuse.groupOf.contains(tw.get()) && fuse.groupOf[tw.get()] == hit.grpId)
                g_layoutManager->endDragTarget();
        }
    }

    if (Animation::mgr())
        Animation::mgr()->requestTick();
    return true;
}

// ---------------------------------------------------------------------------------------------
// Frame Tick

void CManager::fuseTick(const Clock::time_point& now, double dt, bool& moving) {
    // True 0.000 ms idle fast-path: skip gap config parsing when nothing is active!
    if (fuse.groups.empty() && !fuse.dragging && !fuse.divDragging && !fuse.handleDragging &&
        !fuse.hasCand && !fuse.visCand &&
        !fuse.approachA.running && fuse.approachA.v <= 0.005 &&
        !fuse.hoverA.running && fuse.hoverA.v <= 0.005 &&
        !fuse.handleHoverA.running && fuse.handleHoverA.v <= 0.005 &&
        !fuse.handleVisA.running && fuse.handleVisA.v <= 0.005 &&
        fuse.neckP.settled(0.005) && fuse.neckP.v <= 0.005)
        return;

    const double gap = fuseGapPx(*this);

    // Cancel divider/handle cleanly if Overview, Switcher, or Show Desktop opened mid-drag
    if (fuse.divDragging && (ov.active || sw.active || desk.active))
        endDividerDrag(*this, true);
    if (fuse.handleDragging && (ov.active || sw.active || desk.active))
        endHandleDrag(*this, true);

    // 0. Live whole-group drag via the curved liquid-glass grab handle (coalesced to 1 write per frame!)
    if (fuse.handleDragging) {
        if (g_layoutManager) {
            const auto& dc = g_layoutManager->dragController();
            if (dc && dc->target()) {
                if (const auto tw = dc->target()->window(); tw && fuse.groupOf.contains(tw.get()) && fuse.groupOf[tw.get()] == fuse.handleGrpId)
                    g_layoutManager->endDragTarget();
            }
        }
        const int gi = findGroupIdx(*this, fuse.handleGrpId);
        if (gi < 0 || fuse.groups[gi].suspended) {
            endHandleDrag(*this, false);
        } else if (fuse.handleDirty) {
            fuse.handleDirty  = false;
            auto&        g    = fuse.groups[gi];
            const double gGap = g.gap > 0.5 ? g.gap : gap;
            if (!fuse.handleRaised) {
                raiseGroupMembers(g, nullptr);
                fuse.handleRaised = true;
            }
            const auto   prevMon = g.mon.lock();
            const CBox   prevHb  = prevMon ? groupHandleBox(g.outer, prevMon, nullptr, g.outer.x + fuse.handleDragOffX) : CBox{};
            const double dx      = fuse.handleCursor.x - fuse.handleGrabStart.x;
            const double dy      = fuse.handleCursor.y - fuse.handleGrabStart.y;
            const double nextX   = std::round(fuse.handleGrpStartOuter.x + dx);
            const double nextY   = std::round(fuse.handleGrpStartOuter.y + dy);
            const bool   moved   = (nextX != g.outer.x || nextY != g.outer.y);
            if (moved)
                g.maxed = false;
            if (moved && prevMon) {
                damageGroupPerimeter(prevMon, g, gGap);
                damageGlobalBox(prevMon, prevHb, HANDLE_PAD + 8.0);
            }
            g.outer.x           = nextX;
            g.outer.y           = nextY;
            fuse.handleX.v      = g.outer.x + fuse.handleDragOffX;
            fuse.handleX.target = fuse.handleX.v;
            fuse.handleX.vel    = 0.0;

            // If dragged onto another monitor, smoothly migrate the entire group & workspace!
            if (const auto curMon = monitorAtPoint(fuse.handleCursor); curMon && curMon != prevMon) {
                g.mon = curMon;
                if (curMon->m_activeWorkspace) {
                    g.ws = curMon->m_activeWorkspace;
                    SLeafList leaves;
                    collectLeaves(g, g.root, leaves);
                    for (int8_t li : leaves) {
                        if (const auto lw = g.n[li].win.lock(); lw && lw->mapped() && lw->m_workspace != curMon->m_activeWorkspace)
                            (void)Config::Actions::moveToWorkspace(curMon->m_activeWorkspace, true, lw);
                    }
                }
            }

            layoutSubtree(g, g.root, g.outer, gGap);
            SLeafList leaves;
            collectLeaves(g, g.root, leaves);
            for (int8_t li : leaves)
                commitLeafMove(g.n[li], false);

            if (moved) {
                if (const auto mon = g.mon.lock()) {
                    damageGroupPerimeter(mon, g, gGap);
                    damageGlobalBox(mon, groupHandleBox(g.outer, mon, nullptr, g.outer.x + fuse.handleDragOffX), HANDLE_PAD + 8.0);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
            }
        }
        moving = true;
    }

    // 1. Live shared-divider resize (coalesced to 1 write per frame)
    if (fuse.divDragging) {
        // Stock hyprbars defense: cancel any move or resize drag that snuck onto our group
        if (g_layoutManager) {
            const auto& dc = g_layoutManager->dragController();
            if (dc && dc->target()) {
                if (const auto tw = dc->target()->window(); tw && fuse.groupOf.contains(tw.get()) && fuse.groupOf[tw.get()] == fuse.divGrpId)
                    g_layoutManager->endDragTarget();
            }
        }
        const int gi = findGroupIdx(*this, fuse.divGrpId);
        if (gi < 0 || fuse.groups[gi].suspended) {
            endDividerDrag(*this, false);
        } else if (fuse.divDirty) {
            fuse.divDirty    = false;
            auto&        g   = fuse.groups[gi];
            const double gGap = g.gap > 0.5 ? g.gap : gap;
            auto&        n   = g.n[fuse.divNode];
            if (n.used && !isLeaf(n) && n.a >= 0 && n.b >= 0) {
                const double oldAExt = n.vert ? g.n[n.a].box.w : g.n[n.a].box.h;
                const double oldBExt = n.vert ? g.n[n.b].box.w : g.n[n.b].box.h;
                const double origin  = n.vert ? n.box.x : n.box.y;
                const double total   = n.vert ? n.box.w : n.box.h;
                const double avail   = std::max(2.0, total - gGap);

                const Vec2   mA   = subtreeMinOuter(g, n.a, gGap);
                const Vec2   mB   = subtreeMinOuter(g, n.b, gGap);
                const double minA = n.vert ? mA.x : mA.y;
                const double minB = n.vert ? mB.x : mB.y;

                const double seamMid = (n.vert ? fuse.divCursor.x : fuse.divCursor.y) - fuse.divGrabOff;
                const double newAExt = std::round(std::clamp(seamMid - origin - gGap * 0.5, minA, std::max(minA, avail - minB)));
                const double newBExt = std::max(1.0, avail - newAExt);

                preserveSameAxisChild(g, n.a, n.vert, true, oldAExt, newAExt, gGap);
                preserveSameAxisChild(g, n.b, n.vert, false, oldBExt, newBExt, gGap);

                n.ratio = std::clamp(newAExt / avail, 0.05, 0.95);
                layoutSubtree(g, fuse.divNode, n.box, gGap);
                fuse.hoverSeam = seamBoxOf(g, fuse.divNode, gGap);

                SLeafList leaves;
                collectLeaves(g, fuse.divNode, leaves);
                for (int8_t li : leaves)
                    commitLeafLive(g.n[li], now, false);

                if (const auto mon = g.mon.lock()) {
                    damageGroupPerimeter(mon, g, gGap);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
            }
        }
        moving = true;
    }

    // 2. Step liquid neck spring & approach/hover/reveal animations
    bool ch = false;
    ch |= fuse.approachA.step(now);
    ch |= fuse.hoverA.step(now);
    ch |= fuse.handleHoverA.step(now);
    const bool visStep = fuse.handleVisA.step(now);
    ch |= visStep;
    bool hxStep = false;
    if (fuse.handleVisId != 0 && fuse.handleXInit && !fuse.handleDragging) {
        const double prevX = fuse.handleX.v;
        if (!fuse.handleX.settled(0.25) || std::abs(fuse.handleX.v - fuse.handleX.target) > 0.25) {
            fuse.handleX.step(dt, 280.0, 28.0);
            if (std::abs(fuse.handleX.v - prevX) > 0.08)
                hxStep = true;
        } else {
            fuse.handleX.v   = fuse.handleX.target;
            fuse.handleX.vel = 0.0;
        }
    }
    ch |= hxStep;
    if (visStep || hxStep || (fuse.handleVisId != 0 && fuse.handleVisA.v <= 0.003 && fuse.handleVisA.to <= 0.003)) {
        const int vgi = findGroupIdx(*this, fuse.handleVisId);
        if (vgi >= 0) {
            if (const auto vm = fuse.groups[vgi].mon.lock()) {
                if (fuse.handleVisBox.w > 0)
                    damageGlobalBox(vm, fuse.handleVisBox, HANDLE_PAD + 10.0);
                const CBox curHb  = groupHandleBox(fuse.groups[vgi].outer, vm, nullptr, groupHandleTrackedX(*this, fuse.groups[vgi]));
                fuse.handleVisBox = curHb;
                damageGlobalBox(vm, curHb, HANDLE_PAD + 10.0);
                vm->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            }
        }
        if (!visStep && fuse.handleVisA.v <= 0.003 && fuse.handleVisA.to <= 0.003 && !fuse.handleDragging) {
            fuse.handleVisId = 0;
            fuse.handleXInit = false;
        }
    }

    const double prevNeck = fuse.neckP.v;
    if (!fuse.neckP.settled(0.004) || std::abs(fuse.neckP.v - fuse.neckP.target) > 0.004) {
        fuse.neckP.step(dt, 340.0, 26.0);
        if (std::abs(fuse.neckP.v - prevNeck) > 0.001)
            ch = true;
    } else {
        fuse.neckP.v   = fuse.neckP.target;
        fuse.neckP.vel = 0.0;
    }

    // Clear fade-out visual snapshot once completely faded & retracted
    if (!fuse.hasCand && fuse.visCand && fuse.approachA.v <= 0.005 && fuse.neckP.v <= 0.005) {
        fuse.visCand = false;
        if (!fuse.dragging)
            fuse.dragWin.reset();
    }

    if (ch) {
        moving = true;
        if (const auto mon = fuse.dragMon.lock(); mon && fuse.lastNeckDamage.w > 0) {
            damageGlobalBox(mon, fuse.lastNeckDamage, 24.0);
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        }
    }

    // 3. Validate groups, react to gap config changes, decay fusion pulse, suspend/resume & external changes
    for (int gi = (int)fuse.groups.size() - 1; gi >= 0; --gi) {
        auto& g = fuse.groups[gi];
        ch |= g.glowA.step(now);

        // Re-layout cleanly if user changed `gaps_in` or `fuse_gap` live!
        if (std::abs(g.gap - gap) > 0.5 && !g.suspended) {
            g.gap = gap;
            layoutSubtree(g, g.root, g.outer, g.gap);
            SLeafList gl;
            collectLeaves(g, g.root, gl);
            for (int8_t li : gl)
                commitLeafAnimated(g.n[li]);
            if (const auto mon = g.mon.lock()) {
                damageGroupPerimeter(mon, g, g.gap);
                mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            }
        }
        const double gGap = g.gap > 0.5 ? g.gap : gap;

        if (g.pulse > 0.004) {
            g.pulse = std::max(0.0, g.pulse - dt * 2.4);
            moving  = true;
            if (const auto mon = g.mon.lock()) {
                damageGroupPerimeter(mon, g, gGap);
                mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            }
        }

        SLeafList leaves;
        collectLeaves(g, g.root, leaves);

        bool   anyFullscreen = false;
        int8_t badLeaf       = -1;
        for (int8_t li : leaves) {
            const auto w = g.n[li].win.lock();
            if (!w || !w->mapped() || w->isHidden() || !w->isFloating() ||
                w->m_workspace != g.ws.lock() || w->m_monitor.lock() != g.mon.lock() ||
                (w->m_state & Desktop::View::WINDOW_STATE_PINNED) ||
                w->grouping().group() != nullptr) {
                badLeaf = li;
                break;
            }
            if (const auto* s = find(w); s && (s->widget || s->boxed || s->parked || s->dead)) {
                badLeaf = li;
                break;
            }
            if (Fullscreen::controller()->isFullscreen(w))
                anyFullscreen = true;
        }
        if (badLeaf >= 0) {
            removeLeafFromGroup(*this, g.id, badLeaf, true);
            continue;
        }

        if (anyFullscreen && !g.suspended) {
            g.suspended = true;
            if (const auto mon = g.mon.lock())
                damageGroupPerimeter(mon, g, gGap);
            continue;
        }
        if (!anyFullscreen && g.suspended) {
            g.suspended = false;
            layoutSubtree(g, g.root, g.outer, gGap);
            for (int8_t li : leaves)
                commitLeafAnimated(g.n[li]);
            if (const auto mon = g.mon.lock()) {
                damageGroupPerimeter(mon, g, gGap);
                mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
            }
            continue;
        }
        if (g.suspended)
            continue;

        const bool weDrive = (fuse.inGroupDrag && fuse.dragGrpId == g.id) || (fuse.divDragging && fuse.divGrpId == g.id) ||
                             (fuse.handleDragging && fuse.handleGrpId == g.id);
        if (weDrive)
            continue;

        for (int8_t li : leaves) {
            const auto w = g.n[li].win.lock();
            if (!w)
                continue;
            const CBox   actual = outerBoxOf(w);
            const CBox   expect = g.n[li].box;
            const double dx = actual.x - expect.x, dy = actual.y - expect.y;
            const double dw = actual.w - expect.w, dh = actual.h - expect.h;
            if (std::abs(dx) < 2.0 && std::abs(dy) < 2.0 && std::abs(dw) < 2.0 && std::abs(dh) < 2.0)
                continue;

            // Pure translation (e.g. keybind move): translate entire group
            if (std::abs(dw) < 2.0 && std::abs(dh) < 2.0) {
                if (const auto mon = g.mon.lock())
                    damageGroupPerimeter(mon, g, gGap);
                g.outer.x = std::round(g.outer.x + dx);
                g.outer.y = std::round(g.outer.y + dy);
                g.maxed   = false;
                layoutSubtree(g, g.root, g.outer, gGap);
                for (int8_t ol : leaves) {
                    if (ol != li)
                        commitLeafMove(g.n[ol], true);
                }
                if (const auto mon = g.mon.lock()) {
                    damageGroupPerimeter(mon, g, gGap);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
                break;
            }

            // Native border / SUPER+right resize: update outer edges or internal ancestor divider live
            const CBox   prevOuter = g.outer;
            const double dL        = actual.x - expect.x;
            const double dR        = (actual.x + actual.w) - (expect.x + expect.w);
            const double dT        = actual.y - expect.y;
            const double dB        = (actual.y + actual.h) - (expect.y + expect.h);

            const bool atOuterL = std::abs(expect.x - g.outer.x) < 2.0;
            const bool atOuterR = std::abs((expect.x + expect.w) - (g.outer.x + g.outer.w)) < 2.0;
            const bool atOuterT = std::abs(expect.y - g.outer.y) < 2.0;
            const bool atOuterB = std::abs((expect.y + expect.h) - (g.outer.y + g.outer.h)) < 2.0;

            bool changed = false;
            if (atOuterL && std::abs(dL) >= 2.0) {
                g.outer.x += dL;
                g.outer.w -= dL;
                changed = true;
            }
            if (atOuterR && std::abs(dR) >= 2.0) {
                g.outer.w += dR;
                changed = true;
            }
            if (atOuterT && std::abs(dT) >= 2.0) {
                g.outer.y += dT;
                g.outer.h -= dT;
                changed = true;
            }
            if (atOuterB && std::abs(dB) >= 2.0) {
                g.outer.h += dB;
                changed = true;
            }

            auto adjustAncestor = [&](bool wantVert, bool isRightOrBottomEdge, double newEdgePos) {
                int8_t cur = li;
                while (g.n[cur].parent >= 0) {
                    const int8_t p = g.n[cur].parent;
                    if (g.n[p].vert == wantVert) {
                        const bool isA = (g.n[p].a == cur);
                        if ((isRightOrBottomEdge && isA) || (!isRightOrBottomEdge && !isA)) {
                            const double orig  = wantVert ? g.n[p].box.x : g.n[p].box.y;
                            const double ext   = wantVert ? g.n[p].box.w : g.n[p].box.h;
                            const double avail = std::max(2.0, ext - gGap);
                            const double aExt  = isA ? (newEdgePos - orig) : (newEdgePos - gGap - orig);
                            g.n[p].ratio       = std::clamp(aExt / avail, 0.08, 0.92);
                            changed            = true;
                            return;
                        }
                    }
                    cur = p;
                }
            };
            if (!atOuterR && std::abs(dR) >= 2.0)
                adjustAncestor(true, true, actual.x + actual.w);
            if (!atOuterL && std::abs(dL) >= 2.0)
                adjustAncestor(true, false, actual.x);
            if (!atOuterB && std::abs(dB) >= 2.0)
                adjustAncestor(false, true, actual.y + actual.h);
            if (!atOuterT && std::abs(dT) >= 2.0)
                adjustAncestor(false, false, actual.y);

            if (changed) {
                g.maxed          = false;
                const Vec2 minSz = subtreeMinOuter(g, g.root, gGap);
                g.outer.w        = std::max(minSz.x, std::round(g.outer.w));
                g.outer.h        = std::max(minSz.y, std::round(g.outer.h));
                g.outer.x        = std::round(g.outer.x);
                g.outer.y        = std::round(g.outer.y);
                layoutSubtree(g, g.root, g.outer, gGap);
                for (int8_t ol : leaves)
                    commitLeafLive(g.n[ol], now, false);
                if (const auto mon = g.mon.lock()) {
                    damageBoxOutline(mon, prevOuter, 20.0);
                    damageGroupPerimeter(mon, g, gGap);
                    mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
                }
            }
            break;
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Rendering: True Occlusion-Clipped Liquid Metaball Neck, Molten Rim Cutout, Warm Group Halo

void CManager::fuseDrawOverlay(Render::CRenderContext& ctx, bool backdrop) {
    if (backdrop || ov.active || sw.active || sw.visual || desk.active)
        return;

    const auto mon = ctx.m_data.pMonitor.lock();
    if (!mon)
        return;

    const double S       = mon->m_scale;
    const double gap     = fuseGapPx(*this);
    const int    glowCfg = m_opt.fuseGlow; // 0=off, 1=accent (Omarchy theme), 2=warm, 3=subtle
    const bool   useWarm = (glowCfg == 2);
    const double glowMul = (glowCfg == 0) ? 0.0 : (glowCfg == 3 ? 0.45 : 1.0);
    const auto   pal     = boxPalette();

    auto col = [&](double a) {
        if (useWarm)
            return CHyprColor(0.99F, 0.82F, 0.56F, (float)std::clamp(a, 0.0, 1.0));
        return CHyprColor((float)pal.accent.r, (float)pal.accent.g, (float)pal.accent.b, (float)std::clamp(a, 0.0, 1.0));
    };
    auto rimCol = [&](double a) {
        if (useWarm)
            return CHyprColor(1.0F, 0.96F, 0.86F, (float)std::clamp(a, 0.0, 1.0));
        return CHyprColor((float)std::min(1.0, pal.accent.r * 0.45 + 0.55),
                          (float)std::min(1.0, pal.accent.g * 0.45 + 0.55),
                          (float)std::min(1.0, pal.accent.b * 0.45 + 0.55),
                          (float)std::clamp(a, 0.0, 1.0));
    };
    auto toPx = [&](CBox b) {
        b.x -= mon->m_position.x;
        b.y -= mon->m_position.y;
        return b.scale(S);
    };

    // Draw outer halo + crisp luminous rim ONCE using `ctx.saveDrawState()` + `ctx.m_data.damage` (true occlusion,
    // zero multi-rect opacity doubling, logical `borderSize` so HiDPI 2x never double-scales!).
    auto drawGlowBorder = [&](const CBox& logBox, double round, double alpha, const CRegion& clip) {
        if (alpha <= 0.01 || logBox.w < 8.0 || logBox.h < 8.0 || clip.empty())
            return;
        const CBox bPx = toPx(logBox);
        auto       st  = ctx.saveDrawState();

        // Outer halo rings — tighter and sharper in Omarchy theme mode, softer in Warm mode
        for (int pass = 2; pass >= 1; --pass) {
            CBox         hb = bPx;
            const double ex = (useWarm ? (pass == 2 ? 5.5 : 2.5) : (pass == 2 ? 4.0 : 1.8)) * S;
            hb.expand(ex);
            const double a = (useWarm ? (pass == 2 ? 0.18 : 0.34) : (pass == 2 ? 0.14 : 0.28)) * alpha;
            CRegion      r = clip;
            r.intersect(CBox{hb}.expand(std::ceil(6.0 * S)));
            if (r.empty())
                continue;
            ctx.m_data.damage = r;
            Render::GL::g_pHyprOpenGL->renderBorder(ctx, hb, Config::CGradientValueData{col(1.0)},
                                                    {.round = (int)std::lround((round + ex / S) * S),
                                                     .borderSize = (pass == 2 ? (useWarm ? 4 : 3) : 2),
                                                     .a = (float)a});
        }
        // Crisp luminous rim
        CRegion rc = clip;
        rc.intersect(CBox{bPx}.expand(std::ceil(4.0 * S)));
        if (!rc.empty()) {
            ctx.m_data.damage = rc;
            Render::GL::g_pHyprOpenGL->renderBorder(ctx, bPx, Config::CGradientValueData{rimCol(1.0)},
                                                    {.round = (int)std::lround(round * S),
                                                     .borderSize = 2,
                                                     .a = (float)(0.88 * alpha)});
        }
    };

    // ---- 1. Active fused groups: unified outer glow + elastic pull neck + shared divider highlight ----
    for (const auto& g : fuse.groups) {
        if (!groupVisibleOn(g, mon))
            continue;

        const double gGap = g.gap > 0.5 ? g.gap : gap;
        SLeafList    leaves;
        collectLeaves(g, g.root, leaves);

        std::array<const void*, 8> keys{};
        int                        keyN = 0;
        CBox                       visOuter{};
        double                     round = 10.0;
        for (int8_t li : leaves) {
            if (g.n[li].key && keyN < 8)
                keys[keyN++] = g.n[li].key;
            if (const auto w = g.n[li].win.lock()) {
                visOuter = boxUnion(visOuter, visualOuterBoxOf(w));
                round    = std::max(round, (double)w->presentation().rounding());
            }
        }
        if (visOuter.w < 10.0 || visOuter.h < 10.0)
            continue;

        // Use min leaf stacking index so any unrelated window stacked between members cleanly occludes the group halo.
        const int     grpMinStack = minSubtreeStackIdx(g, g.root);
        const CRegion clip        = buildOccludedDamageAt(ctx, mon, grpMinStack, keys.data(), keyN);
        if (clip.empty())
            continue;

        const bool   activeGrp = (fuse.inGroupDrag && fuse.dragGrpId == g.id) || (fuse.divDragging && fuse.divGrpId == g.id) ||
                                 (fuse.handleDragging && fuse.handleGrpId == g.id);
        const bool   hGrab     = fuse.handleDragging && fuse.handleGrpId == g.id;
        const bool   hHov      = fuse.handleHover && fuse.handleHoverId == g.id;
        const double baseA     = (0.28 + 0.55 * g.pulse + (activeGrp ? 0.35 : 0.0) + (hHov ? 0.20 * fuse.handleHoverA.v : 0.0)) * g.glowA.v * glowMul;

        // Persistent internal seam fusion fill: keeps the smoked-crystal + theme-accent liquid bridge visibly
        // uniting every internal gap (and T-junction) between fused windows instead of leaving transparent gaps!
        if (glowMul > 0.001 && g.glowA.v > 0.01) {
            const CBox visOuterPx = toPx(visOuter);
            CRegion    grpClip    = clip;
            grpClip.intersect(visOuterPx);
            if (!grpClip.empty()) {
                const auto ramp    = fuseRampTex(useWarm);
                const bool pulling = (fuse.inGroupDrag && fuse.dragGrpId == g.id && !fuse.groupMove &&
                                      fuse.pullTension > 0.04 && fuse.dragNodeIdx >= 0);

                auto seamBgCol = [&](double a) {
                    if (useWarm)
                        return CHyprColor(0.44F, 0.31F, 0.17F, (float)std::clamp(a, 0.0, 1.0));
                    const double bgR = std::clamp((double)pal.bg.r, 0.03, 0.22);
                    const double bgG = std::clamp((double)pal.bg.g, 0.03, 0.22);
                    const double bgB = std::clamp((double)pal.bg.b, 0.04, 0.24);
                    return CHyprColor((float)vitro::lerp(bgR, (double)pal.accent.r, 0.24),
                                      (float)vitro::lerp(bgG, (double)pal.accent.g, 0.24),
                                      (float)vitro::lerp(bgB, (double)pal.accent.b, 0.24),
                                      (float)std::clamp(a, 0.0, 1.0));
                };

                for (int8_t ni = 0; ni < (int8_t)g.n.size(); ++ni) {
                    const auto& sn = g.n[ni];
                    if (!sn.used || isLeaf(sn) || sn.a < 0 || sn.b < 0)
                        continue;
                    if (pulling && isAncestorNode(g, ni, fuse.dragNodeIdx))
                        continue;

                    const CBox boxA = visualSubtreeBox(g, sn.a);
                    const CBox boxB = visualSubtreeBox(g, sn.b);
                    if (boxA.w < 4.0 || boxA.h < 4.0 || boxB.w < 4.0 || boxB.h < 4.0)
                        continue;

                    const bool   vGap = sn.vert;
                    const double w0   = vGap ? (boxA.x + boxA.w) : (boxA.y + boxA.h);
                    const double w1   = vGap ? boxB.x : boxB.y;
                    const double gapW = w1 - w0;
                    if (gapW <= 0.5 || gapW > 84.0)
                        continue;

                    const double rawS0 = vGap ? std::max(boxA.y, boxB.y) : std::max(boxA.x, boxB.x);
                    const double rawS1 = vGap ? std::min(boxA.y + boxA.h, boxB.y + boxB.h) : std::min(boxA.x + boxA.w, boxB.x + boxB.w);
                    if (rawS1 <= rawS0 + 8.0)
                        continue;

                    const double loc0 = w0 - (vGap ? mon->m_position.x : mon->m_position.y);
                    const double loc1 = w1 - (vGap ? mon->m_position.x : mon->m_position.y);
                    const double s0   = rawS0 - (vGap ? mon->m_position.y : mon->m_position.x);
                    const double s1   = rawS1 - (vGap ? mon->m_position.y : mon->m_position.x);

                    const bool   thisDrag = (fuse.divDragging && fuse.divGrpId == g.id && fuse.divNode == ni);
                    const bool   thisHov  = thisDrag || (fuse.hoverValid && fuse.hoverGrpId == g.id && fuse.hoverNode == ni);
                    const double thisHA   = thisDrag ? 1.0 : (thisHov ? fuse.hoverA.v : 0.0);
                    const double seamA    = std::clamp((0.72 + 0.28 * g.pulse + (activeGrp ? 0.18 : 0.0) + 0.25 * thisHA) * g.glowA.v * glowMul, 0.0, 1.0);
                    const double bgK      = std::clamp(1.0 - (gapW - gGap - 2.0) / 14.0, 0.0, 1.0);

                    // 1) Smoked-crystal glass channel fill: eliminates transparent wallpaper gaps between joined windows
                    if (bgK > 0.01 && seamA > 0.01) {
                        const CBox chanPx = vGap ? CBox{loc0 * S, s0 * S, (loc1 - loc0) * S, (s1 - s0) * S}
                                                 : CBox{s0 * S, loc0 * S, (s1 - s0) * S, (loc1 - loc0) * S};
                        CRegion rBg = grpClip;
                        rBg.intersect(chanPx);
                        if (!rBg.empty()) {
                            const double bgAlpha = std::clamp((glowCfg == 3 ? 0.56 : 0.84) * bgK * g.glowA.v, 0.0, 0.92);
                            Render::GL::g_pHyprOpenGL->renderRect(ctx, chanPx, seamBgCol(bgAlpha), {.damage = &rBg});
                        }
                    }

                    // 2) Persistent liquid-glass meniscus bridge mesh (same optical material as approach!)
                    if (ramp && seamA > 0.01) {
                        const double pad = 16.0;
                        const CBox   ext = vGap ? CBox{(loc0 - pad) * S, (s0 - pad) * S, (loc1 - loc0 + 2 * pad) * S, (s1 - s0 + 2 * pad) * S}
                                                : CBox{(s0 - pad) * S, (loc0 - pad) * S, (s1 - s0 + 2 * pad) * S, (loc1 - loc0 + 2 * pad) * S};
                        m_scratchV1.clear();
                        buildLiquidNeckMesh(m_scratchV1, ext, vGap, loc0, loc1, s0, s1, 1.0, S);
                        if (!m_scratchV1.empty()) {
                            CRegion rMesh = grpClip;
                            rMesh.intersect(ext);
                            if (!rMesh.empty()) {
                                Render::GL::g_pHyprOpenGL->renderTextureMesh(ctx, ramp, ext, m_scratchV1,
                                                                             {.damage = &rMesh, .a = (float)seamA, .allowCustomUV = true});
                            }
                        }
                    }

                    // 3) Luminous fusion core spine down the seam centerline (connects cleanly into perpendicular T-junctions!)
                    if (bgK > 0.05 && seamA > 0.01 && (s1 - s0) > 16.0) {
                        const double outerS0 = vGap ? visOuter.y : visOuter.x;
                        const double outerS1 = vGap ? (visOuter.y + visOuter.h) : (visOuter.x + visOuter.w);
                        const double tJoin   = std::min(gGap * 0.5, 9.0);
                        const double cS0     = (rawS0 > outerS0 + 2.5) ? (s0 - tJoin) : (s0 + 4.0);
                        const double cS1     = (rawS1 < outerS1 - 2.5) ? (s1 + tJoin) : (s1 - 4.0);
                        const double mid     = (loc0 + loc1) * 0.5;
                        const double coreT   = std::clamp(gapW * 0.22, 1.5, 3.0);
                        const double glowT   = std::clamp(gapW * 0.65, 3.5, 8.0);
                        if (cS1 > cS0 + 4.0) {
                            const CBox gPx = vGap ? CBox{(mid - glowT * 0.5) * S, cS0 * S, glowT * S, (cS1 - cS0) * S}
                                                  : CBox{cS0 * S, (mid - glowT * 0.5) * S, (cS1 - cS0) * S, glowT * S};
                            const CBox cPx = vGap ? CBox{(mid - coreT * 0.5) * S, cS0 * S, coreT * S, (cS1 - cS0) * S}
                                                  : CBox{cS0 * S, (mid - coreT * 0.5) * S, (cS1 - cS0) * S, coreT * S};
                            CRegion rLine = grpClip;
                            rLine.intersect(gPx);
                            if (!rLine.empty()) {
                                Render::GL::g_pHyprOpenGL->renderRect(ctx, gPx, col(0.24 * seamA * bgK),
                                                                      {.damage = &rLine, .round = (int)std::lround(glowT * 0.5 * S)});
                                Render::GL::g_pHyprOpenGL->renderRect(ctx, cPx, rimCol(0.42 * seamA * bgK),
                                                                      {.damage = &rLine, .round = (int)std::lround(coreT * 0.5 * S)});
                            }
                        }
                    }
                }
            }
        }

        // Keep the group's glowing perimeter continuous and unbroken.
        if (baseA > 0.01)
            drawGlowBorder(visOuter, round, std::min(1.0, baseA), clip);

        // Curved liquid-glass grab tab: hidden by default; emerges smoothly out from behind the group's
        // outer edge when the cursor approaches any window header in the group (0 px overlap onto headers!).
        const double vis = hGrab ? 1.0 : ((fuse.handleVisId == g.id) ? std::clamp(fuse.handleVisA.v, 0.0, 1.0) : 0.0);
        if (vis > 0.01 && g.glowA.v > 0.02) {
            bool       handleBot = false;
            const CBox handleBox = groupHandleBox(visOuter, mon, &handleBot, groupHandleTrackedX(*this, g));
            const int  hState    = hGrab ? 2 : (hHov ? 1 : 0);
            const auto hTex      = fuseHandleTex(S, useWarm, hState, handleBot);
            if (hTex) {
                // Slide organically out of the group edge as `vis` eases 0 -> 1, clipped strictly outside `visOuter`
                // so it never overlaps the header even mid-animation!
                const double slide   = (1.0 - vis) * (HANDLE_H * 0.72);
                CBox         drawLog = handleBox;
                drawLog.y += handleBot ? -slide : slide;
                drawLog.expand(HANDLE_PAD);
                const CBox drawPx = toPx(drawLog);

                // Clip strictly to the exterior side of the group edge (above `visOuter.y` or below `visOuter.y + h`)
                const CBox extClip = handleBot
                                         ? toPx(CBox{handleBox.x - HANDLE_PAD, visOuter.y + visOuter.h + 1.0, handleBox.w + 2.0 * HANDLE_PAD, HANDLE_H + HANDLE_PAD + 4.0})
                                         : toPx(CBox{handleBox.x - HANDLE_PAD, visOuter.y - HANDLE_H - HANDLE_PAD - 4.0, handleBox.w + 2.0 * HANDLE_PAD, HANDLE_H + HANDLE_PAD + 3.0});
                CRegion hr = clip;
                hr.intersect(extClip);
                if (!hr.empty()) {
                    const double ha = std::clamp(vis * (0.90 + 0.10 * (hGrab ? 1.0 : (hHov ? fuse.handleHoverA.v : 0.0))) * g.glowA.v, 0.0, 1.0);
                    Render::GL::g_pHyprOpenGL->renderTexture(ctx, hTex, drawPx, {.damage = &hr, .a = (float)ha});
                }
            }
        }

        // Elastic pull liquid tension neck: walk ALL ancestors so pulling away from ANY adjacent sibling
        // (e.g. pulling Photos right away from Doc OR down away from Reminders) stretches a glowing liquid neck!
        if (fuse.inGroupDrag && fuse.dragGrpId == g.id && !fuse.groupMove && fuse.pullTension > 0.04 && fuse.dragNodeIdx >= 0) {
            const auto dw   = fuse.dragWin.lock();
            const auto ramp = fuseRampTex(useWarm);
            if (dw && ramp) {
                const CBox db  = visualOuterBoxOf(dw);
                int8_t     cur = fuse.dragNodeIdx;
                while (cur >= 0 && g.n[cur].parent >= 0) {
                    const int8_t p      = g.n[cur].parent;
                    const int8_t sibIdx = (g.n[p].a == cur) ? g.n[p].b : g.n[p].a;
                    const bool   isA    = (g.n[p].a == cur);
                    cur                 = p;
                    if (sibIdx < 0 || !g.n[sibIdx].used)
                        continue;
                    const CBox   sb   = g.n[sibIdx].box;
                    const bool   vGap = g.n[p].vert;
                    const double w0   = vGap ? (isA ? (db.x + db.w) : (sb.x + sb.w)) : (isA ? (db.y + db.h) : (sb.y + sb.h));
                    const double w1   = vGap ? (isA ? sb.x : db.x) : (isA ? sb.y : db.y);
                    const double loc0 = w0 - (vGap ? mon->m_position.x : mon->m_position.y);
                    const double loc1 = w1 - (vGap ? mon->m_position.x : mon->m_position.y);
                    const double raw0 = vGap ? std::max(db.y, sb.y) : std::max(db.x, sb.x);
                    const double raw1 = vGap ? std::min(db.y + db.h, sb.y + sb.h) : std::min(db.x + db.w, sb.x + sb.w);
                    const double ins  = std::min(round, std::max(0.0, (raw1 - raw0) * 0.22));
                    const double s0   = (raw0 + ins) - (vGap ? mon->m_position.y : mon->m_position.x);
                    const double s1   = (raw1 - ins) - (vGap ? mon->m_position.y : mon->m_position.x);
                    if (loc1 > loc0 + gGap + 1.5 && s1 > s0 + 12.0) {
                        const double tensP = std::clamp(1.0 - fuse.pullTension * 0.78, 0.14, 0.90);
                        const CBox   ext   = vGap ? CBox{(loc0 - 16.0) * S, (s0 - 16.0) * S, (loc1 - loc0 + 32.0) * S, (s1 - s0 + 32.0) * S}
                                                  : CBox{(s0 - 16.0) * S, (loc0 - 16.0) * S, (s1 - s0 + 32.0) * S, (loc1 - loc0 + 32.0) * S};
                        m_scratchV1.clear();
                        buildLiquidNeckMesh(m_scratchV1, ext, vGap, loc0, loc1, s0, s1, tensP, S);
                        if (!m_scratchV1.empty()) {
                            CRegion r = clip;
                            r.intersect(ext);
                            if (!r.empty()) {
                                Render::GL::g_pHyprOpenGL->renderTextureMesh(ctx, ramp, ext, m_scratchV1,
                                                                             {.damage = &r, .a = (float)(0.92 * (1.0 - fuse.pullTension * 0.28)), .allowCustomUV = true});
                            }
                        }
                    }
                }
            }
        }

        // Hovered or actively dragged shared divider pill (single draw with `.damage = &r`, zero rect loops!)
        const bool   isHov = (fuse.hoverValid && fuse.hoverGrpId == g.id) || (fuse.divDragging && fuse.divGrpId == g.id);
        const double ha    = (fuse.divDragging && fuse.divGrpId == g.id) ? 1.0 : (isHov ? fuse.hoverA.v : 0.0);
        if (ha > 0.01) {
            const int8_t ni = (fuse.divDragging && fuse.divGrpId == g.id) ? fuse.divNode : fuse.hoverNode;
            if (ni >= 0 && g.n[ni].used && !isLeaf(g.n[ni])) {
                const CBox   seam  = seamBoxOf(g, ni, gGap);
                const bool   vert  = g.n[ni].vert;
                const double lineT = fuse.divDragging ? 3.0 : 2.0;
                const CBox   lineB = vert ? CBox{seam.x + (seam.w - lineT) * 0.5, seam.y + 8.0, lineT, std::max(8.0, seam.h - 16.0)}
                                          : CBox{seam.x + 8.0, seam.y + (seam.h - lineT) * 0.5, std::max(8.0, seam.w - 16.0), lineT};
                const double pillL = std::min(44.0, (vert ? seam.h : seam.w) * 0.32);
                const double pillT = fuse.divDragging ? 4.5 : 3.5;
                const CBox   pillB = vert ? CBox{seam.x + (seam.w - pillT) * 0.5, seam.y + (seam.h - pillL) * 0.5, pillT, pillL}
                                          : CBox{seam.x + (seam.w - pillL) * 0.5, seam.y + (seam.h - pillT) * 0.5, pillL, pillT};

                const CBox linePx = toPx(lineB);
                const CBox pillPx = toPx(pillB);
                CRegion    r      = clip;
                r.intersect(CBox{linePx}.expand(std::ceil(4.0 * S)));
                if (!r.empty()) {
                    Render::GL::g_pHyprOpenGL->renderRect(ctx, linePx, col(0.48 * ha), {.damage = &r, .round = (int)std::lround(1.5 * S)});
                    Render::GL::g_pHyprOpenGL->renderRect(ctx, pillPx, rimCol(0.96 * ha), {.damage = &r, .round = (int)std::lround(2.5 * S)});
                }
            }
        }
    }

    // ---- 2. Liquid Metaball Approach Bridge & Molten Borders (kept smoothly during fade-out via `visCand`!) ----
    const double aa = std::clamp(fuse.approachA.v, 0.0, 1.0);
    if (fuse.visCand && (aa > 0.01 || fuse.neckP.v > 0.01) && mon == fuse.dragMon.lock()) {
        const auto dw = fuse.dragWin.lock();
        if (dw && dw->mapped()) {
            const CBox   db    = visualOuterBoxOf(dw);
            const double round = std::max(8.0, (double)dw->presentation().rounding());

            // Separate occlusion clips for dragged window and target window so unrelated windows above the target occlude it cleanly!
            const void*   dragExempt[1] = {dw.get()};
            const CRegion clipDrag      = buildOccludedDamageAt(ctx, mon, windowStackIdx(dw.get()), dragExempt, 1);

            CRegion clipTgt = clipDrag;
            if (fuse.candGrpId != 0) {
                const int gi = findGroupIdx(*this, fuse.candGrpId);
                if (gi >= 0) {
                    SLeafList                  gl;
                    std::array<const void*, 9> ex{};
                    int                        exN = 0;
                    ex[exN++]                      = dw.get();
                    collectLeaves(fuse.groups[gi], fuse.groups[gi].root, gl);
                    for (int8_t li : gl)
                        if (fuse.groups[gi].n[li].key && exN < 9)
                            ex[exN++] = fuse.groups[gi].n[li].key;
                    clipTgt = buildOccludedDamageAt(ctx, mon, minSubtreeStackIdx(fuse.groups[gi], fuse.groups[gi].root), ex.data(), exN);
                }
            } else if (fuse.candKey) {
                const void* ex[2] = {dw.get(), fuse.candKey};
                clipTgt           = buildOccludedDamageAt(ctx, mon, windowStackIdx(fuse.candKey), ex, 2);
            }

            if (fuse.interiorMode && fuse.candPreviewBox.w > 10.0 && fuse.candPreviewBox.h > 10.0) {
                const CBox pPx = toPx(fuse.candPreviewBox);
                CRegion    r   = clipTgt;
                r.intersect(CBox{pPx}.expand(std::ceil(6.0 * S)));
                if (!r.empty()) {
                    Render::GL::g_pHyprOpenGL->renderRect(ctx, pPx, col(0.20 * aa), {.damage = &r, .round = (int)std::lround(round * S)});
                    drawGlowBorder(fuse.candPreviewBox, round, aa, r);
                }
            } else {
                CBox tb = fuse.candTargetBox;
                if (const auto tw = fuse.candWin.lock(); tw && tw->mapped() && !fuse.candWholeSide)
                    tb = visualOuterBoxOf(tw);

                const bool   vGap = (fuse.candSide == 0 || fuse.candSide == 1);
                const double w0   = (fuse.candSide == 0) ? (tb.x + tb.w) :
                                    (fuse.candSide == 1) ? (db.x + db.w) :
                                    (fuse.candSide == 2) ? (tb.y + tb.h) : (db.y + db.h);
                const double w1   = (fuse.candSide == 0) ? db.x :
                                    (fuse.candSide == 1) ? tb.x :
                                    (fuse.candSide == 2) ? db.y : tb.y;
                // Clamp tiny negative overlap (down to -10 px) to a 2 px visual neck so the neck stays visible until disengage!
                const double rawLoc0 = w0 - (vGap ? mon->m_position.x : mon->m_position.y);
                const double rawLoc1 = w1 - (vGap ? mon->m_position.x : mon->m_position.y);
                const double loc0    = (rawLoc1 >= rawLoc0 + 1.0) ? rawLoc0 : ((rawLoc0 + rawLoc1) * 0.5 - 1.5);
                const double loc1    = (rawLoc1 >= rawLoc0 + 1.0) ? rawLoc1 : ((rawLoc0 + rawLoc1) * 0.5 + 1.5);

                const double rawS0 = vGap ? std::max(db.y, tb.y) : std::max(db.x, tb.x);
                const double rawS1 = vGap ? std::min(db.y + db.h, tb.y + tb.h) : std::min(db.x + db.w, tb.x + tb.w);
                const double inset = std::min(round, std::max(0.0, (rawS1 - rawS0) * 0.22));
                const double s0    = (rawS0 + inset) - (vGap ? mon->m_position.y : mon->m_position.x);
                const double s1    = (rawS1 - inset) - (vGap ? mon->m_position.y : mon->m_position.x);

                // Compute neck contact cutout along each facing wall so the luminous window rims melt
                // seamlessly into the liquid neck with ZERO seam line cutting across its base!
                double contact0 = 0.0, contact1 = 0.0;
                const bool haveNeck = (fuse.neckP.v > 0.02 && loc1 > loc0 + 0.5 && s1 > s0 + 8.0);
                CRegion    clipBorderDrag = clipDrag;
                CRegion    clipBorderTgt  = clipTgt;

                const auto ramp = fuseRampTex(useWarm);
                if (ramp && loc1 > loc0 + 0.5 && s1 > s0 + 8.0) {
                    const double pad = 18.0;
                    const CBox   ext = vGap ? CBox{(loc0 - pad) * S, (s0 - pad) * S, (loc1 - loc0 + 2 * pad) * S, (s1 - s0 + 2 * pad) * S}
                                            : CBox{(s0 - pad) * S, (loc0 - pad) * S, (s1 - s0 + 2 * pad) * S, (loc1 - loc0 + 2 * pad) * S};

                    // Cross-fade approach bulges out smoothly as liquid neck grows in (0..0.35)!
                    const double bulgeFade = 1.0 - std::clamp(fuse.neckP.v / 0.35, 0.0, 1.0);
                    const double bulgeK    = std::clamp(1.0 - (loc1 - loc0 - NECK_FORM_DIST) / std::max(1.0, APPROACH_DIST - NECK_FORM_DIST), 0.0, 1.0) * bulgeFade;
                    if (bulgeK > 0.02) {
                        m_scratchV1.clear();
                        buildApproachBulgesMesh(m_scratchV1, ext, vGap, loc0, loc1, s0, s1, bulgeK, S);
                        if (!m_scratchV1.empty()) {
                            CRegion r = clipTgt;
                            r.intersect(ext);
                            if (!r.empty()) {
                                Render::GL::g_pHyprOpenGL->renderTextureMesh(ctx, ramp, ext, m_scratchV1,
                                                                             {.damage = &r, .a = (float)std::clamp(aa * bulgeFade, 0.0, 1.0), .allowCustomUV = true});
                            }
                        }
                    }

                    if (haveNeck) {
                        m_scratchV1.clear();
                        buildLiquidNeckMesh(m_scratchV1, ext, vGap, loc0, loc1, s0, s1, fuse.neckP.v, S, &contact0, &contact1);
                        if (contact1 > contact0 + 4.0) {
                            // Subtract a thin 6 px strip along each wall's contact span from the border clips!
                            const double cutPad = 6.0;
                            const CBox   cut0   = vGap ? CBox{(loc0 - cutPad) * S, contact0 * S, 2 * cutPad * S, (contact1 - contact0) * S}
                                                       : CBox{contact0 * S, (loc0 - cutPad) * S, (contact1 - contact0) * S, 2 * cutPad * S};
                            const CBox   cut1   = vGap ? CBox{(loc1 - cutPad) * S, contact0 * S, 2 * cutPad * S, (contact1 - contact0) * S}
                                                       : CBox{contact0 * S, (loc1 - cutPad) * S, (contact1 - contact0) * S, 2 * cutPad * S};
                            clipBorderTgt.subtract(cut0);
                            clipBorderTgt.subtract(cut1);
                            clipBorderDrag.subtract(cut0);
                            clipBorderDrag.subtract(cut1);
                        }
                    }

                    // Draw both glowing window outlines first (with contact spans melted out), then draw the liquid neck!
                    const double outlineA = aa * (fuse.neckEngaged ? 1.0 : 0.72) * (glowCfg == 0 ? 0.55 : std::max(0.55, glowMul));
                    drawGlowBorder(tb, round, outlineA, clipBorderTgt);
                    drawGlowBorder(db, round, outlineA, clipBorderDrag);

                    if (haveNeck && !m_scratchV1.empty()) {
                        CRegion r = clipTgt;
                        r.intersect(ext);
                        if (!r.empty()) {
                            Render::GL::g_pHyprOpenGL->renderTextureMesh(ctx, ramp, ext, m_scratchV1,
                                                                         {.damage = &r, .a = (float)std::clamp(aa, 0.0, 1.0), .allowCustomUV = true});
                            // Omarchy signature: crisp center energy axis spark along the fusion seam when engaged!
                            if (!useWarm && fuse.neckP.v > 0.30 && contact1 > contact0 + 18.0) {
                                const double sparkK = std::clamp((fuse.neckP.v - 0.30) / 0.55, 0.0, 1.0) * aa;
                                const double midGap = (loc0 + loc1) * 0.5;
                                const double spLen  = std::max(10.0, (contact1 - contact0) * 0.42);
                                const double spMid  = (contact0 + contact1) * 0.5;
                                const CBox   spPx   = vGap ? CBox{(midGap - 1.25) * S, (spMid - spLen * 0.5) * S, 2.5 * S, spLen * S}
                                                           : CBox{(spMid - spLen * 0.5) * S, (midGap - 1.25) * S, spLen * S, 2.5 * S};
                                Render::GL::g_pHyprOpenGL->renderRect(ctx, spPx, rimCol(0.75 * sparkK),
                                                                      {.damage = &r, .round = (int)std::lround(1.5 * S)});
                            }
                        }
                    }
                } else {
                    const double outlineA = aa * (fuse.neckEngaged ? 1.0 : 0.72) * (glowCfg == 0 ? 0.55 : std::max(0.55, glowMul));
                    drawGlowBorder(tb, round, outlineA, clipTgt);
                    drawGlowBorder(db, round, outlineA, clipDrag);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Lifecycle, Lua Actions & Test Diagnostics

void CManager::fuseForget(void* key) {
    if (!key)
        return;
    if (fuse.dragKey == key) {
        fuse.dragging    = false;
        fuse.dragKey     = nullptr;
        fuse.inGroupDrag = false;
        fuse.hasCand     = false;
        fuse.visCand     = false;
        fuse.neckEngaged = false;
    }
    if (fuse.candKey == key) {
        fuse.hasCand     = false;
        fuse.visCand     = false;
        fuse.neckEngaged = false;
        fuse.candKey     = nullptr;
    }
    const auto it = fuse.groupOf.find(key);
    if (it == fuse.groupOf.end())
        return;
    const uint64_t grpId = it->second;
    const int      gi    = findGroupIdx(*this, grpId);
    if (gi < 0)
        return;
    auto& g = fuse.groups[gi];
    for (int8_t i = 0; i < (int8_t)g.n.size(); ++i) {
        if (isLeaf(g.n[i]) && g.n[i].key == key) {
            removeLeafFromGroup(*this, grpId, i, true);
            break;
        }
    }
}

void CManager::fuseOnWorkspace(const PHLWINDOW& w) {
    if (!w)
        return;
    // If dragging a whole group onto another monitor/workspace, bring every sibling along instead of tearing the group apart!
    if (fuse.inGroupDrag && fuse.groupMove && fuse.dragKey == w.get()) {
        const int gi = findGroupIdx(*this, fuse.dragGrpId);
        if (gi >= 0 && w->m_workspace) {
            auto&      g   = fuse.groups[gi];
            const auto nws = w->m_workspace;
            const auto nmn = w->m_monitor.lock();
            g.ws           = nws;
            if (nmn)
                g.mon = nmn;
            SLeafList leaves;
            collectLeaves(g, g.root, leaves);
            for (int8_t li : leaves) {
                const auto lw = g.n[li].win.lock();
                if (!lw || lw == w || !lw->mapped())
                    continue;
                if (lw->m_workspace != nws)
                    (void)Config::Actions::moveToWorkspace(nws, true, lw);
            }
            return;
        }
    }
    fuseForget(w.get());
}

void CManager::fuseOnFullscreen(const PHLWINDOW& w) {
    if (!w)
        return;
    if (fuse.groupOf.contains(w.get()) && Animation::mgr())
        Animation::mgr()->requestTick();
}

void CManager::fuseUnfuse(PHLWINDOW w, bool wholeGroup) {
    if (!w)
        return;
    const auto it = fuse.groupOf.find(w.get());
    if (it == fuse.groupOf.end())
        return;
    const uint64_t grpId = it->second;
    const int      gi    = findGroupIdx(*this, grpId);
    if (gi < 0)
        return;

    if (wholeGroup) {
        if (fuse.divDragging && fuse.divGrpId == grpId)
            endDividerDrag(*this, false);
        if (fuse.handleDragging && fuse.handleGrpId == grpId)
            endHandleDrag(*this, false);
        const auto   mon  = fuse.groups[gi].mon.lock();
        const double gGap = fuse.groups[gi].gap > 0.5 ? fuse.groups[gi].gap : fuseGapPx(*this);
        if (mon) {
            damageGroupPerimeter(mon, fuse.groups[gi], gGap);
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        }
        fuse.groups.erase(fuse.groups.begin() + gi);
        rebuildGroupIndex(*this);
        return;
    }

    auto& g = fuse.groups[gi];
    for (int8_t i = 0; i < (int8_t)g.n.size(); ++i) {
        if (isLeaf(g.n[i]) && g.n[i].key == w.get()) {
            const double preW = g.n[i].preW;
            const double preH = g.n[i].preH;
            const CBox   cur  = g.n[i].box;
            removeLeafFromGroup(*this, grpId, i, true);
            if (preW >= MIN_LEAF_W && preH >= MIN_LEAF_H) {
                const CBox restored{std::round(cur.x + 18.0), std::round(cur.y + 18.0), std::round(preW), std::round(preH)};
                applyOuterAnimated(w, restored);
            }
            break;
        }
    }
}

void CManager::fuseResetAll() {
    if (fuse.divDragging)
        endDividerDrag(*this, false);
    if (fuse.handleDragging)
        endHandleDrag(*this, false);
    setFuseCursor(*this, "");
    const double gap = fuseGapPx(*this);
    for (const auto& g : fuse.groups) {
        if (const auto mon = g.mon.lock()) {
            damageGroupPerimeter(mon, g, g.gap > 0.5 ? g.gap : gap);
            mon->scheduleFrame(Aquamarine::IOutput::AQ_SCHEDULE_ANIMATION);
        }
    }
    fuse = SFuse{};
}

void CManager::fuseShutdown() {
    fuseResetAll();
    m_fuseRampWarm.reset();
    m_fuseRampAccent.reset();
    m_fuseRampAccentRgba = 0;
    m_fuseHandleTex.clear();
}

void CManager::debugFuse() {
    const double gap = fuseGapPx(*this);
    std::string  out = "[vitro] fuse groups=" + std::to_string(fuse.groups.size()) +
                       " mode=" + std::to_string(m_opt.fuseMode) +
                       " gap=" + std::to_string((int)std::lround(gap)) +
                       " neck=" + std::to_string(fuse.neckEngaged ? 1 : 0) +
                       " neckP=" + std::to_string(fuse.neckP.v) +
                       " div=" + std::to_string(fuse.divDragging ? 1 : 0) +
                       " hover=" + std::to_string(fuse.hoverValid ? 1 : 0);
    for (const auto& g : fuse.groups) {
        const double gGap = g.gap > 0.5 ? g.gap : gap;
        out += " | g" + std::to_string(g.id) +
               " outer=" + std::to_string((int)g.outer.x) + "," + std::to_string((int)g.outer.y) + "," +
               std::to_string((int)g.outer.w) + "," + std::to_string((int)g.outer.h) +
               " susp=" + std::to_string(g.suspended ? 1 : 0) + " leaves=[";
        SLeafList leaves;
        collectLeaves(g, g.root, leaves);
        for (int k = 0; k < leaves.n; ++k) {
            const auto& ln = g.n[leaves.data[k]];
            if (k)
                out += ";";
            out += std::to_string((int)ln.box.x) + "," + std::to_string((int)ln.box.y) + "," +
                   std::to_string((int)ln.box.w) + "," + std::to_string((int)ln.box.h);
        }
        out += "] seams=[";
        bool firstS = true;
        for (int8_t ni = 0; ni < (int8_t)g.n.size(); ++ni) {
            if (!g.n[ni].used || isLeaf(g.n[ni]) || g.n[ni].a < 0 || g.n[ni].b < 0)
                continue;
            const CBox s = seamBoxOf(g, ni, gGap);
            if (!firstS)
                out += ";";
            firstS = false;
            out += (g.n[ni].vert ? "V:" : "H:") + std::to_string((int)s.x) + "," + std::to_string((int)s.y) + "," +
                   std::to_string((int)s.w) + "," + std::to_string((int)s.h) +
                   ":r=" + std::to_string(g.n[ni].ratio);
        }
        out += "]";
    }
    fprintf(stderr, "%s\n", out.c_str());
}
