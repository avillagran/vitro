#!/bin/bash
# Download and verify the immutable source bundle before requesting sudo.
set -euo pipefail
revision=debf8dff774e226162530bf9d911f1ba71bb5d04
checksum=e4fa54bcd1d48d7b8773200baadc325d702b72a08b62f0c099513e3e7e6f86dc
action=""
for arg in "$@"; do
  case "$arg" in
    --check | --uninstall)
      [[ -z "$action" || "$action" == "$arg" ]] || { echo 'Cannot combine --check and --uninstall.' >&2; exit 1; }
      action="$arg"
      ;;
    *) echo 'Usage: install.sh [--check|--uninstall]' >&2; exit 1 ;;
  esac
done
for dependency in curl tar sha256sum python3 sudo; do
  command -v "$dependency" >/dev/null || { echo "Missing dependency: $dependency" >&2; exit 1; }
done
command -v omarchy-restart-shell >/dev/null || { echo 'Run inside an Omarchy desktop session.' >&2; exit 1; }
cache=${XDG_CACHE_HOME:-$HOME/.cache}/vitro
mkdir -p "$cache"
work=$(mktemp -d "$cache/install.XXXXXXXX")
curl -fLsS --retry 2 "https://codeload.github.com/avillagran/vitro/tar.gz/$revision" -o "$work/source.tar.gz"
if ! printf '%s  %s\n' "$checksum" "$work/source.tar.gz" | sha256sum --check --status; then
  echo 'Archive checksum mismatch; nothing was installed.' >&2
  exit 1
fi
# GitHub's immutable archive has one top-level directory. Keep the verified
# cache for inspection rather than recursively deleting a downloaded tree.
tar -xzf "$work/source.tar.gz" -C "$work" --strip-components=1 --no-same-owner --no-same-permissions
exec bash "$work/scripts/install-local.sh" "$@"
