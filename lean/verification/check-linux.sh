#!/usr/bin/env bash
# Run the pinned Comparator using upstream Linux isolation for untrusted submissions.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
[[ $(uname -s) == Linux ]] || { echo 'This entry point requires Linux.' >&2; exit 2; }
[[ $(id -u) != 0 ]] || { echo 'Run under an unprivileged user account.' >&2; exit 2; }
command -v systemd-run >/dev/null
landrun=${COMPARATOR_LANDRUN:-$(command -v landrun)}
[[ -x $landrun ]] || { echo 'Install upstream landrun for Linux.' >&2; exit 2; }
# Comparator uses Landrun's best-effort mode. Confirm that this host
# actually denies writes outside the build directory before accepting inputs.
probe=$(mktemp -d)
trap 'rm -rf -- "$probe"' EXIT
mkdir "$probe/build"
"$landrun" --best-effort --ro / --rw /dev -ldd -add-exec --rwx "$probe/build" /bin/sh -c '
  echo probe > "$1/build/allowed" || exit 1
  if (echo probe > "$1/outside") 2>/dev/null; then exit 1; fi
' sh "$probe" || { echo 'Landrun filesystem isolation preflight failed.' >&2; exit 2; }
[[ -s $probe/build/allowed && ! -e $probe/outside ]] || exit 2
rm -rf -- "$probe"
trap - EXIT
exec systemd-run --user --pty --wait --collect --property=RestrictAddressFamilies=~AF_UNIX \
  -E PATH="$PATH" -E COMPARATOR_LANDRUN="$landrun" \
  --working-directory "$root" -- python3 verification/check.py "$@" \
  --tools "${COMPARATOR_DIR:-$root/.lake/verification/tools/comparator}"
