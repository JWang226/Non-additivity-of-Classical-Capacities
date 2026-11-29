#!/usr/bin/env bash
# Retrieve the upstream Comparator release compatible with this Lean toolchain.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
dir=${COMPARATOR_DIR:-$root/.lake/verification/tools/comparator}
revision=1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6
if ! command -v lake >/dev/null; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
if [[ ! -e $dir ]]; then
  mkdir -p "$(dirname "$dir")"
  git init -q "$dir"
  git -C "$dir" remote add origin https://github.com/leanprover/comparator.git
  git -C "$dir" fetch --depth=1 origin "$revision"
  git -C "$dir" checkout -q --detach FETCH_HEAD
fi
if [[ $(git -C "$dir" rev-parse HEAD) != "$revision" || -n $(git -C "$dir" status --porcelain) ]]; then
  echo 'The Comparator checkout differs from the pinned upstream revision.' >&2
  exit 1
fi
if [[ -x "$dir/.lake/build/bin/comparator" && -x "$dir/.lake/packages/lean4export/.lake/build/bin/lean4export" ]]; then
  echo "Using the built pinned Comparator in $dir"
  exit 0
fi
cd "$dir"
lake build comparator lean4export
