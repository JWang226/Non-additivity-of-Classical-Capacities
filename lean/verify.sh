#!/usr/bin/env bash
# Verify the manuscript from this checkout using the selected checker.
set -euo pipefail
cd "$(dirname "$0")"

usage() {
  echo "Usage: $0 [--comparator | --nanoda]"
}

if (( $# > 1 )); then usage >&2; exit 2; fi
case "${1-}" in
  '') ;;
  --comparator|--nanoda) ;;
  -h|--help) usage; exit 0 ;;
  *) usage >&2; exit 2 ;;
esac

if ! command -v lake >/dev/null; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
lake build +CapacityGap
case "${1-}" in
  '')
    lake env lean FinalCheck.lean
    echo 'Lean build and manuscript axiom checks passed.'
    ;;
  --comparator)
    exec python3 verification/check.py manuscript --compiled
    ;;
  --nanoda)
    export PATH="$PWD/.lake/verification/tools/nanoda/target/release:$PATH"
    exec python3 verification/check.py manuscript --compiled --nanoda
    ;;
esac
