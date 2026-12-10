#!/usr/bin/env bash
set -euo pipefail

if (( $# > 0 )) && [[ $# != 1 || $1 != --paranoid ]]; then
  echo "usage: $0 [--paranoid]" >&2
  exit 2
fi
if [[ $(id -u) == 0 ]]; then
  echo "Run this checker as a non-root user: comparator's sandbox must not run privileged." >&2
  exit 2
fi
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

# Make the spec sources available inside comparator's project sandbox.
mkdir -p -- ./spec
command cp -- ../lean/spec/UTF8_Spec.lean ../lean/spec/at_most_one.lean \
  ../lean/spec/derived/UTF8_Solution.lean ./spec/
export COMPARATOR_BWRAP="${COMPARATOR_BWRAP:-$PWD/../comparator-bwrap}"
exec elan run "$(cat lean-toolchain)" lake comparator "$@"
