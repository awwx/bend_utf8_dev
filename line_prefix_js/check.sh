#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

./build
lake env lean Generate.lean

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

# Regenerate the program with a supported change to the prefix.
{
  printf 'import Emitter\n\n'
  sed 's/"> "/"» "/' derived/Program.lean
  printf '\n#emitJS "variant.mjs" LinePrefixJS.main\n'
} > "$scratch/Variant.lean"
lake env bash -c 'cd -- "$1" && lean Variant.lean && lean "$2"' bash "$scratch" "$PWD/Checks.lean"
test ! -e "$scratch/unsupported.mjs"

PREFIX_VARIANT_MODULE="$scratch/variant.mjs" node --test check.mjs
