#!/usr/bin/env bash
set -euo pipefail
js_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
cd -- "$js_dir/../../../.."
repo_dir=$PWD

lake build Bereston.Demo.Line_Prefix.JS
lake env lean Bereston/Demo/Line_Prefix/JS/Generate.lean

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

# Regenerate the program with a supported change to the prefix.
{
  printf 'import Bereston.Demo.Line_Prefix.JS.Emitter\n\n'
  sed 's/"> "/"» "/' "$js_dir/derived/Program.lean"
  printf '\n#emitJS "variant.mjs" Bereston.Demo.Line_Prefix.JS.main\n'
} > "$scratch/Variant.lean"
lake env bash -c 'cd -- "$1" && lean Variant.lean && lean --root="$2" "$3"' \
  bash "$scratch" "$repo_dir" "$js_dir/Checks.lean"
test ! -e "$scratch/unsupported.mjs"

PREFIX_VARIANT_MODULE="$scratch/variant.mjs" node --test "$js_dir/check.mjs"
