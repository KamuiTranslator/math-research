#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean_bin=${LEAN:-lean}
version=$("$lean_bin" --version)
printf '%s\n' "$version"
case "$version" in
  *"version 4.24.0,"*"797c613eb9b6d4ec95db23e3e00af9ac6657f24b"*) ;;
  *) echo "Expected Lean 4.24.0 (797c613e), found $version" >&2; exit 1 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for module in FourSpec Chord Junctions CheckThree Audit Pinwheel FourCases Mirrors Geometry Combined
do
  printf 'Checking %s\n' "$module"
  "$lean_bin" -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
done
printf 'All ten modules checked.\n'
