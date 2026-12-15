#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean_bin=${LEAN:-lean}
version=$("$lean_bin" --version)
case "$version" in
  *"version 4.24.0,"*) ;;
  *) echo "Lean 4.24.0 is required. Found $version" >&2; exit 1 ;;
esac
build=$(mktemp -d "$PWD/.lean-build.XXXXXXXX")
trap 'rm -f "$build"/*.olean; rmdir "$build"' EXIT
export LEAN_PATH="$build"
for module in PublicClaim Winding Walk Cover Count Target Solution Audit Decision Raw Complete AuditFull ApiCheck Match
do
  "$lean_bin" -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
