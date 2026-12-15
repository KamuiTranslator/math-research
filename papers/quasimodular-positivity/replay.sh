#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 1 || $# -gt 2 ]]; then
  printf '%s\n' 'Usage: ./replay.sh POSQMF_CHECKOUT [NEW_OUTPUT_DIRECTORY]' >&2
  exit 2
fi
bundle=$(cd "$(dirname "$0")" && pwd -P)
source_root=$(cd "$1" && pwd -P)
if [[ -f "$source_root/posqmf/lean/lean-toolchain" ]]; then
  project="$source_root/posqmf/lean"
elif [[ -f "$source_root/lean/lean-toolchain" ]]; then
  project="$source_root/lean"
elif [[ -f "$source_root/lean-toolchain" ]]; then
  project="$source_root"
else
  printf '%s\n' 'The pinned posqmf Lean project was not found.' >&2
  exit 1
fi
official=4431f9facdfabcf0d390c3cc23ffe3c5d85ffcf7
candidate=$(cd "$project/../.." && pwd -P)
if [[ -e "$candidate/.git" ]]; then
  test "$(git -C "$candidate" rev-parse HEAD)" = "$official" || { echo 'Unexpected posqmf commit.' >&2; exit 1; }
fi
python3 -B "$bundle/verify.py" hash "$bundle/upstream.sha256" "$project"
python3 -B "$bundle/verify.py" hash "$bundle/SHA256SUMS" "$bundle"
mathlib=${MATHLIB_DIR:-"$project/.lake/packages/mathlib"}
mathlib=$(cd "$mathlib" && pwd -P)
if [[ -e "$mathlib/.git" ]]; then
  test "$(git -C "$mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679 || { echo 'Unexpected mathlib commit.' >&2; exit 1; }
fi
[[ -d "$mathlib/.lake/build/lib/lean/Mathlib" ]] || { echo 'Supply a prebuilt mathlib cache.' >&2; exit 1; }
if [[ -n "${LEAN_BIN:-}" ]]; then
  compiler="${LEAN_BIN:-}"
elif command -v elan >/dev/null 2>&1 && command -v lean >/dev/null 2>&1 && [[ "$(dirname "$(command -v lean)")" = "$(dirname "$(command -v elan)")" ]]; then
  toolchain=leanprover/lean4:v4.35.0
  elan toolchain list | awk '{print $1}' | grep -Fxq "$toolchain" || { echo 'Use an installed Lean 4.35.0 compiler via LEAN_BIN.' >&2; exit 1; }
  compiler=$(ELAN_TOOLCHAIN="$toolchain" elan which lean)
else
  compiler=$(command -v lean) || { echo 'Set LEAN_BIN to the installed Lean 4.35.0 compiler.' >&2; exit 1; }
fi
if [[ "$compiler" != */* ]]; then compiler=$(command -v "$compiler"); fi
compiler=$(cd "$(dirname "$compiler")" && pwd -P)/$(basename "$compiler")
version=$("$compiler" --version)
[[ "$version" == "Lean (version 4.35.0,"* ]] || { echo "$version" >&2; exit 1; }
[[ "$("$compiler" --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]] || { echo 'Unexpected Lean compiler commit.' >&2; exit 1; }
if [[ $# -eq 2 ]]; then
  mkdir "$2"
  run=$(cd "$2" && pwd -P)
else
  run=$(mktemp -d "$PWD/lean-replay.XXXXXXXX")
fi
printf 'Output: %s\n' "$run"
mkdir -p "$run/build/QuasiModularForms" "$run/logs" "$run/tmp"
export TMPDIR="$run/tmp" PYTHONDONTWRITEBYTECODE=1
export LEAN_PATH="$run/build:$mathlib/.lake/build/lib/lean"
for pkg in "$project"/.lake/packages/* "$mathlib"/.lake/packages/*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"; fi
done
cd "$run"
cp "$bundle/src/StrictG.lean" .
printf '%s\n' "$version" > logs/version.log
"$compiler" --githash >> logs/version.log
opts=(-j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3)
compile() {
  local mod=$1 root=$2 src=$3 artifact=$4
  echo "Checking $mod"
  if ! "$compiler" "${opts[@]}" --root="$root" -o "$artifact" "$src" >"logs/$mod.log" 2>&1; then
    cat "logs/$mod.log" >&2
    exit 1
  fi
}
for name in QuasiModularForms/Basic QuasiModularForms/Eisenstein SigmaBounds; do
  compile "${name##*/}" "$project" "$project/$name.lean" "$run/build/$name.olean"
done
compile Three "$bundle/src" "$bundle/src/Three.lean" "$run/build/Three.olean"
python3 -B "$bundle/assemble.py" "$project" > logs/inputs.txt
compile Integrated "$run/build" "$run/build/Integrated.lean" "$run/build/Integrated.olean"
compile DepthTwoExact "$bundle/src" "$bundle/src/DepthTwoExact.lean" "$run/build/DepthTwoExact.olean"
python3 -B "$bundle/verify.py" audit "$run/logs" "$bundle/src" | tee "$run/logs/audit.log"
