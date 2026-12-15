#!/usr/bin/env bash
# Run inside the Lake environment of the pinned, built Mathlib checkout.
set -euo pipefail
test "$(git rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679 || { echo "Run from the pinned Mathlib checkout"; exit 1; }
cd "$(dirname "$0")"
lean --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
python3 - <<'PY'
from pathlib import Path
import hashlib
for l in Path('SHA256SUMS').read_text().splitlines():
 h,p=l.split('  ',1)
 if h!=hashlib.sha256(Path(p).read_bytes()).hexdigest(): raise ValueError(p)
print('Archive content matches SHA256SUMS.')
PY
out=$(mktemp -d "$PWD/build.XXXXXXXX")
echo "New build in $out"
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS=1
while read -r m
do
  lean -j1 -o "$out/$m.olean" "$m.lean" > "$out/$m.log" 2>&1 || { cat "$out/$m.log"; exit 1; }
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$out/$m.log"; then cat "$out/$m.log"; exit 1; fi
  echo "$m"
done <order.txt
cat "$out/Paper94.log" "$out/Witness94.log"
modules=()
while read -r m; do modules+=("$m"); done <order.txt
leanchecker -v "${modules[@]}"
leanchecker --fresh -v Paper94
