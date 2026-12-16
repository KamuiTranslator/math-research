#!/usr/bin/env python3
"""Check the file digests and compile the Lean proof from scratch.

    python3 verify.py --files-only      compare the files with SHA256SUMS
    python3 verify.py --jobs 8          also compile all 934 Lean files

`lean` must be Lean 4.35.0. Only its standard library is needed. A single
file can use more than 5 GiB of memory, so choose --jobs accordingly.
Object files are written to ./build and reused by a later run when the
source and every imported object file are unchanged.
"""
import argparse, hashlib, os, pathlib, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait

HERE = pathlib.Path(__file__).resolve().parent
COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

ap = argparse.ArgumentParser()
ap.add_argument("--jobs", type=int, default=1)
ap.add_argument("--files-only", action="store_true")
a = ap.parse_args()

for line in (HERE / "SHA256SUMS").read_text().splitlines():
    want, name = line.split("  ", 1)
    if sha(HERE / name) != want:
        sys.exit("digest mismatch: " + name)
print("All files match SHA256SUMS.")
if a.files_only:
    sys.exit()

version = subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout
if COMMIT not in version:
    sys.exit("Lean 4.35.0 is required, found: " + version)

order = (HERE / "order.txt").read_text().split()
names = set(order)
deps = {}
for m in order:
    text = (HERE / "lean" / (m + ".lean")).read_text()
    deps[m] = [i for i in re.findall(r"^import\s+(\S+)", text, re.M) if i in names]
out = HERE / "build"
out.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1")

def compile_(m):
    src, obj, log, key = HERE / "lean" / (m + ".lean"), out / (m + ".olean"), out / (m + ".log"), out / (m + ".key")
    want = hashlib.sha256(" ".join([sha(src)] + [sha(out / (d + ".olean")) for d in deps[m]]).encode()).hexdigest()
    if obj.exists() and key.exists() and key.read_text() == want:
        return
    with log.open("w") as f:
        r = subprocess.run(["lean", "-j1", "-o", str(obj), str(src)], cwd=HERE / "lean", env=env, stdout=f, stderr=subprocess.STDOUT)
    text = log.read_text()
    if r.returncode or "error:" in text or "sorry" in text:
        raise RuntimeError(m + "\n" + text[-3000:])
    for found in re.findall(r"depends on axioms: \[(.*?)\]", text, re.S):
        extra = {x.strip() for x in found.split(",")} - AXIOMS
        if extra:
            raise RuntimeError(f"{m} uses {extra}")
    key.write_text(want)

done, started, running = set(), set(), {}
with ThreadPoolExecutor(a.jobs) as pool:
    while len(done) < len(order):
        for m in order:
            if len(running) >= a.jobs:
                break
            if m not in started and all(d in done for d in deps[m]):
                started.add(m)
                running[pool.submit(compile_, m)] = m
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for f in finished:
            m = running.pop(f)
            f.result()
            done.add(m)
            print(f"{len(done)}/{len(order)} {m}", flush=True)
print((out / "Full84.log").read_text())
