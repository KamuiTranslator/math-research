"""Verify file hashes and the exact output of each axiom audit."""
import hashlib
from pathlib import Path
import re
import sys

def check_hashes(manifest, root):
    for line in Path(manifest).read_text().splitlines():
        digest, rel = line.split("  ", 1)
        path = Path(root) / rel
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch: {rel}")

def audit(root, src):
    standard = {"propext", "Classical.choice", "Quot.sound"}
    root, src = Path(root), Path(src)
    jobs = [
        ("Three", src / "Three.lean", 3, "VerifiedRamanujan.E2"),
        ("Integrated", src / "StrictG.lean", 3, "UncertaintyPrinciple.coeff_gtildeSeries_strict"),
        ("DepthTwoExact", src / "DepthTwoExact.lean", 27, "KK.depth_two_complete"),
    ]
    for job,source,count,key in jobs:
        expected=set(re.findall(r"^#print axioms (\S+)", source.read_text(), re.M))
        log=(root / (job+".log")).read_text()
        records=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",log,re.M)
        if len(records)!=count or {k for k,_ in records}!=expected or key not in expected:
            raise SystemExit(f"Unexpected declaration set: {job}")
        for name,axes in records:
            if not set(axes.split(", "))<=standard:
                raise SystemExit(f"Additional axiom in {name}: {axes}")
        if re.search(r"sorryAx|error:|failed",log):
            raise SystemExit(f"Unexpected diagnostic: {job}")
        print(f"{job}: {count} named declarations, standard axiom allowlist passed")

if __name__=="__main__":
    action,*args=sys.argv[1:]
    if action=="hash":
        check_hashes(*args)
    elif action=="audit":
        audit(*args)
    else:
        raise SystemExit("Expected hash or audit")
