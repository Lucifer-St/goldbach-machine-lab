"""Reproducible checks for the portable package. Never fetches or writes results."""

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

from exhibit.build import build
from gml.audit import audit
from gml.machine import RAW, ROOT, parse, require
from gml.replay import positive, warm
from gml.transfer import experiment


def linked_table(name, declaration, raw, holes=()):
    """Cross-check the JS/Python table against the literal rows in the proof."""
    text = (ROOT / "formal" / name).read_text(encoding="utf8")
    data = (
        text.split("def " + declaration + " :", 1)[1].split("![", 1)[1].split("]", 1)[0]
    )
    cells = re.findall(
        r"none|some \((?:true|false),(?:true|false),[0-9]+\)", data.replace(", ", ",")
    )
    code = []
    for word in cells:
        if word == "none":
            code.append(-1)
        else:
            w, d, s = word[6:-1].split(",")
            code.append(int(s) * 4 + (d == "true") * 2 + (w == "true"))
    actual = list(parse(RAW[raw]))
    for i in holes:
        actual[i] = -1
    require(code == actual, "Lean and portable table differ for " + raw)


def sha256_manifest():
    manifest = ROOT / "SHA256SUMS"
    if not manifest.exists():
        return
    for line in manifest.read_text(encoding="utf8").splitlines():
        want, name = line.split("  ", 1)
        p = Path(name)
        require(
            not p.is_absolute() and ".." not in p.parts and not p.drive, "manifest path"
        )
        require(
            hashlib.sha256((ROOT / p).read_bytes()).hexdigest() == want,
            "changed: " + name,
        )
    print("SHA256SUMS OK")


def run(*args, cwd=ROOT):
    subprocess.run([sys.executable, "-B", *args], cwd=cwd, check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--full", action="store_true", help="also recompute all finite benchmarks"
    )
    args = p.parse_args()
    if not __debug__:
        p.error("do not disable assertions")
    sha256_manifest()
    linked_table("LC18TriProof.lean", "table", "asc19")
    linked_table("LC18PivotSealBase.lean", "fixedRows", "pivot18", (32, 4, 22))
    require(
        (ROOT / "index.html").read_text(encoding="utf8") == build(), "stale exhibit"
    )
    cuts = audit()
    require(
        cuts["total"] == 389017 and sum(cuts["witnesses"].values()) == 742, "bad union"
    )
    print("Both tables, exhibit sources and 742 certificates OK", flush=True)
    run("transfer/verify.py")
    run("transfer/sharp.py")
    run("transfer/external.py")
    run("-m", "unittest", "discover", "-s", "tests")
    if args.full:
        run("transfer/reproduce.py")
        run("-m", "unittest", "-v", cwd=ROOT / "transfer")
        print(positive(), flush=True)
        require(
            warm() == json.loads((ROOT / "data/warm.json").read_bytes()),
            "warm replay failed",
        )
        matrix = json.loads(json.dumps(experiment()))
        require(
            matrix == json.loads((ROOT / "data/ablation.json").read_bytes()),
            "ablation mismatch",
        )
        print("11,508,491 steps and all nine ablations reproduced.")
    print("Portable checks passed. Lean, Node and CUDA have separate commands.")


if __name__ == "__main__":
    main()
