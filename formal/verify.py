"""Rebuild the local Lean modules using pre-built, offline dependencies."""

import argparse
import concurrent.futures
import graphlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUILD = HERE / ".build"


def dependencies(packages):
    """Check Git revisions when available. Never fetch or update a checkout."""
    lock = json.loads((HERE / "lake-manifest.json").read_text(encoding="utf-8"))
    paths = []
    for spec in lock["packages"]:
        package = packages / spec["name"]
        if not package.is_dir():
            raise SystemExit(f"Missing package: {package}")
        if (package / ".git").exists():
            rev = subprocess.check_output(
                ["git", "--no-optional-locks", "rev-parse", "HEAD"],
                cwd=package,
                text=True,
            ).strip()
            if rev != spec["rev"]:
                raise SystemExit(f"{package.name}: expected {spec['rev']}, got {rev}")
        else:
            print(f"{package.name}: no Git metadata, revision unverified", flush=True)
        path = package / ".lake/build/lib/lean"
        if path.is_dir():
            paths.append(path)
    return paths


def plan(target):
    """Follow the explicit single-module imports used by these sources."""
    graph = graphlib.TopologicalSorter()
    todo = [target]
    seen = set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        source = (HERE / f"{name}.lean").read_text(encoding="utf-8-sig")
        # Require the source for every local dependency even if an old .olean
        # is lying around. Mathlib and Lean modules come from the pinned cache.
        local = [
            dep
            for dep in re.findall(r"^import ([\w.]+)\s*$", source, re.MULTILINE)
            if dep != "Std" and not dep.startswith(("Mathlib.", "Lean."))
        ]
        graph.add(name, *local)
        todo.extend(local)
    graph.prepare()
    return graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--packages",
        type=Path,
        default=HERE / ".lake/packages",
        help="existing Lake packages directory with built Mathlib",
    )
    parser.add_argument(
        "--lean", default="lean", help="path to the pinned Lean executable"
    )
    parser.add_argument(
        "--jobs", "-j", type=int, default=1, help="parallel Lean processes"
    )
    parser.add_argument(
        "--target",
        choices=["Audit", "Sharp", "Orbit", "Goldbach19", "LC18PivotSeal"],
        default="Audit",
        help="Audit builds all branches and audits axioms",
    )
    parser.add_argument(
        "--replay",
        action="store_true",
        help="also replay local proof objects with Lean's leanchecker",
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    version = subprocess.check_output([lean, "--version"], cwd=HERE, text=True).strip()
    pin = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    if f"version {pin}," not in version:
        raise SystemExit(f"Expected Lean {pin}, got {version}")
    print(version, flush=True)
    paths = dependencies(args.packages.resolve())
    graph = plan(args.target)
    BUILD.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [BUILD, *paths])))

    def compile_module(name):
        start = time.monotonic()
        subprocess.run(
            [lean, "-j1", "-o", BUILD / f"{name}.olean", f"{name}.lean"],
            cwd=HERE,
            env=env,
            check=True,
        )
        print(f"Built {name} in {time.monotonic() - start:.1f}s", flush=True)
        return name

    start = time.monotonic()
    built = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = set()
        while graph.is_active():
            pending.update(
                pool.submit(compile_module, name) for name in graph.get_ready()
            )
            done, pending = concurrent.futures.wait(
                pending, return_when=concurrent.futures.FIRST_COMPLETED
            )
            for future in done:
                name = future.result()
                graph.done(name)
                built.append(name)
    if args.replay:
        prefix = subprocess.check_output(
            [lean, "--print-prefix"], cwd=HERE, encoding="utf-8"
        ).strip()
        checker = (
            Path(prefix)
            / "bin"
            / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
        )
        for name in built:
            subprocess.run([checker, "-v", name], cwd=HERE, env=env, check=True)
    print(f"OK: {len(built)} modules, {time.monotonic() - start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
