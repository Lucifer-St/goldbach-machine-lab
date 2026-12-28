"""Rerun each bounded experiment. Default mode leaves the repository unchanged."""

import argparse
import json
from dataclasses import asdict
from pathlib import Path

from fixed import Trace, decide, sample
from verify import check, require

HERE = Path(__file__).resolve().parent


def run():
    ref = json.loads((HERE / "reference.json").read_text(encoding="utf-8"))
    source = Trace(ref["moves"], ref["ones"])
    require(len(source.moves) == 2 * 1541, "expected the complete source prefix")
    cases = []

    def record(name, trace, k, mode, expected, reference=False):
        result = decide(trace, k, mode, max_nodes=5000)
        require(result["status"] == expected, f"unexpected verdict for {name}")
        check(asdict(trace), k, mode, result)
        info = {"name": name, "k": k, "mode": mode, "result": result}
        if reference:
            info["reference_prefix"] = len(trace.moves) // 2
        else:
            info["trace"] = asdict(trace)
        cases.append(info)

    for n, k, mode, verdict in (
        (1025, 16, "total", "UNSAT"),
        (1025, 17, "reserve", "SAT"),
        (1026, 17, "reserve", "UNSAT"),
        (1541, 17, "total", "SAT"),
        (1541, 18, "reserve", "SAT"),
    ):
        record(f"reference-{n}", source.prefix(n), k, mode, verdict, True)

    # Independently specified machines. Undefined cells halt before writing.
    zigzag = [["1R1", "1L1"], ["1L0", "0R0"]]
    stop = [["1R1", "1L1"], ["1L0", None]]
    erase = [["0L1", "1R0"], [None, "0L1"]]
    alternate = [["0L2", "0R1"], ["1L2", "1R0"], ["0L2", None]]
    hidden = [["0L1", "1L0"], ["1R0", "1L1"]]
    experiments = (
        ("zigzag-5", sample(zigzag, 5), "reserve", 2),
        ("zigzag-6", sample(zigzag, 6), "reserve", 3),
        ("zigzag-6", sample(zigzag, 6), "total", 2),
        ("zigzag-stop", sample(stop, 5, halt=True), "halt", 2),
        ("erase-four", sample(erase, 9, [0, 1, 2, 3], True), "halt", 2),
        ("alternate-seven", sample(alternate, 9, list(range(7)), True), "halt", 3),
        ("successor-conflict", sample(hidden, 6), "reserve", 3),
        ("successor-conflict", sample(hidden, 6), "total", 2),
        ("blank-turn", Trace("1R0L"), "total", 2),
        ("marked-turn", Trace("1R0L", (0,)), "total", 1),
        ("marked-turn", Trace("1R0L", (0,)), "reserve", 2),
        ("one-move", Trace("0R"), "reserve", 1),
        ("one-move-stop", Trace("0R", halt=True), "halt", 2),
    )
    for name, trace, mode, minimum in experiments:
        if minimum > 1:
            record(name, trace, minimum - 1, mode, "UNSAT")
        record(name, trace, minimum, mode, "SAT")
    # Round-trip tuples as lists, just as an external JSON reader will.
    return json.loads(json.dumps({"cases": cases}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="replace the results fixture"
    )
    args = parser.parse_args()
    bundle = run()
    output = HERE / "results.json"
    if args.write:
        output.write_text(
            json.dumps(bundle, separators=(",", ":")) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    require(
        json.loads(output.read_text(encoding="utf-8")) == bundle, "fixture mismatch"
    )
    print(f"Reproduced and independently checked {len(bundle['cases'])} cases")
