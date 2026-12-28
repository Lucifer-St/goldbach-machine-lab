"""Small public command-line interface, with bounded executions labelled as such."""

import argparse
import json

from .audit import audit
from .machine import RAW, Tape, edit, parse
from .replay import positive, warm
from .transfer import experiment


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(required=True, dest="task")
    for name in ["audit", "positive", "warm", "ablation"]:
        sub.add_parser(name)
    sim = sub.add_parser("run", help="Run a table for a bounded number of moves")
    sim.add_argument("name", choices=RAW)
    sim.add_argument("--pair", type=int, nargs=2, metavar=("P", "Q"))
    sim.add_argument("--state", help="blank start state A..Z, defaults to A")
    sim.add_argument("--steps", type=int, default=43)
    sim.add_argument("--edit", action="append", default=[], help="e.g. L1=---")
    args = parser.parse_args()
    if args.task == "run":
        m = parse(RAW[args.name])
        if args.steps < 0:
            parser.error("steps must be nonnegative")
        try:
            for change in args.edit:
                m = edit(m, change)
            if args.pair:
                if args.state is not None:
                    parser.error("--pair requires L and excludes --state")
                a = Tape.pair(*args.pair, warm=args.name == "warm17")
            else:
                state = args.state or "A"
                if len(state) != 1 or not 0 <= ord(state) - 65 < len(m) // 2:
                    parser.error("state outside the machine")
                a = Tape(ord(state) - 65, 0, set())
        except ValueError as exc:
            parser.error(str(exc))
        for _ in range(args.steps):
            if not a.step(m):
                break
        result = a.status(m)
        result["observation"] = "halt" if result["halted"] else "prefix only"
    else:
        result = {
            "audit": audit,
            "positive": positive,
            "warm": warm,
            "ablation": experiment,
        }[args.task]()
        if args.task == "warm":
            result.pop("spans")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
