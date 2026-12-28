"""Reproduce the sharp 2k construction with an independent finite solver.

The uniform proof, including blank-tape feasibility, is in formal/Sharp.lean.
"""

from dataclasses import asdict

from fixed import Trace, decide

from verify import check, require


def word(k):
    if type(k) is not int or k < 2:
        raise ValueError("k must be at least two")
    return Trace("1R" * (k - 1) + "1L" * (k - 1) + "1R0R")


def run(maximum=20):
    count = 0
    for k in range(2, maximum + 1):
        whole = word(k)
        require(whole.reads == "0" * k + "1" * k, "wrong physical trace")
        for moves, states, mode, status in (
            (2 * k - 1, k, "reserve", "SAT"),
            (2 * k, k - 1, "total", "UNSAT"),
            (2 * k, k, "total", "SAT"),
            (2 * k, k, "reserve", "UNSAT"),
            (2 * k, k + 1, "reserve", "SAT"),
        ):
            t = whole.prefix(moves)
            result = decide(t, states, mode, max_nodes=5000)
            require(result["status"] == status, f"unexpected {k} / {states} / {mode}")
            check(asdict(t), states, mode, result)
            count += 1
    return count


if __name__ == "__main__":
    print(f"Checked {run()} sharp-bound decisions for k = 2 .. 20")
