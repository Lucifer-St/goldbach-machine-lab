"""First excluded moving prefixes on independent BB(5) examples, checked through 4,096.

The machine identifiers are numerical data from the bbchallenge Collaboration,
Determination of the fifth Busy Beaver value, arXiv:2509.12337v2, pp. 9 and 15.
The first example is the Marxen-Buntrock machine. The others are from Fig. 4.
This experiment does not use their program, classify halting, or run to BB(5).
"""

import json
from dataclasses import asdict
from pathlib import Path

from fixed import decide, sample

from verify import check, require

EXAMPLES = {
    "champion": "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA",
    "cycler": "1RB---_0RC0LE_1LD0LA_1LB1RB_1LC1RC",
    "translated": "1RB---_1LB1LC_0RD0RC_1LE1RE_1LA0LE",
}
LIMIT = 4096


def table(code):
    def cell(z):
        return None if z == "---" else z[:2] + str(ord(z[2]) - 65)

    return [[cell(r[:3]), cell(r[3:])] for r in code.split("_")]


def boundary(t, k, mode):
    def feasible(n):
        part = t.prefix(n)
        answer = decide(part, k, mode, max_nodes=10000)
        check(asdict(part), k, mode, answer)
        return answer["status"] == "SAT"

    a, b = 0, 1
    while b <= LIMIT and feasible(b):
        a, b = b, 2 * b
    if a == LIMIT:
        return None
    while b > a + 1:
        mid = (a + b) // 2
        if feasible(mid):
            a = mid
        else:
            b = mid
    require(feasible(a) and not feasible(b), "invalid boundary")
    return b


def run():
    results = {}
    for name, raw in EXAMPLES.items():
        m = table(raw)
        t = sample(m, LIMIT)
        # Five rows already give explicit upper bounds. Fill unvisited holes
        # for total mode. Searching for the input table again is unnecessary.
        full = [[a or "0L0" for a in r] for r in m]
        results[name] = {}
        for mode, known in [("total", full), ("reserve", m)]:
            check(asdict(t), 5, mode, {"status": "SAT", "table": known})
            results[name][mode] = [boundary(t, k, mode) for k in range(1, 5)] + [None]
    return results


if __name__ == "__main__":
    data = run()
    print(json.dumps(data, indent=2))
    expected = Path(__file__).with_name("external.json")
    require(json.loads(expected.read_bytes()) == data, "unexpected external result")
