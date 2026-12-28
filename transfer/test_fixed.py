"""Cross-check the solver and certificate checker against complete small tables."""

import copy
import json
import unittest
from dataclasses import asdict
from itertools import product
from pathlib import Path

from fixed import Trace, decide, sample
from verify import check, verify_bundle


def enumerate_tables(k, initial, limit):
    """Independent oracle. -1 means halt. The rest code target, write and direction."""
    prefixes = {"reserve": set(), "total": set(), "halt": set()}
    for cells in product(range(-1, 4 * k), repeat=2 * k):
        kind = "reserve" if -1 in cells else "total"
        tape = set(initial)
        word = ""
        q = head = 0
        for t in range(limit + 1):
            prefixes[kind].add(word)
            value = cells[2 * q + (head in tape)]
            if value == -1:
                prefixes["halt"].add(word)
                break
            if t == limit:
                break
            q, action = divmod(value, 4)
            bit, right = divmod(action, 2)
            word += str(bit) + "LR"[right]
            if bit:
                tape.add(head)
            else:
                tape.discard(head)
            head += 2 * right - 1
    return prefixes


class TestExact(unittest.TestCase):
    def test_complete_table_oracle(self):
        tested = 0
        for k, ones in product((1, 2), ((), (-1, 0))):
            oracle = enumerate_tables(k, ones, 5)
            for n in range(6):
                for moves in product(("0L", "0R", "1L", "1R"), repeat=n):
                    word = "".join(moves)
                    for mode, feasible in oracle.items():
                        trace = Trace(word, ones, mode == "halt")
                        result = decide(trace, k, mode)
                        expected = "SAT" if word in feasible else "UNSAT"
                        self.assertEqual(result["status"], expected, (k, trace, mode))
                        check(asdict(trace), k, mode, result)
                        tested += 1
        self.assertEqual(tested, 16380)

    def test_input_and_stop(self):
        self.assertEqual(Trace("1R0L", reads="00").reads, "00")
        self.assertEqual(Trace("1R0L", (0,), reads="10").reads, "10")
        self.assertEqual(sample([[None, None]], 0, halt=True).reads, "0")
        for bad in (
            lambda: Trace("1R0L", reads="0"),
            lambda: Trace("1R0L", (0,), reads="00"),
            lambda: Trace("1R0L", halt=True, reads="00"),
            lambda: Trace("0R1"),
            lambda: Trace("1S"),
            lambda: Trace("1L", (True,)),
            lambda: Trace("0R", (1, 1)),
            lambda: Trace("0R").prefix(2),
            lambda: sample([[None, "1L0"]], 1),
            lambda: sample([["0R0", None]], 1, halt=True),
            lambda: sample([["1L1", None]], 0),
            lambda: sample([["0L0"]], 0),
            lambda: decide(Trace(""), 0),
            lambda: decide(Trace("0R", halt=True), 1, "total"),
            lambda: decide(Trace("0R"), 1, "halt"),
        ):
            with self.assertRaises(ValueError):
                bad()

    def test_budget_is_not_evidence(self):
        t = Trace("0R")
        unknown = decide(t, 1, max_nodes=0)
        self.assertEqual(unknown, {"status": "UNKNOWN", "nodes": 0})
        with self.assertRaises(ValueError):
            check(asdict(t), 1, "reserve", unknown)

    def test_mutated_evidence(self):
        here = Path(__file__).resolve().parent
        ref = json.loads((here / "reference.json").read_text(encoding="utf-8"))
        cases = json.loads((here / "results.json").read_text(encoding="utf-8"))["cases"]
        proof = next(c["result"] for c in cases if c.get("reference_prefix") == 1026)
        spec = {"moves": ref["moves"][:2052]}
        for action in ("branch", "clique", "leaf", "capacity"):
            fake = copy.deepcopy(proof)
            if action == "branch":
                fake["trees"][0]["cases"].popitem()
            elif action == "clique":
                fake["cliques"][0][0] = fake["cliques"][0][1]
            elif action == "leaf":
                fake["trees"][0] = {}
            else:
                fake["trees"].pop()
            with self.assertRaises(ValueError):
                check(spec, 17, "reserve", fake)
        witness = next(
            c["result"]
            for c in cases
            if c.get("reference_prefix") == 1025 and c["k"] == 17
        )
        with self.assertRaisesRegex(ValueError, "wrong action at 1025"):
            check(spec, 17, "reserve", witness)
        fake = copy.deepcopy(witness)
        fake["table"][0][0] = "0R0"
        with self.assertRaisesRegex(ValueError, "wrong action at 0"):
            check({"moves": ref["moves"][:2050]}, 17, "reserve", fake)

    def test_bundle(self):
        self.assertEqual(verify_bundle(), 29)


if __name__ == "__main__":
    unittest.main()
