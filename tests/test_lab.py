import json
import unittest
from itertools import product

from gml.machine import RAW, ROOT, Tape, edit, parse
from gml.transfer import (
    CASES,
    closed_out,
    forbidden_join,
    misses_by_drift,
    predecessors,
    prefix,
    reverse_index,
    step,
)


class Regression(unittest.TestCase):
    def test_controls(self):
        for raw, encode, _ in CASES.values():
            m = parse(raw)
            for n in range(1, 65):
                x, y = encode(n), encode(n + 1)
                h, reason = prefix(m, x, 6 * n + 18)
                self.assertIsNone(reason)
                self.assertIn(y, h)
                self.assertFalse(closed_out(reverse_index(m), x, y, 24))

    def test_inverse_tape(self):
        for raw in [*RAW.values(), *(z[0] for z in CASES.values())]:
            m = parse(raw)
            idx = reverse_index(m)
            for x in product(range(len(m) // 2), range(5), range(8)):
                y = step(m, x)
                if y is not None:
                    pred = list(predecessors(idx, y))
                    self.assertIn(x, pred)
                    self.assertTrue(all(step(m, p) == y for p in pred))
                s, left, r = x
                a = Tape(
                    s,
                    0,
                    {i for i in range(3) if (r >> i) & 1}
                    | {-1 - i for i in range(3) if (left >> i) & 1},
                )
                self.assertEqual(a.step(m), y is not None)
                if y is not None:
                    z, w = a.relative()
                    self.assertEqual(
                        (
                            z,
                            sum(1 << (-1 - i) for i in w if i < 0),
                            sum(1 << i for i in w if i >= 0),
                        ),
                        y,
                    )

    def test_delay_survivors(self):
        for rec in json.loads((ROOT / "data/ablation.json").read_bytes()):
            m = rec["delay_example"]
            if not m:
                self.assertEqual(rec["delay_extra"], 0)
                continue
            enc = CASES[rec["family"]][1]
            pts = [enc(i) for i in range(1, 8)]
            hist = [prefix(m, x, rec["prefix"])[0] for x in pts]
            self.assertTrue(
                any(forbidden_join(hist[j], hist[j + 1], pts[j + 1]) for j in range(6))
            )
            for j in range(6):
                x, y = pts[j : j + 2]
                self.assertFalse(closed_out(reverse_index(m), x, y, rec["inverse_cap"]))
                self.assertFalse(misses_by_drift(m, hist[j], y))
                if y not in hist[j]:
                    self.assertTrue(all(z not in hist[j] for z in pts[j + 2 :]))

    def test_limits(self):
        a = Tape.pair(7, 3)
        m = edit(parse(RAW["asc19"]), "L1=---")
        self.assertFalse(a.step(m))
        self.assertEqual(a.time, 0)
        with self.assertRaises(ValueError):
            edit(m, "Z0=0RA")
        with self.assertRaises(ValueError):
            parse("0LA0RB")
        with self.assertRaises(ValueError):
            a.step([-2] * 38)
