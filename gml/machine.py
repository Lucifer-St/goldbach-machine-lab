"""Two-symbol machines with no implicit halt step. A row has two triples."""

from __future__ import annotations

import json
import math
import re
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RAW = json.loads((ROOT / "data/machines.json").read_text(encoding="ascii"))


def action(word: str, states: int) -> int:
    if word == "---":
        return -1
    if not re.fullmatch("[01][LR][A-Z]", word) or ord(word[2]) - 65 >= states:
        raise ValueError(f"invalid transition {word!r} for {states} states")
    return (ord(word[2]) - 65) * 4 + 2 * (word[1] == "R") + int(word[0])


def parse(raw: str) -> tuple[int, ...]:
    rows = raw.split("_")
    if len(rows) > 26 or any(len(x) != 6 for x in rows):
        raise ValueError("expected one pair of triples per row")
    return tuple(action(x[i : i + 3], len(rows)) for x in rows for i in (0, 3))


def edit(table, change):
    """For example, L1=---. Unused slot markers are never executable."""
    if not re.fullmatch("[A-Z][01]=.{3}", change):
        raise ValueError("expected a slot and an action, e.g. L1=1RA")
    slot = 2 * (ord(change[0]) - 65) + int(change[1])
    if slot >= len(table):
        raise ValueError("row out of range")
    m = list(table)
    m[slot] = action(change[3:], len(m) // 2)
    return tuple(m)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def successor(p, q, warm=False):
    if p < 2 or q < 2:
        raise ValueError("pair transition requires both summands >= 2")
    if prime(p) and prime(q):
        return (p + q - 1, 3) if warm else (p + q, 2)
    return p - 1, q + 1


def cells(p, q, warm=False, h=0):
    if p < 1 or q < 1:
        raise ValueError("positive summands required")
    return set(range(h, h + p + q + 3 - int(warm))) - {h + p + 1}


@dataclass
class Tape:
    state: int
    head: int
    ones: set[int]
    time: int = 0

    @classmethod
    def pair(cls, p, q, warm=False):
        return cls(11, 0, cells(p, q, warm))

    @property
    def slot(self):
        return 2 * self.state + int(self.head in self.ones)

    def relative(self):
        return self.state, frozenset(x - self.head for x in self.ones)

    def step(self, table):
        v = table[self.slot]
        if v == -1:
            return False
        if v < 0:
            raise ValueError("witness reads an unspecified transition")
        (self.ones.add if v & 1 else self.ones.discard)(self.head)
        self.head += (v & 2) - 1
        self.state = v // 4
        self.time += 1
        return True

    def status(self, table):
        return dict(
            step=self.time,
            head=self.head,
            state=chr(65 + self.state),
            read=int(self.head in self.ones),
            halted=table[self.slot] == -1,
            ones=sorted(self.ones),
        )


def require(condition, message):
    if not condition:
        raise ValueError(message)
