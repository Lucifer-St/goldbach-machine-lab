"""Reproduce LC18TriProof's divisor markers and the long 17-state regression."""

import itertools
from collections import Counter

from .machine import RAW, Tape, cells, parse, prime, require, successor

m = parse(RAW["asc19"])


def pair(p, q, h=0):
    return cells(p, q, h=h)


def first(n):
    return next(a for a in range(2, n + 1) if n % a == 0)


def play(p, q):
    w = set() if p == 0 else pair(p, q)
    s = 14 if p == 0 else 11
    head = 0
    marks = 0
    used = set()
    x = 0
    prevI = False
    for i in range(600000):
        if i:
            if p == 0 and s == 11 and w == pair(2, 2, head):
                assert i == 42
                break
            if p == 1 and s == 1 and head == 2 and w == pair(1, q) - {0}:
                assert i == 2 and m[2] == -1
                break
            if p >= 2 and s == 11:
                ok = first(p) == p and first(q) == q
                if w == (pair(p + q, 2, head) if ok else pair(p - 1, q + 1, head)):
                    assert head == int(first(p) == p)
                    break
                if head == p + 2 and first(p) == p and x == 0:
                    x = p + 2
        j = 2 * s + int(head in w)
        if p >= 2 and s == 8 and not prevI:
            n = q if x else p
            k = head - x - 1
            d = next(y for y in range(k + 1, n + 1) if x + y not in w)
            t = next(y for y in range(d + 1, n + 1) if x + y in w)
            assert 2 <= d < t <= n and k == (t - d - 1) % d and d <= first(n)
            assert {y for y in range(n + 1) if x + y not in w} == {k} | set(range(d, t))
            marks += 1
        prevI = s == 8
        v = m[j]
        used.add(j)
        assert v >= 0, (p, q, i, s, head)
        (w.add if v % 2 else w.discard)(head)
        s = v // 4
        head += (v & 2) - 1
    else:
        raise AssertionError
    return [p, q, i, head, marks], used


def positive():
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE")
    a = Tape(0, 0, set())
    for _ in range(43):
        require(a.step(m), "halt during boot")
    require(a.relative() == Tape.pair(2, 2).relative(), "A boot")
    points = [
        (0, 0),
        *itertools.product(range(1, 26), range(2, 26)),
        *[
            [35, 2],
            [2, 35],
            [49, 2],
            [2, 49],
            [35, 49],
            [47, 49],
            [49, 47],
            [43, 47],
            [47, 2],
            [2, 47],
            [31, 35],
            [29, 31],
            [2, 77],
            [77, 2],
        ],
    ]
    records = []
    slots = set()
    counts = Counter()
    for p, q in points:
        r, hit = play(p, q)
        records.append(r)
        slots.update(hit)
        counts[
            "boot"
            if p == 0
            else "unit"
            if p == 1
            else "LC"
            if first(p) != p
            else "RC"
            if first(q) != q
            else "PP"
        ] += 1
    marks = sum(r[-1] for r in records)
    longest = max(records, key=lambda x: x[2])[:3]
    require(
        counts == dict(boot=1, unit=24, LC=365, RC=140, PP=85)
        and marks == 39381
        and longest == [43, 47, 106917],
        "regression mismatch",
    )
    return dict(
        pairs=len(points) - 1,
        counts=counts,
        markers=marks,
        longest=longest,
        boots={"A": 43, "O": 42},
    )


def warm():
    """Continuous run with no tape rewrites. Start on the preloaded pair (3,3)."""
    table = parse(RAW["warm17"])
    p = q = 3
    a = Tape.pair(p, q, True)
    counts = Counter()
    spans = []
    while len(spans) < 500:
        dest = successor(p, q, True)
        goal = cells(*dest, warm=True)
        t = a.time
        kind = "LC" if not prime(p) else "PP" if prime(q) else "RC"
        for _ in range(1000000):
            if not a.step(table):
                require(
                    (p, q, kind, a.time, a.time - t, a.slot, a.head)
                    == (89, 9, "RC", 11508491, 407653, 24, 101),
                    "unexpected halt",
                )
                require(counts == dict(PP=46, LC=68), "different trace")
                spans.append([t, p, q, a.time, kind])
                return dict(
                    steps=a.time,
                    slot="M0",
                    head=a.head,
                    completed=counts,
                    last=[p, q],
                    last_steps=a.time - t,
                    spans=spans,
                )
            if a.state == 11 and a.head == 0 and a.ones == goal:
                break
        else:
            raise ValueError("warm regression limit exceeded")
        counts[kind] += 1
        spans.append([t, p, q, a.time, kind])
        p, q = dest
    raise ValueError("expected halt not found")
