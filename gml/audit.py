"""Absolute-coordinate check of all 742 witnesses.

Ported from the local LC18 PivotSeal audit. Soundness of the non-recurrence,
parity and drift inferences is proved separately in formal/. No time cutoff
is used as evidence of non-reachability.
"""

import collections
import hashlib
import json

from .machine import RAW, ROOT, parse


def audit():
    if not __debug__:
        raise RuntimeError("Run the certificate audit without -O or PYTHONOPTIMIZE")
    here = ROOT / "data"
    assert (
        hashlib.sha256((here / "pivot-cuts.json").read_bytes()).hexdigest()
        == "580aba3c2dc09638089b4ec9bf219011a969613a500acceddb9e47f442f83231"
    )
    basis = list(parse(RAW["pivot18"]))
    assert len(basis) == 36 and (basis[32], basis[4], basis[22]) == (0, 56, 9)
    basis[32] = basis[4] = basis[22] = -1
    assert all(-1 <= a < 72 for a in basis)

    def pair(p, q):
        return 11, frozenset(range(p + q + 3)) - {p + 1}

    def prime(n):
        return n >= 2 and not any(n % r == 0 for r in range(2, n))

    def succ(p, q):
        return (p + q, 2) if prime(p) and prime(q) else (p - 1, q + 1)

    def final(p, q):
        assert (p + q) % 2 and p >= 1 and q >= 2
        for j in range(25):
            if p == 1:
                return q + 1
            p, q = succ(p, q)
        raise AssertionError("fuel")

    def path(m, p, q, t):
        s, w = pair(p, q)
        w = set(w)
        x = 0
        trace = []
        for j in range(t + 1):
            trace.append(((s, frozenset(i - x for i in w)), x))
            if j == t:
                return trace
            a = m[2 * s + int(x in w)]
            assert a >= 0
            (w.add if a & 1 else w.discard)(x)
            x += 1 if a & 2 else -1
            s = a // 4

    def unpack(t):
        s, left, r = t
        return s, frozenset(
            [i for i in range(r.bit_length()) if r >> i & 1]
            + [-1 - j for j in range(left.bit_length()) if left >> j & 1]
        )

    def verify(m, kind, p, q, t, *extra):
        assert min(p, q) >= 2 and t >= 0
        tr = path(m, p, q, t)
        dest, h = tr[-1]
        s, w = dest
        if kind == "halt":
            assert m[2 * s + int(0 in w)] == -1 and all(
                y != pair(*succ(p, q)) for y, _ in tr
            )
        elif kind == "repeat":
            assert 0 <= extra[0] < t and tr[extra[0]][0] == dest
        elif kind == "ray":
            assert final(p, q) == 11
            j, d, k = extra
            assert 0 <= j < t and d in (0, 1) and k >= 0
            sign = 2 * d - 1
            (u, old), left = tr[j]
            assert s == u and t > j and sign * (h - left) >= 0
            assert all(sign * (x - left) >= -k for _, x in tr[j:])
            assert all(sign * x < -k for x in old ^ w)
        elif kind == "meet":
            a, b, j = extra
            assert dest == path(m, a, b, j)[-1][0]
            assert (p + q) % 2 != (a + b) % 2 or final(p, q) != final(a, b)
        elif kind == "chain":
            a, b, j, k = extra
            assert dest == path(m, a, b, j)[-1][0]
            assert k > 0
            source = (p, q)
            for i in range(k):
                assert min(source) >= 2
                source = succ(*source)
            assert source == (a, b)
            assert t <= j or tr[t - j][0] != pair(a, b)
        else:
            raise AssertionError(kind)

    opts = range(-1, 72)
    seen = bytearray(73**3)

    def paint(U, V, W):
        assert all(row and all(v in opts for v in row) for row in (U, V, W))
        added = 0
        for a in U:
            for b in V:
                t = a + 1 + 73 * (b + 1)
                for c in W:
                    z = t + 5329 * (c + 1)
                    if not seen[z]:
                        seen[z] = 1
                        added += 1
        return added

    ct = collections.Counter()
    summary = collections.Counter()
    stages = []
    docs, sets = json.loads((here / "pivot-cuts.json").read_bytes())
    for a, b, c, _, kind, *w in docs:
        m = basis.copy()
        m[32] = a
        m[4] = b
        m[22] = c
        verify(m, kind, *w)
        added = paint(*[opts if z == -2 else [z] for z in (a, b, c)])
        ct[kind] += 1
        summary[kind] += added
    stages.append(sum(seen))
    for p, q, C, U, V, W0 in sets:
        assert 2 <= p and 2 <= q
        W = set(map(unpack, C))
        assert pair(*succ(p, q)) in W and pair(p, q) not in W
        for st, tape in W:
            for slot, moves in enumerate(
                ({32: U, 4: V, 22: W0}.get(j, [a])) for j, a in enumerate(basis)
            ):
                for a in moves:
                    if a < 0 or a // 4 != st:
                        continue
                    old = -1 if a & 2 else 1
                    if (old in tape) != (a % 2 == 1):
                        continue
                    pred = frozenset(i - old for i in tape if i != old) | (
                        {0} if slot % 2 else set()
                    )
                    assert (slot // 2, pred) in W
        ct["closed"] += 1
        summary["closed"] += paint(U, V, W0)
    assert all(seen)
    stages.append(sum(seen))
    return dict(
        witnesses=ct,
        first_covered=summary,
        total=sum(seen),
        inverse_states=sum(len(z[2]) for z in sets),
    )
