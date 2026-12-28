"""Bounded pure controllers, exact relative tape compared at the first
entry1. Translate the test to a designated input class. Check the GPU
against a Python simulator using sets of absolute integer positions."""

import random
from collections import Counter
from pathlib import Path

from device import Device, Int32, U, Z, c

BL = (1 << 60) - 1
clean = [14, 9, 4, 9, 20, 18, 21, 19, 17, 24, 5, 25]
points = (
    (4, 2),
    (2, 4),
    (2, 2),
    (2, 3),
    (3, 2),
    (2, 6),
    (3, 4),
    (9, 2),
    (4, 3),
    (3, 3),
    (2, 9),
    (11, 4),
    (9, 5),
    (5, 4),
    (6, 2),
)


class Case(c.Structure):
    _fields_ = [(n, U) for n in ["w", "h", "s", "end", "cap"]]


class Item(c.Structure):
    _fields_ = [("m", Z), ("slot", U), ("width", U)]

    def key(self):
        return self.m, self.slot, self.width


def divisor(n):
    return n // next(d for d in range(2, n + 1) if n % d == 0)


def pair(p, q):
    return set(range(p + q + 3)) - {p + 1}


def mask(w):
    return sum(1 << i for i in w)


def example(p, q, k, limit, x=8):
    w = pair(p, q)
    for pos, n in [(0, p), (p + 2, q)]:
        d = divisor(n)
        h = pos + n - d
        if k & 1:
            w.remove(h)
        if k & 2:
            w.remove(h + 1)
        if d > 1:
            s, h, g = 1, h + 2, pair(p - 1, q + 1)
            break
    else:
        s, h, g = 0, p + q + 4, pair(p + q, 2)
    assert h + x < 32 and max(w) + x <= 31
    return Case(mask(w) << x, h + x, s, mask(g), limit + 4 * (p + q))


def cases(k, limit, ps=points, origin=8):
    return (Case * len(ps))(*(example(p, q, k, limit, origin) for p, q in ps))


def decode(x):
    return [(x >> (5 * j)) & 31 for j in range(12)]


def encode(row):
    assert len(row) == 12 and all(z == 31 or 0 <= z < 28 for z in row)
    return sum(x << (5 * j) for j, x in enumerate(row))


def ref(m, b):
    w = {i for i in range(32) if b.w >> i & 1}
    h = b.h
    q = b.s
    for i in range(b.cap + 1):
        if h < 0 or h >= 32:
            return -2
        r = int(h in w)
        if not q and r:
            target = {j + h for j in range(32) if b.end >> j & 1}
            return -1 if w == target else -2
        if i == b.cap:
            return -2
        k = (2 * q - 2 + r) if q > 1 else q
        act = 2 if (q, r) == (1, 0) else (m >> (5 * k)) & 31
        if act == 31:
            return k
        if act & 1:
            w.add(h)
        else:
            w.discard(h)
        h += 1 if act & 2 else -1
        q = act // 4


def judge(m, bs):
    a = [ref(m, b) for b in bs]
    return -2 if -2 in a else next((j for j in a if j >= 0), -1)


def allot(m, slot, x):
    assert (m >> (slot * 5)) & 31 == 31
    return m ^ ((31 - x) << (slot * 5))


def extend(a, bs, n, allow=0xFFFFFFFF):
    for x in range(4 * min(n, a.width + 1)):
        if not (allow >> x) & 1:
            continue
        m = allot(a.m, a.slot, x)
        r = judge(m, bs)
        if r != -2:
            yield m, r, max(a.width, x // 4 + 1)


class Warp:
    def __init__(self, d, batch=8192, levels=13, win=8192):
        self.d = d
        self.tiles = batch
        self.cnt = win
        self.work = [d.alloc(16 * batch * 33) for _ in range(levels)]
        self.cases = d.alloc(4096)
        self.stat = d.alloc(12)
        self.hits = d.alloc(win * 8)
        self.layers = levels

    def setup(self, bs):
        assert 0 < len(bs) <= 100
        self.bs = bs
        self.d.up(self.cases, bs)

    def profile(self, ms):
        n = len(ms)
        a = (Z * n)(*ms)
        results = (Int32 * (len(self.bs) * n))()
        assert max(c.sizeof(a), c.sizeof(results)) <= 16 * self.tiles * 33
        self.d.up(self.work[0], a)
        self.d.call(
            "verify",
            (n + 127) // 128,
            128,
            [self.work[0], self.work[1], self.cases, Int32(len(self.bs)), Int32(n)],
        )
        self.d.down(results, self.work[1])
        return results

    def expand(self, level, n, offset, taken, rows, allow=0xFFFFFFFF):
        assert 0 < n <= self.tiles and 0 <= taken < self.tiles
        assert 0 <= level < self.layers - 1
        src = Z(self.work[level].value + 16 * offset)
        d = self.d
        d.clear(self.stat, 12)
        d.call(
            "expand",
            (n + 3) // 4,
            128,
            [
                src,
                self.work[level + 1],
                self.hits,
                self.cases,
                Int32(len(self.bs)),
                Int32(n),
                U(rows),
                U(allow),
                self.stat,
                U(taken),
                U(self.cnt),
            ],
        )
        z = (U * 3)()
        d.down(z, self.stat)
        assert (
            z[1] <= self.cnt
            and z[0] <= n * 28
            and z[0] + z[1] <= z[2]
            and z[2] <= 28 * n
        ), list(z)
        hits = (Z * z[1])()
        if z[1]:
            d.down(hits, self.hits)
        return z[0], list(hits), z[2]

    def read(self, level, n, offset=0):
        a = (Item * n)()
        if n:
            self.d.down(a, self.work[level], off=16 * offset)
        return list(a)

    def write(self, level, items):
        x = (Item * len(items))(*items)
        self.d.up(self.work[level], x)


def program():
    return Path(__file__).with_name("controller.cu").read_text(encoding="utf8")


def test():
    rng = random.Random(190087)
    ct = Counter()
    with Device(program()) as d:
        g = Warp(d, 4096, 3)
        hit = encode(clean)
        for k in [0, 1, 2, 3]:
            bs = cases(k, 57)
            g.setup(bs)
            ms = [hit, BL]
            for _ in range(1400):
                v = rng.randint(0, 12)
                m = (
                    clean.copy()
                    if rng.randrange(3) == 0
                    else [rng.randrange(28) for i in range(12)]
                )
                for j in rng.sample(range(12), v):
                    m[j] = 31
                ms.append(encode(m))
            if k == 0:
                assert judge(hit, bs) == -1
            res = g.profile(ms)
            for i, m in enumerate(ms):
                for ix, b in enumerate(bs):
                    r = ref(m, b)
                    assert r == res[i * len(bs) + ix], (
                        i,
                        k,
                        ix,
                        r,
                        res[i * len(bs) + ix],
                        decode(m),
                    )
                    ct["tests"] += 1
                    ct["success"] += int(r == -1)
            items = [Item(m, s, 7) for m in ms if (s := judge(m, bs)) >= 0][:60]
            if k == 0:
                for j in range(12):
                    m = hit | (31 << (5 * j))
                    assert judge(m, bs) == j
                    items.append(Item(m, j, 7))
            for m in [BL, allot(BL, 1, 8)]:
                items.append(Item(m, judge(m, bs), 2 if m == BL else 3))
            for mask0 in [0xFFFFFFFF, 0x7B7D700]:
                want = [q for a in items for q in extend(a, bs, 7, mask0)]
                g.write(0, items)
                n, sol, total = g.expand(0, len(items), 0, 0, 7, mask0)
                saved = sorted(z.key() for z in g.read(1, n))
                assert sorted(x for x in want if x[1] != -1) == saved
                assert sorted(x[0] for x in want if x[1] == -1) == sorted(sol)
                ct["children"] += total
                ct["open"] += n
                ct["hits"] += len(sol)
        print(ct, flush=True)


if __name__ == "__main__":
    test()
