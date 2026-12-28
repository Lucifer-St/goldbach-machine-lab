"""Controlled ablations for three independent, unbounded counter specifications.

Every law is C(n) ->+ C(n+1), for ALL n >= 1, with distinct checkpoints.
Thus every admissible orbit from a checkpoint is infinite and injective.
Each negative test uses finitely many *necessary* conditions. A survivor is unknown.
"""

from collections import Counter
from itertools import combinations, product

from .machine import parse, require


# Configuration (state, left half in reverse, head and right half). LSB is nearest.
def step(m, c):
    s, left, r = c
    a = m[2 * s + (r & 1)]
    if a < 0:
        return None
    if a & 2:
        return a // 4, 2 * left + (a & 1), r // 2
    return a // 4, left // 2, 4 * (r // 2) + 2 * (a & 1) + (left & 1)


def reverse_index(m):
    by_dest = [[] for _ in range(len(m) // 2)]
    for slot, a in enumerate(m):
        if a >= 0:
            by_dest[a // 4].append((slot // 2, slot & 1, a & 3))
    return by_dest


def predecessors(idx, c):
    s, left, r = c
    for prev, bit, wd in idx[s]:
        if wd & 2:
            if left & 1 == wd & 1:
                yield prev, left // 2, 2 * r + bit
        elif (r >> 1) & 1 == wd:
            yield prev, 2 * left + (r & 1), 2 * (r // 4) + bit


def closed_out(idx, x, y, cap):
    """Only a finished inverse closure can reject. Exceeding the cap is unknown."""
    todo, seen = [y], {y}
    for c in todo:
        for p in predecessors(idx, c):
            if p == x:
                return False
            if p not in seen:
                if len(seen) >= cap:
                    return False
                seen.add(p)
                todo.append(p)
    return True


def neighbors(m, radius):
    """Exact Hamming shells, including undefined as an ordinary action."""
    for d in range(radius + 1):
        for slots in combinations(range(len(m)), d):
            choices = [[a for a in range(-1, 2 * len(m)) if m[i] != a] for i in slots]
            for vs in product(*choices):
                a = list(m)
                for i, v in zip(slots, vs):
                    a[i] = v
                yield tuple(a)


def prefix(m, x, cap):
    hist = {}
    for i in range(cap + 1):
        if x in hist:
            return hist, "repeat"
        hist[x] = i
        x = step(m, x)
        if x is None:
            return hist, "halt"
    return hist, None


def forbidden_join(a, b, y):
    # From x, y must occur at some r>0. A shared z at i,j forces r=i-j.
    # If y already occurred in a, injectivity can also test its timestamp.
    k = a.get(y)
    for z, j in b.items():
        i = a.get(z)
        if i is not None and (k is None or i != k + j):
            return True
    return False


def misses_by_drift(m, hist, y):
    """The outward half-tape at each phase repeats up to translation.
    Reject if no phase even projects to the required target. All reads during
    a period must stay on the checked side, including the scanned cell.
    """
    if y in hist:
        return False
    past = {1: {}, -1: {}}
    heads = []
    path = list(hist)
    h = 0
    for j, (s, left, r) in enumerate(path):
        heads.append(h)
        for d, key in ((1, (s, r)), (-1, (s, left, r & 1))):
            times = past[d].setdefault(key, [])
            for i in reversed(times):
                if d * (h - heads[i]) <= 0:
                    continue
                if any(d * (v - heads[i]) < 0 for v in heads[i:j]):
                    continue
                if d > 0:
                    if all((u, b) != (y[0], y[2]) for u, a, b in path[i:j]):
                        return True
                elif all(
                    (u, a, b & 1) != (y[0], y[1], y[2] & 1) for u, a, b in path[i:j]
                ):
                    return True
            times.append(j)
        h += (m[2 * s + (r & 1)] & 2) - 1
    return False


def unary(n):
    return 0, 0, (1 << n) - 1


def binary(n):
    return 0, 1, n  # fixed left delimiter 1


def wings(n):
    return 0, (1 << n) - 1, 2 * ((1 << n) - 1)


CASES = {
    # unary append and rewind, binary carry, two outward sweeps and return
    "unary": ("1LB1RA_0RA1LB", unary, 4),
    "binary": ("1LB0RA_0LB1RA", binary, 4),
    "wings": ("0RB---_1LC1RB_0LD1LC_1RE1LD_0LF1RE_---1RA", wings, 2),
}


def ablate(name, cap, inputs=6, back=24):
    raw, enc, radius = CASES[name]
    ref = parse(raw)
    points = [enc(n) for n in range(1, inputs + 2)]
    counts = Counter(total=0, basic=0, reverse_only=0, delay_only=0, both=0, unknown=0)
    strong = Counter(drift_or_skip=0, delay_extra=0, remaining=0)
    example = None
    for m in neighbors(ref, radius):
        counts["total"] += 1
        seq = []
        for x in points:
            h, reason = prefix(m, x, cap)
            if reason:
                counts["basic"] += 1
                break
            seq.append(h)
        else:
            delay = any(
                forbidden_join(a, b, y) for a, b, y in zip(seq, seq[1:], points[1:])
            )
            inv = reverse_index(m)
            rev = any(closed_out(inv, x, y, back) for x, y in zip(points, points[1:]))
            group = (
                ("both" if rev else "delay_only")
                if delay
                else ("reverse_only" if rev else "unknown")
            )
            counts[group] += 1
            if not rev:
                # Stronger baseline checks out-of-order sampled checkpoints
                # and one-sided drift. Share all the forward prefixes.
                simple = any(
                    y not in a
                    and (
                        any(z in a for z in points[k + 2 :]) or misses_by_drift(m, a, y)
                    )
                    for k, (a, y) in enumerate(zip(seq, points[1:]))
                )
                if simple:
                    strong["drift_or_skip"] += 1
                elif delay:
                    strong["delay_extra"] += 1
                    if example is None:
                        example = m
                else:
                    strong["remaining"] += 1
            if m == ref:
                require(group == "unknown" and not simple, "positive control rejected")
    require(sum(counts.values()) == 2 * counts["total"], "partition mismatch")
    require(sum(strong.values()) == counts["delay_only"] + counts["unknown"], "overlap")
    return {
        "family": name,
        "prefix": cap,
        "inverse_cap": back,
        "pairs": inputs,
        "radius": radius,
        **counts,
        **strong,
        "delay_example": example,
    }


def experiment():
    return [ablate(name, cap) for name in CASES for cap in (4, 12, 32)]
