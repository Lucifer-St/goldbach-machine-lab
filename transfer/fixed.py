"""Exact fixed-trace feasibility for deterministic binary Turing machines.

Only the observed input, write and movement at each time are fixed.
A missing transition halts without writing or moving. No external packages.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

MOVES = ("0L", "0R", "1L", "1R")


def _natural(value, minimum=0):
    if type(value) is not int or value < minimum:
        raise ValueError(f"expected an integer >= {minimum}")


def _tape(ones):
    if not isinstance(ones, (tuple, list)) or any(type(i) is not int for i in ones):
        raise ValueError("ones must be a list of integer positions")
    if len(set(ones)) != len(ones):
        raise ValueError("duplicate tape position")
    return set(ones)


def _write(tape, head, move):
    (tape.add if move[0] == "1" else tape.discard)(head)
    return head + (1 if move[1] == "R" else -1)


@dataclass(frozen=True)
class Trace:
    """Head at zero. If halt is set, reads includes the final halted read."""

    moves: str
    ones: tuple = ()
    halt: bool = False
    reads: str | None = None

    def __post_init__(self):
        tape = _tape(self.ones)
        object.__setattr__(self, "ones", tuple(sorted(tape)))
        if type(self.halt) is not bool or not isinstance(self.moves, str):
            raise ValueError("invalid halt flag or moves")
        head = 0
        seen = []
        for i in range(0, len(self.moves), 2):
            move = self.moves[i : i + 2]
            if move not in MOVES:
                raise ValueError(f"invalid move at time {i // 2}")
            seen.append(str(int(head in tape)))
            head = _write(tape, head, move)
        if self.halt:
            seen.append(str(int(head in tape)))
        derived = "".join(seen)
        if self.reads is not None and self.reads != derived:
            raise ValueError("reads incomplete or inconsistent with the tape")
        object.__setattr__(self, "reads", derived)

    def events(self):
        return [
            (int(b), self.moves[2 * i : 2 * i + 2] or "!")
            for i, b in enumerate(self.reads)
        ]

    def prefix(self, length):
        _natural(length)
        if 2 * length > len(self.moves):
            raise ValueError("insufficient observed moves")
        return Trace(self.moves[: 2 * length], self.ones)


def sample(table, length, ones=(), halt=False):
    """Demand exactly length moves and, if requested, an immediate halted read."""
    _natural(length)
    if not isinstance(table, (list, tuple)) or not table:
        raise ValueError("missing start state")
    for row in table:
        if not isinstance(row, (list, tuple)) or len(row) != 2:
            raise ValueError("expected two cells per row")
        for z in row:
            if z is not None and (
                not isinstance(z, str)
                or not re.fullmatch(r"[01][LR](0|[1-9][0-9]*)", z)
                or int(z[2:]) >= len(table)
            ):
                raise ValueError(f"invalid transition {z!r}")
    head = state = 0
    tape = _tape(ones)
    moves = []
    for i in range(length):
        z = table[state][int(head in tape)]
        if z is None:
            raise ValueError(f"early halt at time {i}")
        moves.append(z[:2])
        head = _write(tape, head, z)
        state = int(z[2:])
    if halt and table[state][int(head in tape)] is not None:
        raise ValueError("expected an immediate halt")
    return Trace("".join(moves), ones, halt)


def capacities(k, mode, trace):
    _natural(k, 1)
    if mode not in ("reserve", "total", "halt") or trace.halt != (mode == "halt"):
        raise ValueError("choose halt exactly when the trace includes a halted read")
    if mode == "reserve":
        return [(k - 1, k), (k, k - 1)]
    return [(k, k)]


def _clique(x, bit):
    """Pick a sufficient pairwise conflict set, truncating the input trie at 20."""

    def select(times, depth):
        if depth >= 20 or len(times) < 2:
            return times[:1]
        result = []
        for act in MOVES:
            block = [i for i in times if x[i][1] == act]
            if not block:
                continue
            tails = [
                select(
                    [i + 1 for i in block if i + 1 < len(x) and x[i + 1][0] == b],
                    depth + 1,
                )
                for b in (0, 1)
            ]
            result.extend([u - 1 for u in max(tails, key=len)] or block[:1])
        return result

    return select([i for i, (b, act) in enumerate(x) if b == bit and act != "!"], 0)


class _Clash(Exception):
    pass


def _fold(x, labels, merges):
    """Close equality under matching reads. A missing last successor is free."""
    parent = labels.copy()
    rows = {i: {} for i in sorted(set(labels))}

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def insert(row, bit, move, dst):
        if bit in row:
            old, target = row[bit]
            if move != old:
                raise _Clash
            if target is not None:
                if dst is not None and dst != target:
                    merges.append((dst, target))
                return
        row[bit] = move, dst

    for i, (bit, move) in enumerate(x):
        insert(rows[labels[i]], bit, move, labels[i + 1] if i + 1 < len(x) else None)
    while merges:
        a, b = sorted(map(find, merges.pop()))
        if a != b:
            parent[b] = a
            for bit, (move, dst) in rows.pop(b).items():
                insert(rows[a], bit, move, dst)
    for row in rows.values():
        for bit, (move, dst) in row.items():
            if dst is not None:
                row[bit] = move, find(dst)
    return [find(i) for i in parent], rows


def _conflict(rows, a, b):
    """Search the pair graph for a common input continuation with unequal actions."""
    check = [(a, b)]
    seen = set()
    while check:
        u, v = check.pop()
        if u == v or (u, v) in seen:
            continue
        seen.add((u, v))
        for bit, (act, dst) in rows[u].items():
            if bit in rows[v]:
                other, end = rows[v][bit]
                if act != other:
                    return True
                if dst is not None and end is not None:
                    check.append((dst, end))
    return False


def _table(rows, k, mode):
    names = {u: i for i, u in enumerate(rows)}
    fill = "0R0" if mode == "total" else None
    table = [[fill, fill] for _ in range(k)]
    for u, row in rows.items():
        for bit, (act, dst) in row.items():
            if act != "!":
                table[names[u]][bit] = act + str(names.get(dst, 0))
    return table


def decide(trace, k, mode="reserve", max_nodes=None):
    """Return a replayable table, an exhaustive refutation, or UNKNOWN on budget."""
    limits = capacities(k, mode, trace)
    if max_nodes is not None:
        _natural(max_nodes)
    x = trace.events()
    initial = [_clique(x, b) for b in (0, 1)] + [[]]
    nodes = 0

    def visit(labels, merges, reps, caps):
        nonlocal nodes
        if max_nodes is not None and nodes >= max_nodes:
            raise TimeoutError
        nodes += 1
        while True:
            labels, rows = _fold(x, labels, merges)
            anchors = [[labels[i] for i in group] for group in reps]
            for a, cap in zip(anchors, caps):
                if len(a) > cap or len(set(a)) < len(a):
                    raise _Clash
            if len(rows) <= k and all(
                sum(b in row and row[b][0] != "!" for row in rows.values()) <= caps[b]
                for b in (0, 1)
            ):
                return _table(rows, k, mode), None
            splits = []
            for b, (a, cap) in enumerate(zip(anchors, caps)):
                # Column 2 tracks whole states if both symbol columns are assigned.
                if b == 2 and (splits or merges):
                    break
                for i, row in rows.items():
                    if i in a:
                        continue
                    # A full set of k distinct states also covers observations
                    # in the opposite column, even a final halted read.
                    if b != 2 and len(a) < k and (b not in row or row[b][0] == "!"):
                        continue
                    choices = [
                        j for j, ref in enumerate(a) if not _conflict(rows, i, ref)
                    ]
                    new = len(a) < cap
                    if not new and not choices:
                        raise _Clash
                    if not new and len(choices) == 1:
                        merges.append((i, a[choices[0]]))
                    elif not merges:
                        splits.append((new, len(choices), cap - len(a), i, b, choices))
            if not merges:
                break

        new, _, _, i, b, choices = min(splits)
        cases = {}
        for key in (["new"] if new else []) + choices:
            extension = [r.copy() for r in reps]
            equations = []
            if key == "new":
                extension[b].append(i)
            else:
                equations.append((i, anchors[b][key]))
            try:
                witness, cases[str(key)] = visit(labels, equations, extension, caps)
                if witness is not None:
                    return witness, None
            except _Clash:
                cases[str(key)] = {}
        return None, {"column": b, "time": i, "cases": cases}

    trees = []
    try:
        for caps in limits:
            try:
                table, tree = visit(list(range(len(x))), [], initial, (*caps, k))
                if table is not None:
                    if (
                        sample(table, len(trace.moves) // 2, trace.ones, trace.halt)
                        != trace
                    ):
                        raise RuntimeError("constructed witness failed replay")
                    return {"status": "SAT", "nodes": nodes, "table": table}
                trees.append(tree)
            except _Clash:
                trees.append({})
    except (TimeoutError, RecursionError):
        return {"status": "UNKNOWN", "nodes": nodes}
    return {"status": "UNSAT", "nodes": nodes, "cliques": initial[:2], "trees": trees}
