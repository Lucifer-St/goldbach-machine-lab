"""Read portable tables and finite contradiction trees, without importing the solver."""

import argparse
import hashlib
import json
import re
from itertools import combinations
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def observe(spec):
    """Reconstruct the input sequence with a dictionary tape."""
    tape = {}
    for i in spec.get("ones", []):
        require(type(i) is int and i not in tape, "invalid tape")
        tape[i] = 1
    moves = spec["moves"]
    require(
        isinstance(moves, str) and re.fullmatch(r"(?:[01][LR])*", moves), "bad move"
    )
    events = []
    head = 0
    for i in range(0, len(moves), 2):
        events.append((tape.get(head, 0), moves[i : i + 2]))
        tape[head] = int(moves[i])
        head += {"L": -1, "R": 1}[moves[i + 1]]
    if spec.get("halt", False):
        events.append((tape.get(head, 0), "!"))
    if "reads" in spec:
        require(
            "".join(str(b) for b, _ in events) == spec["reads"], "inconsistent reads"
        )
    return events


def replay(table, events, k, mode):
    require(len(table) == k, "wrong table size")
    for row in table:
        require(len(row) == 2, "wrong row size")
        for z in row:
            if z is not None:
                require(
                    isinstance(z, str)
                    and re.fullmatch("[01][LR](0|[1-9][0-9]*)", z)
                    and int(z[2:]) < k,
                    "invalid action",
                )
    holes = sum(cell is None for row in table for cell in row)
    require((mode == "total") == (holes == 0), "wrong halt convention")
    state = 0
    for i, (bit, act) in enumerate(events):
        z = table[state][bit]
        if act == "!":
            require(z is None, "missing halted read")
        else:
            require(z is not None and z[:2] == act, f"wrong action at {i}")
            state = int(z[2:])


def _coarsen(labels, equations):
    # Equations are between current state labels. Compute undirected components.
    neighbors = {}
    for a, b in equations:
        neighbors.setdefault(a, set()).add(b)
        neighbors.setdefault(b, set()).add(a)
    renamed = {}
    for root in sorted(neighbors):
        if root in renamed:
            continue
        todo = [root]
        while todo:
            v = todo.pop()
            if v not in renamed:
                renamed[v] = root
                todo.extend(neighbors[v])
    return [renamed.get(i, i) for i in labels]


def _separate(edges, u, v):
    # Follow each common input, stopping when either continuation ends.
    known = {(u, v)}
    queue = [(u, v)]
    for a, b in queue:
        for bit in (0, 1):
            left, right = edges.get((a, bit)), edges.get((b, bit))
            if left is None or right is None:
                continue
            if left[0] != right[0]:
                return True
            pair = (left[1], right[1])
            if None not in pair and pair not in known:
                queue.append(pair)
                known.add(pair)
    return False


def _close(events, labels, anchors, caps):
    """Return None only for a derived contradiction."""
    while True:
        edges = {}
        equalities = []
        for i, (bit, action) in enumerate(events):
            key = labels[i], bit
            nxt = labels[i + 1] if i + 1 < len(events) else None
            if key in edges:
                prev, dest = edges[key]
                if prev != action:
                    return None
                if nxt is not None and dest != nxt:
                    equalities.append((dest, nxt))
            else:
                edges[key] = action, nxt
        if not equalities:
            for b, cap in enumerate(caps):
                refs = [labels[j] for j in anchors[b]]
                if len(set(refs)) != len(refs) or len(refs) > cap:
                    return None
                if len(refs) != cap:
                    continue
                for u in set(labels).difference(refs):
                    if cap < caps[2] and edges.get((u, b), ("!",))[0] == "!":
                        continue
                    choices = [v for v in refs if not _separate(edges, u, v)]
                    if not choices:
                        return None
                    if len(choices) == 1:
                        equalities.append((u, choices[0]))
        if not equalities:
            return labels, edges
        labels = _coarsen(labels, equalities)


def _check_tree(tree, events, labels, anchors, caps):
    closed = _close(events, labels, anchors, caps)
    if closed is None:
        require(tree == {}, "expected a closed leaf")
        return
    require(
        isinstance(tree, dict) and set(tree) == {"column", "time", "cases"},
        "unproved leaf or malformed split",
    )
    labels, edges = closed
    b, t, cases = tree["column"], tree["time"], tree["cases"]
    require(
        type(b) is int and 0 <= b <= 2 and type(t) is int and 0 <= t < len(events),
        "invalid split",
    )
    u = labels[t]
    refs = [labels[j] for j in anchors[b]]
    require(u not in refs, "duplicate anchor")
    if b != 2 and len(refs) < caps[2]:
        require(edges.get((u, b), ("!",))[0] != "!", "not a used cell")
    required = {str(j) for j, v in enumerate(refs) if not _separate(edges, u, v)}
    if len(refs) < caps[b]:
        required.add("new")
    require(
        isinstance(cases, dict) and required and set(cases) == required,
        "missing or spurious branch",
    )
    for key, child in cases.items():
        if key == "new":
            expanded = [a.copy() for a in anchors]
            expanded[b].append(t)
            _check_tree(child, events, labels, expanded, caps)
        else:
            merged = _coarsen(labels, [(u, refs[int(key)])])
            _check_tree(child, events, merged, anchors, caps)


def check(spec, k, mode, result):
    require(type(k) is int and k >= 1, "invalid state count")
    require(
        mode in ("reserve", "total", "halt")
        and spec.get("halt", False) is (mode == "halt"),
        "invalid mode",
    )
    events = observe(spec)
    if result["status"] == "SAT":
        replay(result["table"], events, k, mode)
        return
    require(result["status"] == "UNSAT", "UNKNOWN cannot be certified")
    cliques = result["cliques"]
    require(len(cliques) == 2, "expected two columns")
    raw = {
        (i, b): (a, i + 1 if i + 1 < len(events) else None)
        for i, (b, a) in enumerate(events)
    }
    for b, group in enumerate(cliques):
        for i in group:
            require(
                type(i) is int
                and 0 <= i < len(events)
                and events[i][0] == b
                and events[i][1] != "!",
                "invalid anchor",
            )
        for i, j in combinations(group, 2):
            require(_separate(raw, i, j), "unproved separation")
    caps = [(k - 1, k, k), (k, k - 1, k)] if mode == "reserve" else [(k, k, k)]
    require(len(result["trees"]) == len(caps), "missing capacity case")
    for tree, limits in zip(result["trees"], caps):
        _check_tree(tree, events, list(range(len(events))), [*cliques, []], limits)


def check_source(statement, ref):
    """Optional offline check of the exact public UTF-8 statement bytes."""
    require(
        hashlib.sha256(statement).hexdigest() == ref["statement_sha256"],
        "unexpected statement bytes",
    )
    cell = r"(none|some \((?:true|false), (?:true|false), [0-9]+\))"
    pattern = rf"^\s*\| ([0-9]+|_) => \({cell}, {cell}\)"
    rows = re.findall(pattern, statement.decode("utf-8"), re.MULTILINE)
    require(
        [s for s, _, _ in rows] == [str(i) for i in range(17)] + ["_"],
        "unexpected reference rows",
    )

    def convert(z):
        if z == "none":
            return None
        w, d, t = z[6:-1].split(", ")
        return ("1" if w == "true" else "0") + ("R" if d == "true" else "L") + t

    table = [[convert(a), convert(b)] for _, a, b in rows]
    replay(table, observe(ref), 18, "reserve")


def verify_bundle(statement=None):
    here = Path(__file__).resolve().parent
    ref = json.loads((here / "reference.json").read_text(encoding="utf-8"))
    require(
        ref["ones"] == []
        and hashlib.sha256(ref["moves"].encode("ascii")).hexdigest()
        == "89ed7db96e3cbc7c0c7b0763070dd033e2b80075223b9539ad4f6cc0c5a98809",
        "wrong reference observations",
    )
    if statement is not None:
        check_source(statement, ref)
    bundle = json.loads((here / "results.json").read_text(encoding="utf-8"))
    expected = {
        (1025, 16, "total", "UNSAT"),
        (1025, 17, "reserve", "SAT"),
        (1026, 17, "reserve", "UNSAT"),
        (1541, 17, "total", "SAT"),
        (1541, 18, "reserve", "SAT"),
    }
    for item in bundle["cases"]:
        if "reference_prefix" in item:
            count = item["reference_prefix"]
            key = count, item["k"], item["mode"], item["result"]["status"]
            require(key in expected, "unexpected reference case")
            expected.remove(key)
            spec = {"moves": ref["moves"][: 2 * count], "ones": ref["ones"]}
        else:
            spec = item["trace"]
        check(spec, item["k"], item["mode"], item["result"])
    require(not expected, "incomplete reference evidence")
    return len(bundle["cases"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--statement", type=Path, help="exact public statement text")
    args = parser.parse_args()
    statement = args.statement.read_bytes() if args.statement else None
    print(f"Checked {verify_bundle(statement)} certificates")
