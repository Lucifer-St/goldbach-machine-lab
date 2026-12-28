# Fixed-trace minimization

**Move 1,026 is the first impossible move** for a binary machine with at most
17 working states and a reserved halt cell following the reference from a blank
tape. The 17-state witness for 1,025 moves writes `0L` where move 1,026 requires
`1L`. The lower bound uses a separate proof covering every candidate table.
A fully defined 17-state machine follows all 1,541 recorded moves.

The statement fixes every write and direction. It leaves the state sequence
free. It gives no lower bound for a different route to the same final tape,
for the underlying arithmetic problem, or for an unobserved continuation.

## Run offline

Use Python 3.10 or newer from this directory. All Python files use only
the standard library. The first command needs only `verify.py` and the two JSON
files.

```sh
python -B verify.py
python -B reproduce.py
python -B -m unittest -v
```

* `verify.py` checks the 29 certificates in [results.json](results.json) without
  importing the search code. It pins the reference observations and checks the
  five required reference verdicts.
* `reproduce.py` regenerates all 29 answers in memory, checks each independently
  and compares the result with the stored data. Add `--write` only to replace
  the fixture.
* `test_fixed.py` enumerates the 25 one-state and 6,561 two-state tables
  including undefined transitions. It compares every move word of length
  0 through 5 on blank tape and with ones at −1 and 0 under all three modes.
  This gives 16,380 decisions checked against the independent oracle, including
  every returned certificate. Tests also break branches, anchors and tables,
  exhaust the node budget and supply inconsistent input.

Two further tests cover a uniform family and independent published examples.

```sh
python -B sharp.py
python -B external.py
```

* [sharp.py](sharp.py) checks 95 decisions for the extremal family, k = 2 through 20. [Sharp.lean](../formal/Sharp.lean) proves the result for every k ≥ 2.
* [external.py](external.py) checks the first excluded prefix at each budget 1 through 5 on three public examples from the [bbchallenge Collaboration, pp. 9 and 15](https://arxiv.org/pdf/2509.12337v2). [external.json](external.json) records the first impossible move for each budget. A null entry means no failure through 4,096 moves. Five-state positive controls use the source table directly. For four states, the first failures in total vs. reserve mode are 24 vs. 17 on Marxen–Buntrock, 9 vs. 9 on the cycler, and 14 vs. 11 on the translated cycler. The monotone binary searches check a witness on the feasible side and a refutation on the infeasible side. These observations make no claim about the underlying halting problem.

## What is fixed

The head and state start at zero. Tape cells are indexed by integers.
`ones` lists all initially marked positions. Every other cell is zero.
A move such as `1L` writes 1 and moves one step left. A table row lists the
read-0 and read-1 cells in that order. A cell such as `1L3` also chooses state 3.
An undefined cell is JSON `null` and halts before any write or motion.
Tables have exactly `k` rows. Unreachable rows are allowed, so a smaller
witness can be padded to any larger budget.

| Mode | Required behavior after matching the moves |
| --- | --- |
| `total` | Every cell is defined. Any missing cells of a table already matching the moves can be filled freely. |
| `reserve` | At least one cell is undefined. It may never be reached. |
| `halt` | The very next read must select an undefined cell. |

The initial tape and the moves determine every read by induction. Optional
`reads` must match these bits exactly. In `halt` mode it includes one additional
bit for the halted read. A short source run, a short supplied read string and
an inconsistent tape all raise errors. The successor after the last ordinary
move is free unless a halted read is included.

```python
from dataclasses import asdict
from fixed import Trace, decide, sample
from verify import check

t = Trace("1R0L", ones=(0,), reads="10")
result = decide(t, 1, "total")
check(asdict(t), 1, "total", result)

erase = [["0L1", "1R0"], [None, "0L1"]]
t = sample(erase, 9, [0, 1, 2, 3], halt=True)
for k in (1, 2):
    result = decide(t, k, "halt")
    check(asdict(t), k, "halt", result)
    print(k, result["status"])
```

`SAT` gives a concrete table. `UNSAT` gives an exhaustive finite refutation.
A node budget or Python recursion limit can produce `UNKNOWN`, which the checker
rejects as evidence. Search may grow exponentially. The example runner sets
`max_nodes=5000` per decision and fails if a verdict is missing. No external SAT
backend or proof assistant is required.

## Reference result

| Prefix in moves | States | Mode | Checked outcome |
| ---: | ---: | --- | --- |
| 1,025 | 16 | total | UNSAT |
| 1,025 | 17 | reserve | SAT, 33 visited cells |
| 1,026 | 17 | reserve | UNSAT, 44 search nodes |
| 1,541 | 17 | total | SAT, 34 visited cells |
| 1,541 | 18 | reserve | SAT, 35 visited cells |

Both 1,541-move witnesses visit every row. A shorter prefix of a witness is
also a witness in total or reserve mode. Any longer successful run would
include every forbidden shorter prefix. Completing undefined cells preserves
a moving prefix. Consequently the minimum is 17 in both modes at 1,025.
Throughout 1,026 through 1,541 the minimum is 17 in total mode and 18 with
a reserved cell. The same monotonicity need not hold for a prescribed final
halt.

[reference.json](reference.json) contains the 1,541 observed write/direction
pairs derived from the public 18-state blank-tape specification attributed
to [skayla2007, revision c5627fe](https://github.com/skayla2007/goldbach-18-blank-halt/tree/c5627fe6946be89b01ee2d66e1cf713eb698d798).
The file records the SHA-256 of the frozen public statement text. The verifier
pins the SHA-256 of the ASCII move string separately. To recheck provenance
with a local copy of the exact public UTF-8 statement, run
`python -B verify.py --statement statement.txt`. This checks the byte digest,
parses the 18 rows and replays them from a blank tape. The default verification
assumes the published observation string. The distribution contains derived
observations and independently synthesized tables. It includes no upstream
source or proof files.

## Transfer beyond the reference

The small machines in [reproduce.py](reproduce.py) are specified independently.
The following are exact minima for the listed finite observations.

| Experiment | Initial tape and observation | Minimum |
| --- | --- | --- |
| Zigzag | Blank, first five moves | 2 reserve |
| Zigzag | Blank, first six moves | 2 total, 3 reserve |
| Zigzag stop | Blank, five moves followed by halt | 2 halt |
| Erase four | Four ones from cell 0, sweep right then erase left, nine moves | 2 halt |
| Alternate seven | Seven ones from cell 0, alternating writes then a turn, nine moves | 3 halt |
| Successor conflict | Blank, `0L1R0L1L1R1L` | 2 total, 3 reserve |
| Turn | `1R0L`, blank vs. one initial mark at 0 | 2 vs. 1 total |
| Turn | `1R0L`, one initial mark at 0 | 2 reserve |
| Single move | Blank, `0R` | 1 reserve, 2 halt |

The last two rows show why specifying tape contents and terminal behavior
matters. A one-state table can repeat `0R` on blank tape and leave read 1
undefined forever.

The successor-conflict example shows the limit of counting pairwise
incompatibilities. Its reads are `000101`. At most two direct representatives
are needed in column 0 and one in column 1. Suppose two states suffice with
a hole. Zero-based times 0 and 2 must use the same state since times 1 and 4
use the other read-0 action. Determinism then forces times 1 and 3 to agree,
and times 2 and 5 to agree. Thus times 3 and 5 occupy different read-1 cells,
filling the table. The direct count alone misses this contradiction.

## How the finite proof works

1. Give each observation time a latent state. If equal states see the same bit,
   their actions must match and their known successors must be equal. Close
   these equalities transitively. A disagreement refutes the current branch.
2. Two folded states are incompatible if a common input continuation along
   their observed edges reaches different actions. A search of the finite
   pair graph checks this sufficient test. Failure to detect a conflict leaves
   the candidate open. The solver's initial trie depth of 20 only affects which
   anchors it tries. The checker verifies every pair in each supplied clique.
3. A column anchor denotes a distinct state that used that column for a move.
   A budget of `k` with a hole must fit capacities `(k-1,k)` or `(k,k-1)`.
   The proof includes both cases. Each column saturated at capacity must cover
   every use of that column. A set of `k` distinct states covers every time,
   including times observed only in the other column. A singleton remaining
   choice forces equality. No choice refutes the branch.
4. A split specifies a time and column. It covers all still compatible anchor
   indices and a fresh distinct anchor when capacity permits. Column 2 means
   the set of all states and bounds the number of rows even if neither read
   column is saturated. A branch either merges distinct classes or consumes
   finite anchor capacity. Each empty leaf must produce an actual contradiction
   after closure. The checker recomputes the required children and refuses
   missing cases. It uses connected components and repeated scans independently
   of the solver's union operations.
5. A consistent folded graph fitting the capacities gives a table by assigning
   row numbers, choosing any missing final successor and filling unused cells
   according to the mode. Direct replay checks this sufficient witness.

These are executable finite certificates. Their trusted base includes the
checker and the specified observations. The small exhaustive comparison tests
the implementation and does not establish correctness for arbitrary programs.
