# Methods and evidence

## Reproduction map · 复现入口

| Evidence | Owner and entry point |
| --- | --- |
| Theorems and axiom audit | [Lean](formal/README.md), 4.36.0 with nine locked packages |
| Python replays and local exclusions | `python -B verify.py --full` in the research root |
| Counter experiments | [gml/transfer.py](gml/transfer.py), used by `python -B -m gml ablation` |
| Optional bounded CPU/GPU comparison | [accelerator/compare.py](accelerator/README.md), 84,120 probes |
| Fixed traces and certificate trees | [Turing Trace Minimizer 1.0.0](https://github.com/Lucifer-St/turing-trace-minimizer/releases/tag/v1.0.0), `python -B check.py` there |
| Interactive replay | [Turing Machine Playground 1.0.0](https://github.com/Lucifer-St/turing-machine-playground/releases/tag/v1.0.0), `node tests/engine.cjs` there |

`gml/transfer.py` implements checkpoint experiments. The finite trace solver has its own independent implementation. The simulator vendors a digest-checked snapshot from the original release. Neither tool is imported by the research checks.

研究仓保留数学证明、数对回放、消融和可选 GPU 对照。固定轨迹证书和浏览器引擎各在自己的版本内复验。机器表与 115 段检查点由这里的 Python 复算核对，展品按原版文件哈希锁定。完整命令见[迁移指南](MIGRATION.md)。

## Reading a transition

In [machines.json](data/machines.json), rows A, B, … are separated by underscores. Each row holds the read-0 then read-1 triple. For example, 0RC writes zero, moves right and enters C. A missing triple (---) halts without writing or moving. The initial head is at zero. Positions extend in both directions. A count measures completed moves.

* **asc19** starts in A on a blank tape. To test a pair directly, start in L on two blocks of p + 1 and q + 1 ones separated by a single zero. L scans the leftmost one. A return to the specified target is a positive-time visit up to translation. It need not be the first visit to any pair.
* **pivot18** uses that same pair encoding. The frozen pivot defaults at Q0, C0, L0 are 0LA, 0LO, 1LC. The Lean exclusion quantifies over all three actions, including the defaults. The remaining 33 cells include B0 halting. The local proof does not depend on boot.
* **warm17** starts on a prewritten pair. Its right block uses q ones. Checkpoints for this regression use L at absolute head zero. The 115 records in warm.json are [start move, p, q, end move, kind]. PP means two primes, LC a composite left summand, RC a prime left and composite right. The simulator checks the expected visit, without claiming there is no other transient interpretation.

## Independent checks

[verify.py](verify.py) reads the literal Lean table definitions and compares the 19-state table and all fixed entries in the 18-state family. Python regression tests compare an integer-halves tape to an absolute set of marked positions, and check that forward and inverse steps agree. The portable verifier refuses disabled assertions. Run without Python optimization.

The full positive regression is the grid 1 ≤ p ≤ 25, 2 ≤ q ≤ 25 plus 14 explicit stress pairs in [replay.py](gml/replay.py). On 39,381 entries into I it checks a divisor-test invariant. With local block origin zero and head k + 1, the missing cells are k and d through t − 1, with k = (t − d − 1) mod d. This covers finite traces. The induction is in [LC18TriProof.lean](formal/LC18TriProof.lean).

## Local certificates

The two arrays in [pivot-cuts.json](data/pivot-cuts.json) contain 683 forward witnesses and 59 closed predecessor sets. A moving action is 4 times its zero-based destination plus twice the right flag plus the written bit. In this data, −1 means halt and −2 is a wildcard that a forward trace may not read. In the Lean case split, halt is indexed by 72.

A forward record starts with three action choices (Q0, C0, L0), a search cost ignored by the checker, kind, source pair and time. The remaining fields describe an earlier time for repeat, a projected window for ray, or the second run for meet and chain. A reverse record lists p, q, a set of packed configurations and three lists of allowed actions. The packed tape uses nearest bits first, with the scanned cell in the right half. The audit verifies every allowed predecessor and checks coverage using an array of 73³ flags. These data can be independently replayed without trusting the search. The Lean proof uses embedded terms and is independent of the JSON file at verification time.

## Counter ablation

The law is C(n) →⁺ C(n + 1) for every n ≥ 1. Each encoding is injective and each start state is A. Division into two half-tapes uses the same ordering as the ablation code.

| Task | Left half | Head and right half | Population |
| --- | ---: | ---: | --- |
| Unary | 0 | 2ⁿ − 1 | all 9⁴ two-state tables |
| Binary | 1 | n | the same tables under another specification |
| Wings | 2ⁿ − 1 | 2(2ⁿ − 1) | radius two about six states |

The last population has 1 + 12 × 24 + 66 × 24² = 38,305 members. Tables are labelled. The two all-table rows overlap completely. Never add them as disjoint machine counts.

For each of three horizons we reuse seven prefixes (C(1) through C(7)). Each run records configurations at times zero through the cap and inspects the outgoing action there for a halt. An exact repeat or halt rules out the infinite chain. Inverse search only rejects on a completed predecessor set of size at most 24. A half-tape drift is used only if a translated phase recurs without crossing the checked boundary and the target cannot match any future phase. Reaching a later sampled checkpoint before the missing immediate one would force a repeated configuration.

The weak baseline uses halt/repeat and inverse closure. In [ablation.json](data/ablation.json), basic, reverse_only, delay_only, both and unknown partition each population. The last two groups delay_only and unknown together are the weak survivors. Among those, drift_or_skip removes additional tables. Of the rest, delay_extra fails the time-offset test and remaining is unresolved. The strong baseline leaves delay_extra + remaining before adding the test. Time budgets, neighbourhoods and examples are design choices, with no random-sampling claim. The Lean theorem certifies the timing principle. The ablation figures come from Python.

## Limits of the trace solver

[transfer](https://github.com/Lucifer-St/turing-trace-minimizer/blob/v1.0.0/transfer/README.md) treats a concrete start tape, a moving word and an optional final halt observation. Prefix incompressibility does not rule out different algorithms. The instance checker is Python and is outside the Lean trusted base. The construction in Sharp.lean is a separate general theorem. The solver may return UNKNOWN when limited. It never interprets that as exclusion.


## Reading the report

[English](report/Goldbach-Machine-Lab.html) and [中文版](report/Goldbach-Machine-Lab-ZH.html) include nine references. For the publisher link in reference 6, see also [Biermann (1972), DOI metadata](https://api.crossref.org/works/10.1016/0004-3702%2872%2990048-3). This identifier belongs to that earlier article.
