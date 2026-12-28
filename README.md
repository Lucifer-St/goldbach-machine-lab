<a href="https://lucifer-st.github.io/turing-machine-playground/?lang=en"><img src="assets/tape.svg" width="100%" alt="Goldbach Machine Lab. A Turing machine transforms 7 + 3 into 10 + 2 in 301 moves."></a>

**[Read the report](https://lucifer-st.github.io/goldbach-machine-lab/report/Goldbach-Machine-Lab.html)** · [PDF](report/Goldbach-Machine-Lab.pdf) · [中文说明](README.zh-CN.md) · [Run a machine](https://lucifer-st.github.io/turing-machine-playground/?lang=en) · [Version guide](MIGRATION.md)

**What would a Goldbach counterexample look like on a tape?** We prove in Lean that one concrete 19-state machine halts exactly when a counterexample exists. If it halts, it prints the least one. Whether it halts remains open.

A separate 17-state candidate makes **11,508,491 moves** before it wrongly stops at 98. [Jump to the failure](https://lucifer-st.github.io/turing-machine-playground/?lang=en&case=halt). The decomposition 98 = 79 + 19 explains why a long run alone cannot certify a search.

## Evidence map

| Question | Result | Check it |
| --- | --- | --- |
| What happens on a blank tape? | 19 states, least output n on halt, at least 6n + 25 moves | [Goldbach19.firstOutput](formal/Goldbach19.lean#L117) |
| Can three edits repair one 18-state family? | With 33 entries fixed, all 389,017 fillings fail the pair rules | [Lean](formal/LC18PivotSeal.lean) · [742 witnesses](gml/audit.py) |
| When can two computations meet? | An injective chain of checkpoints forces a time offset | [Proof](formal/Orbit.lean) · [nine ablations](data/ablation.json) |
| When can a spare halt cell first cost a state? | Exactly 2k moves on a shortest blank-tape example, for every k ≥ 2 | [Sharp.earliest](formal/Sharp.lean#L184) · [interact](https://lucifer-st.github.io/turing-machine-playground/?lang=en#short) |
| What about a particular public trace? | With 17 states and a spare cell, 1,025 moves work and 1,026 fail | [Python certificates](https://github.com/Lucifer-St/turing-trace-minimizer/tree/v1.0.0/transfer) |

The last result concerns fixed writes and directions. It does not rule out other algorithms. The separate [18-state blank-halt construction](https://github.com/skayla2007/goldbach-18-blank-halt/tree/c5627fe6946be89b01ee2d66e1cf713eb698d798) addresses a different specification. The general 18-state pair problem remains unresolved here.

## Reproduce

From the root of [v2.0.0](https://github.com/Lucifer-St/goldbach-machine-lab/releases/tag/v2.0.0), use Python 3.10+ and the standard library.

```sh
python -B verify.py
python -B verify.py --full
python -B -m gml run asc19 --steps 43
python -B -m gml run asc19 --pair 7 3 --steps 301
```

The quick run compares both tables with Lean literals, checks all local witnesses, the manifest and core tests. The full run also replays 614 pairs, the long failure and all nine ablations. [Methods](METHODS.md) explains what each test covers.

- **Proofs.** Follow [Lean 4.36.0 and pinned Mathlib setup](formal/README.md). Run `python -B formal/verify.py --replay` for 26 modules and ten axiom checks. [CUDA](accelerator/README.md) is a separate, bounded comparison.
- **Tools.** [Turing Trace Minimizer](https://github.com/Lucifer-St/turing-trace-minimizer/releases/tag/v1.0.0) owns the solver. [Turing Machine Playground](https://github.com/Lucifer-St/turing-machine-playground/releases/tag/v1.0.0) owns the browser and self-contained offline page. Each runs independently.
- **Reports.** [English HTML](report/Goldbach-Machine-Lab.html) and [Chinese HTML](report/Goldbach-Machine-Lab-ZH.html) are editable. Print A4 without headers or run `node report/print.cjs` with Chrome, Playwright and CJK fonts.

## Citation

Lucifer-St (2026), *Goldbach Machine Lab*, [v2.0.0](https://github.com/Lucifer-St/goldbach-machine-lab/releases/tag/v2.0.0). [Citation and migration](MIGRATION.md) · [CITATION.cff](CITATION.cff) · [Original all-in-one v1.0.0](https://github.com/Lucifer-St/goldbach-machine-lab/releases/tag/v1.0.0)

[Apache-2.0](LICENSE). [NOTICE](NOTICE) records adaptations, upstream authors, machines and data. OpenAI Codex assisted research, implementation, proofs, testing and drafting. The technical report has not undergone peer review.
