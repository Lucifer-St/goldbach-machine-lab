<a href="https://lucifer-st.github.io/goldbach-machine-lab/?lang=en"><img src="assets/tape.svg" width="100%" alt="Goldbach Machine Lab. A Turing machine scanning 7 + 3 reaches 10 + 2 in 301 moves."></a>

**[Run the machine ↗](https://lucifer-st.github.io/goldbach-machine-lab/?lang=en)**　·　[中文说明](README.zh-CN.md)　·　[Read the report](report/Goldbach-Machine-Lab.pdf)　·　[Download the offline kit](https://github.com/Lucifer-St/goldbach-machine-lab/releases/download/v1.0.0/goldbach-machine-lab-v1.0.0.zip)

A machine can check a million steps and still fail on the next kind of input. [Watch a 17-state candidate stop at 98](https://lucifer-st.github.io/goldbach-machine-lab/?lang=en&case=halt), even though **98 = 79 + 19**. Then try the verified 19-state search, change one instruction, or inspect the proof behind a state bound.

**When does a spare halt cell cost a state?** For every k ≥ 2, the shortest possible blank-tape example has exactly 2k moves. The [uniform Lean proof](formal/Sharp.lean) and the [finite inference tool](transfer/README.md) grew out of a search for smaller Goldbach machines.

The Goldbach conjecture remains open. This project does not solve the original 18-state pair specification. An [existing 18-state blank-tape machine](https://github.com/skayla2007/goldbach-18-blank-halt/tree/c5627fe6946be89b01ee2d66e1cf713eb698d798) answers a different question.

## Start in a minute

Open the [interactive exhibit](https://lucifer-st.github.io/goldbach-machine-lab/?lang=en) and press **Next pair**. To see why a halt cell can cost an extra state, choose **Try the 2k theorem** and drag to the last move. Offline, unzip the kit and open `index.html` with its neighboring directories intact. The simulator needs no server, network or account.

From this directory, Python 3.10+ with the standard library is sufficient for the portable checks.

```sh
python -B verify.py
python -B verify.py --full
python -B -m gml run asc19 --steps 43
python -B -m gml run asc19 --pair 7 3 --steps 301
python -B -m gml run asc19 --pair 7 3 --edit L1=--- --steps 1
```

The first command checks table identity against the Lean literals, all 742 local exclusion witnesses, the offline exhibit build, 29 inference certificates, the short extremal family, external controls and core tests. The full run also rebuilds the finite evidence in memory, including 16,380 small decisions, 614 pairs, the long replay and nine ablations. It does not call Lean or use a GPU. A source archive also checks the included SHA256SUMS.

## Evidence map

| Result | What it means | Reproduction |
| --- | --- | --- |
| [19-state search](formal/Goldbach19.lean) | From state A on blank, a halt occurs iff a counterexample exists. A halt at t writes the least such n and requires t ≥ 6n + 25. | [Lean build](formal/README.md) and `python -B -m gml positive` |
| [Local impossibility](formal/LC18PivotSeal.lean) | Fixed L and 33 cells. All 73³ fillings of Q0, C0 and L0 violate the positive-time pair rules. | Lean plus `python -B -m gml audit` |
| [Checkpoint timing](formal/Orbit.lean) | A necessary condition for deterministic systems with infinitely many distinct landmarks. | Lean plus `python -B -m gml ablation` |
| [Shortest saturation](formal/Sharp.lean) | Empty tape, no stay, a moving prefix and one unused halt. The first possible penalty at budget k is 2k. | Lean plus `python -B transfer/sharp.py` |
| [Specific trace boundary](transfer/README.md) | With a reserved cell, 17 states match 1,025 moves but cannot match 1,026. Other paths are unrestricted. | `python -B transfer/verify.py` |
| [Negative regression](data/warm.json) | A distinct, preloaded 17-state machine halts incorrectly at 89 + 9 after 11,508,491 moves. | `python -B -m gml warm` |

The last two rows are finite computer evidence. The inference solver has a separate certificate checker. The Lean theorem for arbitrary k does not certify the 1,026-move instance. See [methods and limitations](METHODS.md) for the tested populations and trust boundaries.

## Optional components

* [Lean 4.36.0](formal/README.md) with pinned Mathlib. With dependencies installed, run `python -B formal/verify.py --replay` for all 26 modules and the axiom audit. Use `cd formal` then `lake build` for a Lake build.
* Browser simulator. Run `node tests/engine.cjs` to replay 115 segments and test the 19-state controls. Edit `exhibit/`, then run `python -B exhibit/build.py` to regenerate the offline page. Never edit generated index.html directly.
* [CUDA comparison](accelerator/README.md) for the bounded controller experiment. Optional Windows/CUDA 12 environment. No GPU is needed for the proofs.
* Editable English and Chinese HTML reports in [report](report/). Open a file and print A4 without browser headers. Optional `node report/print.cjs` uses Playwright and installed Chrome to check page fit and regenerate both PDFs. CJK fonts are needed for regeneration only.

## Provenance

Apache-2.0 for this package, with upstream notices retained. See [NOTICE](NOTICE) and [LICENSE](LICENSE). External projects retain their own terms. OpenAI Codex assisted in research, code, formal proofs, testing and drafting. This is a research artifact without peer review.
