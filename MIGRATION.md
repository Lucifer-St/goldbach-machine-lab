# Releases, citations and migration · 版本与引用

Pick the component you used. Each release works from a clean checkout. The language links below open the current site. For a repeatable experiment use the tagged files or the ZIP attached to that release.

| Component | Citable version | From its own root |
| --- | --- | --- |
| Research, Lean, reports, CPU/GPU | [Lucifer-St, Goldbach Machine Lab 2.0.0](https://github.com/Lucifer-St/goldbach-machine-lab/releases/tag/v2.0.0) | `python -B verify.py --full` · [Lean setup](formal/README.md) |
| Fixed trace inference | [Lucifer-St, Turing Trace Minimizer 1.0.0](https://github.com/Lucifer-St/turing-trace-minimizer/releases/tag/v1.0.0) · [commit](https://github.com/Lucifer-St/turing-trace-minimizer/commit/558ec0ce58d2799a0d749ac1aeca5167e11ecef0) | `python -B check.py` |
| Interactive tape | [Lucifer-St, Turing Machine Playground 1.0.0](https://github.com/Lucifer-St/turing-machine-playground/releases/tag/v1.0.0) · [commit](https://github.com/Lucifer-St/turing-machine-playground/commit/191d3edef0677b94825b541a6e99fb7582547a62) | Open `index.html` · `node tests/engine.cjs` |

选择实际使用的版本引用。三仓命令都从各自根目录执行。研究包保留 `gml/transfer.py` 的计数器实验和 `accelerator/` 的有界对照。一般 2k 定理引用研究仓，1,026 步证书另引求解器和[原机器](https://github.com/skayla2007/goldbach-18-blank-halt/tree/c5627fe6946be89b01ee2d66e1cf713eb698d798)。交互画面引用展品版本。

## Technical report · 技术报告

Lucifer-St (2026-12-28). *The cost of a halt cell in small Turing machines*. Goldbach Machine Lab, technical report v2.0.0. [English PDF](https://github.com/Lucifer-St/goldbach-machine-lab/releases/download/v2.0.0/Goldbach-Machine-Lab.pdf) · [《小型图灵机的停机格与轨迹下界》](https://github.com/Lucifer-St/goldbach-machine-lab/releases/download/v2.0.0/Goldbach-Machine-Lab-ZH.pdf). The two languages are editions of one report. It has not been peer reviewed.

For software use the relevant `CITATION.cff` and include the tag, commit and asset SHA-256. No project DOI was identified for this release. Before any future archival deposit, confirm the author identifiers, metadata, license notices, version relationships and exact files. Verify the registered identifier before adding it to citation metadata. No deposit was made for this release.

中英文是同一份技术报告的两个版本。未找到项目 DOI，当前引用使用上表的版本链接和发布页校验值。将来存档前需核定署名与标识符、作品与版本关系、授权和文件清单，实际取得 DOI 后再补入引用元数据。

## Old links and commands · 旧版复现

The original [combined release](https://github.com/Lucifer-St/goldbach-machine-lab/releases/tag/v1.0.0) remains pinned at [ff0cc004](https://github.com/Lucifer-St/goldbach-machine-lab/tree/ff0cc004c1a3c33da857ff7d553312faa90d7175). Its [ZIP](https://github.com/Lucifer-St/goldbach-machine-lab/releases/download/v1.0.0/goldbach-machine-lab-v1.0.0.zip) includes the solver, exhibit, reports and original relative links.

```text
f249b5eba1e19f30f0b6a79107fd5af2c8af3c2ce8424555830dffa66478c601  goldbach-machine-lab-v1.0.0.zip
9a3d92fe718c800d1f649108d4b25f94f135d79439db3fba9bebddb4b8153a37  Goldbach-Machine-Lab-ZH.pdf
2ababcfdb9e429e256729cd3076b6cce5868bd2e3fd93c63b2253344a4a5266c  Goldbach-Machine-Lab.pdf
```

Use the extracted v1.0.0 ZIP or a new checkout for these historical commands. For the old Windows Lean driver in non-ASCII directories set `PYTHONUTF8=1` before running it.

```sh
git clone --branch v1.0.0 --depth 1 https://github.com/Lucifer-St/goldbach-machine-lab.git lab-1
cd lab-1
python -B verify.py --full
python -B transfer/verify.py
node tests/engine.cjs
python -B exhibit/build.py
```

Open `lab-1/index.html` offline. For current sources, replace the repository part of an old `transfer/` path with [the solver](https://github.com/Lucifer-St/turing-trace-minimizer/tree/v1.0.0/transfer) or an `exhibit/` path with [the playground](https://github.com/Lucifer-St/turing-machine-playground/tree/v1.0.0/exhibit). Use `v1.0.0` in place of `main` for historical source links in this repository.

原网站 [中文入口](https://lucifer-st.github.io/goldbach-machine-lab/?lang=zh) 和 [English example](https://lucifer-st.github.io/goldbach-machine-lab/?lang=en&case=halt#tape) 自动转到新展品并保留查询参数和锚点。原有 `report/` 路径继续提供两种语言的 HTML 和 PDF。旧一体包可直接离线使用。新版只需下载[独立展品 ZIP](https://github.com/Lucifer-St/turing-machine-playground/releases/download/v1.0.0/turing-machine-playground-v1.0.0.zip)即可运行交互。

Each new ZIP contains `SHA256SUMS` for its payload. The separate release checksum file covers the ZIP itself and any attached reports. To check, compare `Get-FileHash FILE -Algorithm SHA256` on Windows or `sha256sum FILE` on Linux to the value on the matching release.
