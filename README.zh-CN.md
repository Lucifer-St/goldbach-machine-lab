<a href="https://lucifer-st.github.io/turing-machine-playground/?lang=zh"><img src="assets/tape.svg" width="100%" alt="哥德巴赫图灵机实验室。19 态机用 301 步从 7 + 3 走到 10 + 2。"></a>

**[中文报告](https://lucifer-st.github.io/goldbach-machine-lab/report/Goldbach-Machine-Lab-ZH.html)** · [PDF](report/Goldbach-Machine-Lab-ZH.pdf) · [English](README.md) · [在线体验](https://lucifer-st.github.io/turing-machine-playground/?lang=zh) · [版本迁移](MIGRATION.md)

# 哥德巴赫图灵机实验室

**假如哥德巴赫猜想有反例，一台小机器能找到最小的那个吗？** 我们用 Lean 证明了一张具体的 19 态转移表从空带启动后，恰在存在反例时停机，停机时写出最小反例。它究竟会不会停机，仍然未知。

另一台 17 态候选机从预写的 3 + 3 出发，跑了 **11,508,491 步**，却在 98 上误停。[回看最后一步](https://lucifer-st.github.io/turing-machine-playground/?lang=zh&case=halt)。98 = 79 + 19 就能说明错误。

## 成果与证据

| 问题 | 结论 | 复验入口 |
| --- | --- | --- |
| 从空带开始，停机会输出什么？ | 最小反例 n，运行至少 6n + 25 步 | [19 态定理](formal/Goldbach19.lean#L117) |
| 改三格能修好一组 18 态表吗？ | 固定另外 33 格，全部 389,017 种补法都不满足数对规则 | [Lean](formal/LC18PivotSeal.lean) · [742 份见证](gml/audit.py) |
| 两段运行能在何时相遇？ | 依次访问无穷多个不同检查点会强制两段的时差 | [通用定理](formal/Orbit.lean) · [九组消融](data/ablation.json) |
| 留一个停机格最早何时要多用一个状态？ | 对任意 k ≥ 2，最短空带例子恰有 2k 步 | [一般证明](formal/Sharp.lean#L184) · [动手试](https://lucifer-st.github.io/turing-machine-playground/?lang=zh#short) |
| 指定一条公开轨迹后呢？ | 17 态留格可复刻 1,025 步，到 1,026 步已不可行 | [独立程序证书](https://github.com/Lucifer-St/turing-trace-minimizer/tree/v1.0.0/transfer) |

最后一行只约束同一串写入和移动。它没有排除其他算法。[已有的 18 态空带机](https://github.com/skayla2007/goldbach-18-blank-halt/tree/c5627fe6946be89b01ee2d66e1cf713eb698d798)满足另一种要求。这里的 18 态完整数对问题仍未解决。

## 复现

在[研究包 v2.0.0](https://github.com/Lucifer-St/goldbach-machine-lab/releases/tag/v2.0.0)根目录执行，只需 Python 3.10+ 标准库。

```sh
python -B verify.py
python -B verify.py --full
python -B -m gml run asc19 --steps 43
python -B -m gml run asc19 --pair 7 3 --steps 301
```

快速检查核对文件清单、两张 Lean 表、局部证书和基础测试。完整模式还复算 614 组数对、误停全程和九组消融。详见[实验方法](METHODS.md)。

- 按 [Lean 环境说明](formal/README.md)准备依赖后，`python -B formal/verify.py --replay` 重编并回放 26 个模块，审计 10 个声明的公理。[GPU 对照](accelerator/README.md) 另行运行。
- [求解器](https://github.com/Lucifer-St/turing-trace-minimizer/blob/v1.0.0/README.zh-CN.md)和[离线交互展品](https://github.com/Lucifer-St/turing-machine-playground/blob/v1.0.0/README.zh-CN.md)分别独立运行。[原版一体包](https://github.com/Lucifer-St/goldbach-machine-lab/releases/tag/v1.0.0)保留。
- [中英文报告](report/)可直接编辑 HTML。安装 Playwright、Chrome 和中文字体后，用 `node report/print.cjs` 生成两份 PDF。

## 引用

Lucifer-St (2026), *Goldbach Machine Lab*, [v2.0.0](https://github.com/Lucifer-St/goldbach-machine-lab/releases/tag/v2.0.0)。[引用与迁移](MIGRATION.md) · [CITATION.cff](CITATION.cff) · [Apache-2.0](LICENSE)

[NOTICE](NOTICE) 列出上游作者、机器来源、数据和改编范围。OpenAI Codex 辅助研究、编程、证明、测试和撰写。技术报告未经同行评议。
