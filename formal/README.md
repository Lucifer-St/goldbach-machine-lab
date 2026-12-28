# Lean 证明与复验

**19 态机器的停机条件和输出都已证明。** 从全零带、状态 A 出发，这张具体的二符号转移表恰在存在哥德巴赫反例时停机。若停机，带上写出的就是最小反例。该等价关系没有判定哥德巴赫猜想的真伪。

**18 态结论只覆盖一次指定的改表。** 固定其余 33 格，任意改写 Q0、C0、L0 都无法满足下文的全部数对规则。这个结论没有排除其他 18 态构造。

## 如何复验

以下命令在本目录运行。工具链为 Lean 4.36.0，Mathlib 固定到 [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。其余依赖版本见 [lake-manifest.json](lake-manifest.json)。

首次使用可联网的 Lean / Lake 环境时，获取依赖并构建全部证明。

```sh
lake exe cache get
lake build
```

已有对应的本机 Lean 和预编译依赖时，可用 Python 3.9 以上版本的标准库离线重编。默认使用本目录的 `.lake/packages` 和 PATH 中的 `lean`。若工具链管理器尚未安装该版本，请用 `--lean` 直接指向已安装的 Lean 可执行文件，避免管理器尝试下载。

```sh
python verify.py --replay
python verify.py --lean /path/to/bin/lean --packages /path/to/.lake/packages -j 4 --replay
```

上面两行任选其一。`--packages` 指向包含 `mathlib`、`batteries` 等包的父目录。脚本比对带 Git 元数据的依赖提交号，缺少元数据时会报告版本未核验。与 Lake 一样，复验依赖可信的工具链和依赖缓存。脚本重新编译本项目的源码，输出在 `.build/`，并用 `--replay` 调用同一工具链的 `leanchecker`，在每个模块的导入环境中重新检查新增声明。默认串行编译，`-j` 只增加可同时编译的模块数。

完整目标为 `Audit`，应输出十项公理检查和 `OK: 26 modules`。仅复验单条分支时可加 `--target Goldbach19` 或 `--target LC18PivotSeal`，分别构建 4 个或 19 个模块，跳过联合公理检查。也可用 `--target Sharp` 或 `--target Orbit` 单独验证通用定理。[Audit.lean](Audit.lean) 用 `Lean.collectAxioms` 检查传递依赖，若出现 `propext`、`Classical.choice`、`Quot.sound` 之外的公理，构建会失败。

## 19 态表为何会找到最小反例

状态按 A = 0 到 S = 18 编号。带坐标相对读头计算，正方向向右。一次成功的转移写一位并移动一格。停机时间 `t` 是已经成功执行的转移数，此时下一步无定义。判断无定义本身不另计步。

1. [LC18TriProof.lean](LC18TriProof.lean) 的 `table` 是具体的 19 态表。文件名保留了研究时的编号。`boot43` 证明从 A 空带出发，43 步到达数对 (2, 2)。若直接从 O 空带出发则是 42 步。
2. 数对 (p, q) 在 L 状态，1 恰好位于区间 [0, p] 和 [p+2, p+q+2]。`pairs` 对所有 p, q ≥ 2 成立。两数均为素数时，经过正数步到达 (p+q, 2)，否则到达 (p−1, q+1)。左数降到 1 时，两步写出和并停机。
3. [Macro.lean](Macro.lean) 按和为 4、6、8、… 的顺序组织搜索。每个和 n 从 (n−2, 2) 开始，有一个素数分解就进入下一轮，所有分解失败才到达 (1, n−1)。
4. [Goldbach19.lean](Goldbach19.lean) 的 `sameStep`、`sameRun` 对任意状态数、任意表由 `rfl` 证明，说明两套定义中的配置、转移与计时完全一致。`Goldbach19.result` 将上述规则接到同一张表上，得到停机等价和界 n ≤ 2t + 4。`bound` 计入启动步数，得到 n + 86 ≤ 2t + 4。
5. `Goldbach19.firstOutput` 进一步证明，实际停机配置为 `output 1 n`，即状态 B，带上只有 −1 和 [1, n] 处为 1。这个 n 是满足 `Macro.bad` 的最小自然数，即最小的、至少为 4 且不能写成两个素数之和的偶数。

**更紧的时间界为 6n + 25 ≤ t。** 从 p ≥ 2 的数对出发，接下来三步的状态依次是 C、B、D。所以正时间返回 L 至少要四步。在最小反例 n 之前，有 (n−4)/2 个成功的偶数，每个至少要完成一次这样的返回。最后失败的那一轮还要从 n−2 降到 1，共 n−3 次返回。因此

```text
t ≥ 43 + 4 × (n−4)/2 + 4 × (n−3) + 2 = 6n + 25.
```

## 18 态排除的量词

[LC18PivotSealBase.lean](LC18PivotSealBase.lean) 的 `pivot` 只开放状态 Q、C、L 读到 0 的三个位置。每格有 2 种写位、2 种方向、18 种后继状态，还可以没有转移，共 73 种选择。[LC18PivotSeal.lean](LC18PivotSeal.lean) 的 `result` 量化三个独立的 `Option Move`，覆盖 73³ = 389,017 张表。

被排除的 `TMBridge.PairRules` 要求从 L 入口出发，对所有 p, q ≥ 2 都能在正数步后到达指定后继，包含奇数和。它不要求从空带启动，也没有模拟步数上限。只需满足空带停机等价的机器可能不具备这组规则。

[TMBridge.lean](TMBridge.lean) 连接整数坐标和压缩的半带表示。`LC18Bypass*` 证明拒绝条件，包括单侧重复和反向闭包。`LC18PivotSealCuts*` 与 `LC18PivotSealBoxes*` 携带有限见证，`Fold` 和 `Close*` 证明覆盖。见证已在源码中，重验无需运行原始搜索程序或读取外部数据。

## 两项通用定理

- [Sharp.lean](Sharp.lean) 的 `earliest` 证明对每个 k ≥ 2，要求多留一个停机格能使最少工作态数从 k 变为 k + 1 的最短空带轨迹恰有 2k 步。`determined` 保证同一空带和写移序列强制全部读入。留停机格允许从未访问它。Lean 不检查第 1,026 步的特定排除树，该实例见 [transfer](https://github.com/Lucifer-St/turing-trace-minimizer/blob/v1.0.0/transfer/README.md)。
- [Orbit.lean](Orbit.lean) 的 `counter` 对任意部分确定性系统和单射编码给出相邻检查点的强制时差。它要求每个检查点都能正步到达下一个。该文件只用 Std，可用相同版本的 `lean Orbit.lean` 直接验证。

## 来源与署名

- [TMKernel.lean](TMKernel.lean)、[TMBridge.lean](TMBridge.lean) 和 [LC18TriProof.lean](LC18TriProof.lean) 保留原有来源说明。参考与改编自 Google DeepMind [Cryptids](https://github.com/google-deepmind/cryptids/tree/e525a72eafd243c034206e4a1ac2220f63661518) 中的机器与证明，涉及 Teruhashisama、Gemini-neon 的协助，以及 we* (@mizopl) 的 `catalan_mersenne_16`。其中试除模块另见 [CatalanMersenne16.lean](https://github.com/google-deepmind/cryptids/blob/3666b3b8ccf577211355de4c61d7647ec47bd363/Cryptids/CatalanMersenne16.lean)。原版权声明为 Copyright (c) 2026 Google LLC，许可见项目根目录 [Apache License 2.0](../LICENSE)。
- 边界控制思路也参考了 [SESZFY 在 goldbach-proofs 讨论 #9250 中的公开回复](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20562665)。原注释中的搜索脚本、表格与草稿名称用于追溯来源，均非构建依赖。
- 本目录的 [Goldbach19.lean](Goldbach19.lean) 是连接本项目两套证明并推导最小输出与时间界的代码，与 Cryptids 中的同名文件分属不同项目。
