<a href="https://lucifer-st.github.io/goldbach-machine-lab/?lang=zh"><img src="assets/tape.svg" width="100%" alt="哥德巴赫图灵机实验室。纸带表示 7 + 3，机器在 301 步后到达 10 + 2。"></a>

**[在线体验 ↗](https://lucifer-st.github.io/goldbach-machine-lab/?lang=zh)**　·　[English](README.md)　·　[中文报告](report/Goldbach-Machine-Lab-ZH.pdf)　·　[下载离线包](https://github.com/Lucifer-St/goldbach-machine-lab/releases/download/v1.0.0/goldbach-machine-lab-v1.0.0.zip)

# 哥德巴赫图灵机实验室

**为什么一台机器跑了 11,508,491 步，还是会在 98 上出错？** [跳到误停现场](https://lucifer-st.github.io/goldbach-machine-lab/?lang=zh&case=halt)，看看这台 17 态机器漏掉了哪个素数对。

也可以解压离线包，双击 `index.html`。纸带模拟无需联网。右上角切换英文，底部可以操作 2k 定理。[英文报告](report/Goldbach-Machine-Lab.pdf)

## 三个值得动手试的地方

1. 在「19 态机」选择「A · 空带启动」，点「下一数对」。第 43 步到达 2 + 2，再点一次切换到这一段。启动以外的例子从预写纸带开始。红色指针显示状态，0RC 表示写 0、右移、进入 C。
2. 在「17 态失败现场」跳到 89 + 9，再跳到误停。从预写的 3 + 3 出发，机器通过 114 次更新才出错。98 = 79 + 19，已足以说明误停。切到「改一条规则」，可自由改动 19 态表的一格，观察当前输入前 16,000 步以内的结果。
3. 打开「试一试 2k 定理」，设 k = 6。从 11 步拖到 12 步，观察最后一格被占用。为什么换状态名也腾不出它？每列都在连续读取同一个符号，最后一次的动作与前面都不同。中途若重用同一状态，最后的动作就会被迫与之前某次相同。

## 有什么结论

- [19 态同表](formal/Goldbach19.lean) 从 A 空带停机，当且仅当存在哥德巴赫反例。若有，纸带写出最小反例 n，运行至少 6n + 25 步。**是否停机依然未知。**
- [18 态局部排除](formal/LC18PivotSeal.lean) 只固定入口 L 和其余 33 格，另三格全部 389,017 种补法都不满足数对规则。没有排除其他表。
- [一般定理](formal/Sharp.lean) 给出第一次可能因留停机格而多用一个状态的最短轨迹长度 2k，适用于每个 k ≥ 2。留空格并不要求最终真的停机。
- [固定前缀](transfer/README.md) 来自另一台公开机器。17 态留格时能复刻 1,025 步，第 1,026 步已不行。允许全表都有定义则至少能复刻 1,541 步。该边界由程序证书核验，替换运行路径就不受它限制。
- [通用合流时差](formal/Orbit.lean) 已有 Lean 证明。与较强的排除方法组合后，32 步时在三组人工规格上额外排除的表数依次为 1、0 和 205。效果取决于具体问题。

## 从包根目录复验

```sh
python -B verify.py
python -B verify.py --full
python -B -m gml run asc19 --steps 43
python -B -m gml run asc19 --pair 7 3 --steps 301
python -B -m gml audit
node tests/engine.cjs
```

前五条只需 Python 3.10 或更新版的标准库。最后一条用 Node.js 检查浏览器模拟器。要核验全称证明，请看 [Lean 说明](formal/README.md)。[GPU 对照](accelerator/README.md) 单独运行，主项目不依赖它。原题没有解出，报告未经同行评议。来源见 [NOTICE](NOTICE)，复现实验定义见 [METHODS.md](METHODS.md)。
