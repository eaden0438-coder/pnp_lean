# 思路介绍：严格 Clay 规则之下的 P 与 NP

作者：Eaden Xu，独立研究者。

本文是对本仓库中的论文与 Lean 4 形式化的简短介绍，内容取自论文本身（摘要、§0、主定理 `chainO` 的陈述，以及 §15）。

## 本仓库的内容

| 路径 | 内容 |
|---|---|
| `README.md` | Lean 4 形式化的说明、主定理、目录结构、构建与核验 |
| `paper/P_C_NP_en.pdf`、`paper/P_C_NP_en.md`、`paper/P_C_NP_en.tex` | 论文英文版 |
| `paper/P_C_NP_zh.md`、`paper/P_C_NP_zh.docx` | 论文中文版 |
| `OVERVIEW.md`、`OVERVIEW_zh.md` | 本介绍的英文版与中文版 |

Lean 代码是提交 `6e59531`（本分支的根提交）；论文与这两份思路介绍是在它之上的一个提交中加入的。论文引用的是提交 `6e59531`（论文中写作仓库 `pnp_lean` 的分支 `public`），这个提交就是本仓库 `main` 的根提交，因此论文里引用的 Lean 位置都可以在 `6e59531` 上核对。

## 结果

论文提出并讨论一个关于 Clay 千年问题「P 与 NP」的形式化结果，供读者检验。证明系统取 Peano 算术 \(\mathsf{PA}\)（Foundation 库，LK 演算，切消形），唯一的前提是 \(\mathsf{PA}\) 一致。官方问题用句子 \(\sigma_{\mathrm{SAT}}\) 表达。Lean 定理 `step1_official` 表明它就是官方的 P 与 NP 命题，`neg_sigma_SAT_models` 表明 \(\sim\sigma_{\mathrm{SAT}}\) 就是官方命题的否定。

「在严格 Clay 规则 1.1–1.3 之下的推导」写成 Lean 定义 `ClayDerivesRuleM`。在这一意义下，论文的主定理是 Lean 定理 `chainO`（`Audit/NeverEmptyEnds.lean:79`）：

$$
\mathrm{Consistent}(\mathsf{PA})\;\longrightarrow\;\neg\,\mathrm{ClayDerivesRuleM}(\sigma_{\mathrm{SAT}})\;\wedge\;\neg\,\mathrm{ClayDerivesRuleM}(\sim\sigma_{\mathrm{SAT}}),
$$

在同一个谓词下，\(\top\) 可以推出（`verumM`，`Audit/RulesM.lean:1171`）；`chainT`（`Audit/NeverEmptyBridge.lean:60`）把两端的结论与 `verumM` 写在同一条定理里。

这是一条已证明的正面定理：只用 \(\mathsf{PA}\) 一致（前提 `hCon`），在严格的 Clay 环境里，官方 P 与 NP 命题的两端（\(P=NP\) 与 \(P\neq NP\)）都不可推导，而 \(\top\) 可以推出。`chainO` 的每一端都经由「必须完成的任务一直不空」推出，最后一步用的是第 0 轮的非空任务（§7.2）。

**「不可推导」说的是什么。** 论文说两端都不可推导：在 \(\mathsf{PA}\) 一致的前提下，不存在一条按规则 1.1–1.3 写下、结论是 \(P=NP\) 的推导，也不存在一条结论是 \(P\neq NP\) 的推导，而 \(\top\) 可以推出。「不可推导」不是说哪一端为假，也不是说「暂时还没找到推导」，而是说这样的推导不存在，这一点已经证明（§15.0）。

**这一结果不是什么。** 这一结果是证明论的。它不是「\(\mathsf{PA}\) 推不出 \(\sigma_{\mathrm{SAT}}\)」，不是 \(P\neq NP\)，也不是 \(P=NP\)，更不是对任何机器的下界。

**规则。** 规则 1.1–1.3 是 Cook 为 Clay 问题写的官方描述中的定义：1.1 是机器，1.2 是计算与步数，1.3 是最坏情形运行时间与多项式时间。论文不把它们当作前提，它们是 Lean 定义的内容（§0）。

## 独立章节（§15）

§15 是独立的一章。它不从主线的 Lean 定理出发，而从数本身出发：自然数没有最大的一个，一个巨大的自然数仍然是自然数；一个规律在已经算到的范围内一直成立，不等于它在尚未算到的地方也成立；一个有限的符号可以写下一个无限的对象，但写下不等于把计算做完。从这三点出发，这一章用四个视角看同一件事，即官方问题的两端在严格 Clay 规则之下为什么都不可推导：夸加在数学中的体现、超大极限 \(n\ge N\) 的合法性、哥德尔不完备，以及巴塞尔问题（把无限放进一个有限的符号）。这一章的推理在数字中成立，每一步都可以在自然数里直接核对。

这一章不用作主定理的前提，主定理（§7，`chainO`）的陈述与证明不因这一章而改变；反过来，这一章的推理也不依赖主线的 Lean 定理，两者各自成立，指向同一个结论。

## 构建与核验

工具链固定在 `lean-toolchain`（`leanprover/lean4:v4.37.0-rc1`），依赖固定在 `lake-manifest.json`。

构建：

```
lake build Audit.Challenge Audit.Solution
```

主定理所用的公理：

```
lake env lean CheckAxioms.lean
```

`chainO`、`verumM`、`chainT`、`chainK`、`chainJ`、`race_official`、`settlesAt_official`、`taskCells_official`、`firstSteps_official`、`shortcut_task_as_m_grows` 中的每一个，都只依赖 `propext`、`Classical.choice`、`Quot.sound`。

comparator（比较 `Audit/Challenge.lean` 与 `Audit/Solution.lean` 的陈述、允许的公理、独立内核检查）：

```
lake comparator --paranoid --json
```

详见 `README.md` 与论文 §12。

## 许可

Lean 代码采用 Apache License 2.0（见 `LICENSE`）。
