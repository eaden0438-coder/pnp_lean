# P 与 NP：在严格 Clay 规则之下讨论两端的可推导性

Eaden Xu

---

## 摘要

本文提出并讨论一个关于 Clay 千年问题「P 与 NP」的形式化结果，供读者检验。证明系统取 Peano 算术 \(\mathsf{PA}\)（Foundation 库，LK 演算，切消形），唯一的前提是 \(\mathsf{PA}\) 一致。官方问题用句子 \(\sigma_{\mathrm{SAT}}\) 表达。Lean 定理 `step1_official` 表明它就是官方的 P 与 NP 命题，`neg_sigma_SAT_models` 表明 \(\sim\sigma_{\mathrm{SAT}}\) 就是官方命题的否定。

我们把「在严格 Clay 规则 1.1–1.3 之下的推导」写成 Lean 定义 `ClayDerivesRuleM`。在这一意义下，本文的主定理是 Lean 定理 `chainO`（`Audit/NeverEmptyEnds.lean:79`）：

$$
\mathrm{Consistent}(\mathsf{PA})\;\longrightarrow\;\neg\,\mathrm{ClayDerivesRuleM}(\sigma_{\mathrm{SAT}})\;\wedge\;\neg\,\mathrm{ClayDerivesRuleM}(\sim\sigma_{\mathrm{SAT}}),
$$

在同一个谓词下，\(\top\) 可以推出（`verumM`，`Audit/RulesM.lean:1171`）；`chainT`（`Audit/NeverEmptyBridge.lean:60`）把两端的结论与 `verumM` 写在同一条定理里。

**这是一条已证明的正面定理：只用 \(\mathsf{PA}\) 一致，在严格的 Clay 环境里，官方 P 与 NP 命题的两端都不可推导（「不可推导」指：在 \(\mathsf{PA}\) 一致的前提下，不存在一条按规则 1.1–1.3 写下、结论是这一端的推导，即 `ClayDerivesRuleM` 推不出它；`ClayDerivesRuleM` 的各个分量都有定理逐项与官方对象匹配，如 `step1_official`、`clayStepsRuleM_official`、`settlesAt_official`，见 §7.5、§11；`settlesAt_official` 等三条只针对 `envOfSat`；这些定理在 Lean 里把各分量匹配到官方对象（Millennium 与 cslib 的定义），而这些定义与 Clay 原文之间的对应，是逐条对照原文核对的，不是定理，见本文摘要末段、§7.10 D 与 §11），而 \(\top\) 可以推出。** 我们是发现两端真的到不了。`chainO` 的每一端都经由「必须完成的任务一直不空」推出，最后一步用的是第 0 轮的非空任务（§7.2）。较早的一条路线 `chainM`（`RulesM.lean:1161`）给出同样的陈述，仍然保留；`chainO` 不经过它。

论证的主线如下，每一步都对应一条 Lean 定理：

1. 官方问题就是 \(\sigma_{\mathrm{SAT}}\)。它的前缀形状 \(\exists e\,\exists k\,\forall x\,\exists t\,(\mathrm{PolyBound}\wedge(\mathrm{AcceptsWithin}\leftrightarrow\mathrm{Sat}))\) 的分解是唯一的，推导步所带的数据就从这个分解读出。
2. 按规则 1.1，每个候选是 \(m+1\) 格：它自己的 \(m\) 格，加 1 格判定。任务格数定义为所有判定集上 \((m+1)\cdot|R|\) 的最小值，等于 \((m+1)\cdot\mathrm{settleCard}\)。
3. 拟合这个任务的过程本身也是计算（规则 1.2），一步一格（规则 1.1），步数与 \(n^k+k\) 比较（规则 1.3）。在 Cook 的官方图灵机定义下，写出 \(C\) 格的计算恰好需要 \(C\) 步。这一点不带任何关于机器运行的前提。
4. 由 \(\sigma_{\mathrm{SAT}}\) 读出的环境只有投影。它的最小判定集唯一，就是全体 \(\{0,1\}^m\)，所以任务格数是 \((m+1)\cdot 2^m\)。这是 Lean 中的计数。
5. 两类受规则约束的步，都在机器带着一个固定的 \(k\) 上评估（Clay 1.3 的 \(\exists k\)）。输入长度 \(n\) 有上界时，\(k\) 定一次，3-SAT 的计数就装进 \(n^k+k\)。3-SAT 的循环与两端到不了，发生在不同变量的个数 \(m\) 增长的时候（\(n\) 至多是 \(m\) 的多项式）：在每一个固定的 \(k\) 下都有数据使损耗不为零。\(n\) 单独变大不够，因为 \(n\) 可以靠重复同一个子句变大，而 \(m\) 不变。每一轮读到的是同一个任务，所以没有最后一轮。
6. 两端都不可推导，\(\top\) 推得出。这不是对所有环境一刀切：2-SAT、Schaefer 的六类以及完整的 0-valid、1-valid 类在某个固定的 \(k\) 下就装进 \(n^k+k\)；3-SAT 在 \(n\) 小、或输入长度有上界时也装得进去；只有不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式）时，3-SAT 的两端才到不了；NAE 的最小判定集同样是指数大小。逐环境的对比表见 §1.1（细节见 §6.2、§6.5、§9）。设任意机器或判定器拟合 3-SAT（前提）时每一轮相同、不空的任务，见 §7.9（`chainK`、`chainJ`）。
7. 主链里用到的计数与窗口，都有定理逐项与官方定义匹配：每个候选的 \(m+1\) 格就是 cslib 自己编码的长度（`candTotalCells_official`），窗口子句就是规则 1.3 的 \(\exists k\)（`clauses_official`），用官方对象写下的 3-SAT 计数窗口要求在任何 \(k\) 上都不成立（`official_window_none`）等（§7.5）。`SettlesAt`、`taskCells`、`firstSteps` 这三个定义也各有对应定理（`settlesAt_official`、`taskCells_official`、`firstSteps_official`），它们只针对 3-SAT 的环境 `envOfSat`，不是对一般环境的陈述（§7.5、§11）。
8. \(k\) 与 \(n\) 的往返是侧面印证，\(k\) 与 \(n\) 在规则 1.3 中等权，主链不依靠它：随着 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式），对每个 \(k\) 都有 cslib 的 CNF 公式使计数越过 \(n^k+k\)，对那个公式又有更大的 \(k'\) 盖住它，对 \(k'\) 又有新的公式越过它（`race_official`）。它只用官方对应的对象，用 0 次排中律（§7.7）。
9. 往返只排除 \(\neq\) 端；\(=\) 端不能被完全排除，因为 \(k\) 固定不动时，可能有一条我们不知道的捷径过来压缩。排中律的排除法在这里会直接给出 \(P=NP\)；本文不采用这样的逻辑，我们的证明也从不走这一步（§7.8）。
10. 在 \(\sigma_{\mathrm{SAT}}\) 的每个切消证明里，交下步的 \(k\) 项与机器项都定在 \(\forall x\) 之前，并与官方的（机器，\(k\)）对上；按 §7.10 D 的对照，只依赖这些事先定下的数据的候选集与 `SettlesAt` 等价（在 3-SAT 里是全体；定理见本段末）；任何定下每个实例的逐实例选择，在每个可满足的实例上都含一个解，所以随实例变化的那一部分落在目标自己的任务里（`deliveryStep_k_fixed`、`deliveryStep_machine_k_fixed`、`deliveryStep_official_k`、`deliveryStep_data_length_free`、`deliveryStep_shared_iff_settlesAt`、`selection_is_task` 等，§7.10）。这一块里有一处形式化层的对照（把「候选集」直接对照到官方的存在见证（机器，\(k\)）），它不是定理，只写在 §7.10 D；`SettlesAt` 在其他各处出现时，指的都是这同一个对照。按候选求和的编码长度：定宽拼接时精确等于任务格数，换用 cslib 的列表编码只差不超过 5 倍的常数，量级不变（§7.7、§11）。这些新定理不断言任何一端；`chainO` 的陈述与证明没有改动，它用到的 `SettlesAt` 的定义（`RulesM.lean:312`）本身不含机器与 \(k\)；它与上面这个对照（见 §7.10 D）的联系是：按这个对照，只依赖在 \(\forall x\) 之前定下的值的候选集，与 `SettlesAt` 等价（`shared_iff_settlesAt`，`DeriveShared.lean:48`；在交下步上取 \(k\) 项的值，`deliveryStep_shared_iff_settlesAt`，`:64`）。

另有一条方向性的定理，不带前提：到达目标，就是完成了从 \(\sigma_{\mathrm{SAT}}\) 读出的任务（`reach_target_done`，反方向 `shapeTaskDone_iff`）。它只说终点是什么，不说能不能到达。

这一结果是证明论的。它不是「\(\mathsf{PA}\) 推不出 \(\sigma_{\mathrm{SAT}}\)」，不是 \(P\neq NP\)，也不是 \(P=NP\)，更不是对任何机器的下界。除每个形式化都有的那一层（Lean 定义是否就是原文的意思，要由人对照原文确认；本文在这一层里明写两处对照：「写法一」，以及把「候选集」直接对照到官方的存在见证（机器，\(k\)），§7.10 D）之外，定义里只有官方规则 1.1–1.3 和 \(\mathsf{PA}\)；每个分量都有定理逐项与官方定义或标准对象匹配（§11；`SettlesAt`、`taskCells`、`firstSteps` 的对应定理只针对 3-SAT 的环境 `envOfSat`）。**「证明通过内核」与「没有人为定义」是两件事，本文分开报告。** 前者：全部 Lean 陈述经 `lake comparator --paranoid` 比对，只用三个标准公理，由 6 个独立内核核验。本文对应分支 `main` 的根提交 `6e59531`：1365 个定理名，lean4lean 检查 32347 条声明，con-leche 与 con-ron 各接受 32350 条（§12.1）。后者：\(k\) 与 \(n\) 的往返定理（§7.7）没有新定义，所用的 `varC`、cslib 的 `encCNF` 都有官方对应；整个形式化是否没有人为定义，要以定义的选择是否都已写成定理为准（§11）。排中律也分开报告：我们自己脚本里被到达的显式经典步骤，与继承自 Mathlib 和 cslib 的公理分开列出（§12.3）。我们认为这一结果值得讨论，也欢迎读者按 §12 的方法自行复核。

---

## 0. 读法

**版本与代码。** 本文依据分支 `main` 的根提交 `6e59531`（仓库 `pnp_lean`，https://github.com/eaden0438-coder/pnp_lean）。下文所引的 Lean 位置，都按这个提交写，每一处都已与该提交的文件逐行对照（脚本核对）。

**阅读顺序。** §1.1 是所有环境的对比表，建议先读，再读正文；§1–§6 是定义与计数；§7 是结果本身：§7.1–§7.3 是主链 `chainO`，§7.4 是写法一与写法二，§7.5 是与官方对象的对应，§7.6–§7.7 是规则 1.3 的计数与 \(k\)、\(n\) 往返（侧面印证），§7.8 是两端的不对称与排中律，§7.9 是设任意机器或判定器拟合 3-SAT（前提）时每一轮相同、不空的任务（`chainK`、`chainJ`，以及把 `chainK` 与 \(m\) 增长合成一条的 `shortcut_task_as_m_grows`），§7.10 是交下步里在「对所有输入」之前固定的数据与逐实例的选择（其中有一处形式化层的对照，单独写明）。主链不依靠 §7.6–§7.10。§15 是独立的一章，从数的范围、有限符号与规则的要求出发，用九个视角看两端为什么都不可推导；它的推理在数字中成立，不用作主定理的前提，主定理的陈述与证明不因它而改变。

旧的一套规则（`FitRule`、`ClayStepsRule`、`ClayDerivesRule`、`readCount`、`roundLen`、`SecondCompressionTaskR` 等）已整体移入 `archive-detours/` 归档，不再参与构建。正文只写现行的一套规则（`Audit/RulesM.lean`）；被归档的早期构造见附录 A。

**句子的类型。**

- 标出 Lean 定理的，是已经在 Lean 中证明、并经 §12 所述核验的结论；
- 标「分析」的，是帮助理解的文字，不作为已证结论，也不代替任何 Lean 定理。

**关于 \(n\)（全文一致）。** 每一个 \(n\)，不论多大，都是一个具体的数（本文称为白盒 \(n\)）。目标要求所有 \(n\) 同时成立，而 \(n\) 没有最大的一个。无界的是 \(n\) 的取值范围，不是 \(n\) 的可见性。在 \(\mathsf{PA}\) 证明的某一步里，目标中的 \(\forall x\) 尚未代入具体的数，这是证明的书写形式，不表示 \(n\) 不可知。另外，3-SAT 的循环与两端到不了，不看 \(n\) 本身大不大，而看不同变量的个数 \(m\) 增长不增长（\(n\) 至多是 \(m\) 的多项式），见 §6.5。

**关于 \(k\) 与 \(n^k+k\)。** \(k\) 按 Clay 1.3 对每台机器只定一次，不随 \(n\) 改变。\(n^k+k\) 什么也不压缩，它只是固定的上限（`polyBound`）。

**规则就是问题本身。** 规则 1.1–1.3 是 Cook 为 Clay 问题写的官方描述 [1] 中的定义：1.1 是机器，1.2 是计算与步数，1.3 是最坏情形运行时间与多项式时间。下文不把它们当作前提，它们是 Lean 定义的内容。

---

## 1. 证明系统，与唯一的前提

我们在 Foundation 库的一阶 Peano 算术 \(\mathsf{PA}\) 中讨论，语言是算术语言 \(\mathcal{L}_{\mathrm{OR}}\)。

| 对象 | Lean | 位置 |
|---|---|---|
| \(\mathsf{PA}\)、\(\mathcal{L}_{\mathrm{OR}}\) | `𝗣𝗔`、`ℒₒᵣ` | Foundation 库（版本见 `lake-manifest.json`） |
| \(\mathsf{PA}\) 的证明 | `𝗣𝗔.Proof φ` | Foundation 库 `FirstOrder/LK/Basic.lean` |
| 切消形 | `CutFreeForm p` | `Audit/Defs.lean:1173`（基于 Foundation 的 `LK.Derivation.IsCutFree`） |
| 每个证明都有切消形 | `hauptsatzForm` | `Audit/Defs.lean:1177`（Foundation 的 `hauptsatz`） |
| 推导中的一步 | `StepOf` | `PCNPStep2/Delivery.lean:20` |

**唯一的前提。** 主定理只假设 `hCon : Entailment.Consistent 𝗣𝗔`，即 \(\mathsf{PA}\) 一致：不存在一个句子与它的否定同时可证。这是讨论 \(\mathsf{PA}\) 中可推性时的标准预设。若 \(\mathsf{PA}\) 不一致，任何句子都可证，「推得出」与「推不出」就没有区别了。

主定理的类型，由 `#check @PCNPStep2.chainO` 与 `#print axioms PCNPStep2.chainO` 打印（对应提交 `6e59531`；`#print axioms` 的结果与该提交的验证报告一致）：

```
PCNPStep2.chainO : FFL.Entailment.Consistent 𝗣𝗔 →
  ¬PCNPStep2.ClayDerivesRuleM PCNPStep2.σ_SAT ∧ ¬PCNPStep2.ClayDerivesRuleM (∼PCNPStep2.σ_SAT)
'PCNPStep2.chainO' depends on axioms: [propext, Classical.choice, Quot.sound]
```

较早的一条路线 `chainM`（§7.2）有同样的类型，同一次打印中 `#check @PCNPStep2.chainM` 给出相同的两行类型。

本文的结论只涉及 `𝗣𝗔.Proof` 及其切消推导树的结构。自然数上的含义只出现在第 2 节把 \(\sigma_{\mathrm{SAT}}\) 与官方命题对上的定理，以及 §8 中把「到达终点」写成官方函数的那几条定理里。主定理的陈述里没有这样的符号。

### 1.1 所有环境的对比：计数没有一刀切地落在所有环境上

下面把每一类环境放在同一张表里，再把它读出来。表里每一格的 Lean 定理名与位置，都取自正文里已经给出的（§4.2、§5.2、§6、§9），没有新增定理，也没有新增行号；正文里没有单列定理的，表里注明。

「在某个固定的 \(k\) 下装进 \(n^k+k\)」指 `OwnKFit`：存在一个只定一次的 \(k\)，使这一类环境的任务格数在数据族的每个数据上都不超过 \(n^k+k\)（§3.6、§9.2）。「进入第二次压缩」指 `roundStepsM` 的各轮，它们只在损耗不为零时进入（`round_entered_iff`，§5.3）。

| 环境 | 在某个固定的 \(k\) 下装进 \(n^k+k\)？ | 进入第二次压缩？ | Lean 定理与位置 |
|---|---|---|---|
| 白盒 \(n\)（任何环境里任何一个具体的数据） | 是：对每一个具体的数据，都存在某个 \(k\) 使损耗为零、规则成立。这是对单个数据说的，\(k\) 可以随这个数据取，不是对整个数据族的陈述 | 不进入 | `small_datum_done`（`RulesM.lean:961`）；`n_one_done`（`:973`）；§6.2 |
| 3-SAT，\(n\) 小的数据 | 是。\(n=1\) 时 \(m=0\)，只有 1 格，对每个 \(k\) 损耗都为零 | 不进入 | `small_datum_done`（`RulesM.lean:961`，对任何环境成立，包括 `envOfSat`）；`n_one_done`（`:973`）；§6.2 |
| Schaefer 六类之一：Horn（AND 运算） | 是：最小判定集 \(\le m+1\) | 不进入（见表后注 1） | `kept_and`（`RulesM.lean:715`）；`firstSteps_fit`（`RulesM.lean:857`）；`ownKFit_of_bound`（`:1124`）；`ownK_contrast`（`CompositeChain.lean:298`） |
| Schaefer 六类之二：对偶 Horn（OR 运算） | 是：最小判定集 \(\le m+1\) | 不进入（见表后注 1） | `kept_or`（`RulesM.lean:717`）；`ownKFit_of_bound`（`:1124`）；`ownK_contrast`（`CompositeChain.lean:298`） |
| Schaefer 六类之三：仿射 / XOR（少数运算） | 是：最小判定集 \(\le m+1\) | 不进入（见表后注 1） | `kept_min`（`RulesM.lean:719`）；`ownKFit_of_bound`（`:1124`）；`ownK_contrast`（`CompositeChain.lean:298`） |
| Schaefer 六类之四：2-SAT（多数运算） | 是：最小判定集 \(\le m+2\) | 不进入；2-SAT 一轮就完成，不需要第二次压缩（见表后注 1） | `kept_maj`（`RulesM.lean:721`）；`ownKFit_of_bound`（`:1124`）；`ownK_contrast`（`CompositeChain.lean:298`） |
| Schaefer 六类之五、六：0-valid（\(x=0\)）、1-valid（\(x=1\)） | 是：满足 `OwnKFit` | 不进入（见表后注 1） | `ownK_contrast`（`CompositeChain.lean:298`；`Challenge.lean:3391`）。这两类各自最小判定集的界没有单列的定理名；§4.2 的 `kept_classes`（`CandidateObstacle.lean:135`）统计各类环境的界 |
| 由 2-SAT 句子读出的环境 `envOf2Sat` | 是：最小判定集 \(\le m+2\) | 不进入；同 2-SAT | `envOf2Sat_kept`（`CompositeChain.lean:252`）；`envOf2Sat_eq_two`（`Wiring.lean:139`）；`ownK_contrast`（`CompositeChain.lean:298`，含 `envOf2Sat`） |
| 完整的 0-valid / 1-valid 类 | 是：最小判定集 \(=0\)，常值运算从空集给出常值候选 | 不进入（见表后注 1） | `kept_const`（`CandidateObstacle.lean:116`）；`valid_ownK`（`CandidateObstacle.lean:145`；`Challenge.lean:3514`） |
| 3-SAT，输入长度有上界（每个数据 \(n\le N\)，于是 \(m\le n\le N\)，\(m\) 也有界） | 是：\(k\) 定一次就装进去（证明中取 \(k=(N+1)\cdot 2^N\)） | 不进入（见表后注 1） | `ownKFit_envOfSat_of_bounded`（`ReadingOne.lean:59`）；`varCount_le_inputLen`（`RulesM.lean:68`）；前提不空：`bounded_family_exists`（`ReadingOne.lean:122`） |
| 3-SAT，只有 \(n\) 变大而 \(m\) 有界 | 是：反例族把同一个子句 \(x_0\) 重复 \(N\) 次，\(n\) 比任何给定的数都大，\(m\le 1\)，\(k=4\) 就使每个数据都装进去。目前只有这一个反例族，没有对「\(m\) 有任意给定的界」的一般定理 | 这一族里不进入（见表后注 1） | `n_unbounded_not_enough`（`ReadingOne.lean:136`）；§6.5 |
| 3-SAT，\(m\) 增长（\(n\) 至多是 \(m\) 的多项式） | 否：在每一个固定的 \(k\) 下，都有数据使计数 \((m+1)\cdot 2^m\) 越过 \(n^k+k\) | 进入，每一轮读到的是同一个任务，没有最后一轮 | `ownKFit_envOfSat_none_of_growing`（`ReadingOne.lean:72`）；`exsData_growing`（`ReadingOne.lean:111`）；`envOfSat_expKept`（`RulesM.lean:806`）；`threeSAT_blockedM`（`CompositeChain.lean:232`）；`no_last_round_target`（`CompositeChain.lean:329`）；`ownK_contrast` |
| NAE | 否：最小判定集是指数大小，在每一个固定的 \(k\) 下都有数据使规则不成立 | 进入（见表后注 2） | `nae_expKept`（`CompositeChain.lean:171`）；`nae_blockedM`（`CompositeChain.lean:229`）；`ownK_contrast`。没有按 \(m\) 分情况的 NAE 定理 |

表后注。

1. **「不进入第二次压缩」这一列。** 依据是：`fitRuleM_iff`（`RulesM.lean:947`）说规则成立当且仅当步数在上限之内并且损耗为零；`fitCountM_loss_zero`（`:921`）说损耗为零时不进入任何轮次。因此凡是满足 `OwnKFit` 的环境，在那个固定的 \(k\) 下不进入第二次压缩。表里各行都是按这两条定理做的读法，没有为每一行单列定理。

2. **NAE 进入第二次压缩。** `nae_blockedM` 说规则在每个固定的 \(k\) 下不成立；按 `fitRuleM_iff` 与 `lossD_eq_zero_iff`（`RulesM.lean:893`），这等于在某个数据上损耗不为零，由 `round_entered_iff`（`:909`）就进入第二次压缩。这是按已有定理做的读法，没有单列的 NAE 定理，也没有 NAE 的 `no_last_round_target` 一类的定理。

3. 表里的「装不进」说的是任务格数的算术事实，不是对任何机器的断言。表里按运算分类的是环境自己的结构，不是对捷径的要求：捷径可以是任何机器，不要求使用多态（§4.1）。

**把这张表读出来。**

- 并不是每一类环境里，任务格数都装不进固定的上限。有结构的环境，在某个固定的 \(k\) 下就把任务完成了：Horn、对偶 Horn、仿射、2-SAT，以及 0-valid、1-valid 都是这样（§9.2）；2-SAT 一轮就完成，不需要第二次压缩（§5.3）。
- 3-SAT 在 \(n\) 小的时候，第一步装得进去：每个具体的数据，都有某个 \(k\) 使第一步直接装进去（§6.2）；输入长度有上界时，\(k\) 定一次就装进去（§6.5）。
- 只有不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式）时，在每一个固定的 \(k\) 下都有数据使损耗不为零，每一轮读到的是同一个任务，没有最后一轮；3-SAT 的两端到不了，就是在这个意义上被发现的（§6.5、§7.2）。这里是发现两端到不了，没有对哪一端另加任何限制。\(n\) 单独变大不够（`n_unbounded_not_enough`）。
- NAE 与 3-SAT 一样，最小判定集是指数大小（`nae_expKept`），在每个固定的 \(k\) 下都有数据使规则不成立（`nae_blockedM`）。NAE 没有单列的按 \(m\) 分情况的定理（§6.5 末、§9.3），所以「\(n\) 小时 NAE 装得进去」这一点没有对应的单列定理；`small_datum_done` 对任何环境的任何一个具体数据成立，这是它能给出的全部。

- 这张表不是 \(P=NP\) 或 \(P\neq NP\) 的结论，不是对任何机器的下界，也不是「\(\neq\) 成立」的任何形式；它只说在严格 Clay 规则下，各类环境的计数装不装得进固定的上限（§7.3）。

---

## 2. 官方问题：\(\sigma_{\mathrm{SAT}}\) 就是官方的 P 与 NP 命题

官方问题问的是 \(P=NP\) 是否成立 [1]。官方的 Lean 陈述是 `Millennium.ClayPVersusNP`（`Millennium/PVersusNP/Millennium.lean:272`），取自 LeanMillenniumPrizeProblems 的提交 `603053dc`，每一处移植差异记在 `PORT_EDITS.md`。

我们用算术句子 \(\sigma_{\mathrm{SAT}}\) 表达这一问题，形式是 Cook 的写法：

$$
\exists e\;\exists k\;\forall x\;\exists t\;\bigl(\mathrm{PolyBound}(t,x,k)\wedge(\mathrm{AcceptsWithin}(e,x,t)\leftrightarrow\mathrm{Sat}(x))\bigr).
$$

Lean：`σ_SAT`（`PCNPStep2/SigmaSAT.lean:158`），矩阵 `σ_SAT_matrix`（`:151`），由 `polyBoundGraph`（`:65`）、`acceptsWithinFormula`（`:53`）、`satFormula`（`:61`）组成。

| 定理 | 陈述 | 证明所用 | 位置 |
|---|---|---|---|
| `step1_official` | σ_SAT 在 ℕ 上为真 ↔ `Millennium.ClayPVersusNP` | `nat_models_σ_SAT_iff` | `Challenge.lean:57`；`PCNPStep2/SigmaSATModels.lean:40` |
| `sat_P_clay` | `SAT ∈ P encCNF ↔ Millennium.ClayPVersusNP` | `SAT_mem_P_iff_ClayPVersusNP` | `Challenge.lean:60`；`PCNPStep2/ClaySentence.lean:49` |
| `sat_P_acceptsWithin` | `SAT ∈ P encCNF ↔ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x` | `SAT_mem_P_iff_exists_acceptsWithin_polyBound` | `Challenge.lean:63`；`PCNPStep2/SATMemPIff.lean:266` |
| `polyBound_official` | `polyBound (encode (encCNF φ)) k = (encCNF φ).length ^ k + k` | `polyBound_encCNF` | `Challenge.lean:66`；`PCNPStep2/MachineCodes.lean:198` |
| `satNat_official` | `SatNat (encode (encCNF φ)) ↔ φ.Satisfiable` | `SatNat_encCNF` | `Challenge.lean:69`；`MachineCodes.lean:192` |
| `satFormula_official` | `satFormula.Evalb ![x] ↔ SatNat x` | `satFormula_spec` | `Challenge.lean:72`；`PCNPStep2/SigmaSAT.lean:115` |
| `neg_sigma_SAT_models` | ∼σ_SAT 在 ℕ 上为真 ↔ `¬ Millennium.ClayPVersusNP` | `nat_models_neg_σ_SAT_iff` | `Challenge.lean:147`；`SigmaSATModels.lean:47` |

这几条连起来读：`sat_P_clay` 把官方命题连到 cslib 的「SAT 属于 P」；`sat_P_acceptsWithin` 把后者写成「存在机器编号 \(e\) 和 \(k\)，在每个输入上于 \(n^k+k\) 步内接受，当且仅当该输入可满足」；`polyBound_official`、`satNat_official` 说明其中的界和可满足性就是 Cook 原文的 \(n^k+k\) 和 cslib 的 `CNF.Satisfiable`；`satFormula_official` 说明句子里的 `satFormula` 读出的正是这一可满足性；最后 `step1_official` 把整句与官方命题等同起来。所以下文说「官方的 P 与 NP 命题」，指的就是 \(\sigma_{\mathrm{SAT}}\)；\(\sim\sigma_{\mathrm{SAT}}\) 是另一端。

**2.1 官方分量写成显式的标准 code。** 句子里的时钟图与接受图写成手工搭出的显式 code：`c_poly : Code 2`（`PCNPStep2/PinnedCode.lean:517`）与 `c_acc : Code 3`（`PCNPStep2/PinnedAcc.lean:1064`），定义中没有选择公理。`polyBoundGraph := code Pin.c_poly`，它正好是 `polyBound` 的图（`polyBoundGraph_eq`，`SigmaSAT.lean:123`）；接受公式等价于 `acceptsWithin e x t`（`acceptsWithinFormula_spec`，`SigmaSAT.lean:106`）。较早的 ε 写法与它在自然数上定义同一个关系（`polyBoundGraph_agree_eps`、`acceptsWithinGraph_agree_eps`，`SigmaSAT.lean:97, :102`）。

**2.2 \(\sigma_{\mathrm{SAT}}\) 的形状与唯一分解。** 推导步所带的数据，现在不再是从步骤的项里另行指定的，而是从 \(\sigma_{\mathrm{SAT}}\) 的语法里读出来的（`Audit/SettlingSetMinimum.lean`）。

- `PrefixShape φ P A S`（`SettlingSetMinimum.lean:76`）：\(\varphi = \exists e\,\exists k\,\forall x\,\exists t\,(P(t,x,k)\wedge(A(e,x,t)\leftrightarrow S(x)))\)，其中 \(P, A\) 是三元公式，\(S\) 是一元公式。
- `σ_SAT_shape`（`:79`）：\(\sigma_{\mathrm{SAT}}\) 具有这一形状，分量是 `(polyBoundGraph, acceptsWithinFormula, satFormula)`。
- `shape_unique`（`:81`）：分解是唯一的。证明用到构造子的单射性，以及变量代换有左逆因而是单射（`subst_inj_of_inv`）。
- `readT P x k`：\(P\) 指派的 \(t\)，即满足 \(P(t,x,k)\) 的最小 \(t\)；`readT_poly`（`:99`）：对 \(\sigma_{\mathrm{SAT}}\) 的分量，它就是 `polyBound x k`，即 \(n^k+k\)。
- `targetData_from_shape`（`:111`）：否定目标步的数据 `targetData`，就是从形状读出的数据：数据是 \(\forall x\) 的变量，\(k\) 是这一步里的 \(k\) 项，\(t\) 是 `readT P`。
- `exsData_from_shape`（`:123`）：读取 \(\sigma_{\mathrm{SAT}}\) 的步（下称交下步）的数据 `exsData`，就是从形状的步骤公式 `accessForm P A S w τ` 中读出的。

所以「任务等同于目标」不再是读法上的选择：任务的数据由 \(\sigma_{\mathrm{SAT}}\) 的唯一分解读出。

---
## 3. 严格 Clay 规则之下的推导

这一节把规则 1.1–1.3 写成对推导步骤的要求。开头的定义只含规则本身，「算完」这一条不写进去，而是在后面作为定理推出来（见 §6.1）。把它写进开头就成了循环论证，作为定理推出来才是结果。

**3.1 规则 1.1–1.3 的 Lean 对应。**

| 规则 | 内容 | Lean | 位置 |
|---|---|---|---|
| 1.1 | 机器固定，一步一格，计算单位是 1 bit | `acceptsWithin`（cslib 多带图灵机的通用机）；Cook 的 `Env.TuringMachine` | `PCNPStep2/MachineCodes.lean:169`；`PCNP/Environment.lean` |
| 1.2 | 计算是由开始格局出发的格局序列，步数是格局数减一；过程不省去 | 同上，按步数计；`Env.tM` | 同上 |
| 1.3 | 多项式时间界 \(n^k+k\)，\(k\) 对每台机器只定一次 | `polyBound x k := inputLen x ^ k + k` | `MachineCodes.lean:196`；`inputLen`：`:154` |

一步所带的数据，由输入 `xa`、指数 `kb` 和步数给出；`stepU xa kb f := polyBound (xa f) (kb f)`（`Defs.lean:199`）是规则 1.3 在数据 \(f\) 上的上限。

**3.2 每个候选 \(m+1\) 格（规则 1.1）。** 设数据 \(x\) 所写的 CNF 公式有 \(m\) 个变量（`varCount x`，`RulesM.lean:29`；对 cslib 编码的输入，`varCount_encCNF` 给出它就是公式自己的变量数，`:40`）。赋值空间是 \(\{0,1\}^m\)，其中一个元素叫一个候选。

- `candCells t`：把候选 \(t\) 写成比特串的格数，每位用 cslib 的 `encBool` 编码；`candCells_eq`（`RulesM.lean:600`）：它等于 \(m\)。
- `verdictCells x t`：判定这个候选是否满足公式的那 1 bit 判定值的格数；`verdictCells_eq_one`（`:592`）：它等于 1。
- `candTotalCells_eq`（`:608`）：一个候选是 \(m+1\) 格。
- 这一计数与 cslib 的官方编码一致：`candCells_official`、`candTotalCells_official`（`CandidateCells.lean:22, :28`）。
- 宽度 \(m\) 是最小的：任何从 \(\{0,1\}^m\) 到比特串的单射编码，都有某个码字长度不小于 \(m\)（`exists_long_code`，`SettlingSetMinimum.lean:169`，抽屉原理：长度小于 \(m\) 的串一共只有 \(2^m-1\) 个）；cslib 的 `encFintype` 每个码字长度都正好是 \(m\)，正好取到这个最小值（`encFintype_minmax`，`SettlingSetMinimum.lean:181`）。定宽的情形另有 `fixed_width_ge`、`encFintype_width_least`（`Adequacy.lean:108, :118`）。

计数只数候选自己的格和判定格，不数检查子句的步数：检查子句怎么做是机器的事，把它计进来就成了对机器的断言。

**3.3 判定集与任务格数。** 「环境的运算作用之后，还要读哪些候选」用多态闭包刻画，定义里不点名任何环境类（`RulesM.lean`）。

- `Clo Γ B`（`:282`）：从候选集 \(B\) 出发，用环境 \(\Gamma\) 的全部运算（保持 \(\Gamma\) 每一个关系的运算，包括常值运算和 0 元运算）逐坐标作用所得到的候选。`clo_iff_closure`（`Adequacy.lean:23`）：`Clo` 就是标准的多态闭包，即包含 \(B\)、并对 \(\Gamma\) 的全部运算封闭的最小集合。
- `SettlesAt Γ B`（`:312`）：\(B\) 判定目标 \(\exists x\)：在每一个由 \(\Gamma\) 的关系构成、并且有解的实例上，由 \(B\) 经 \(\Gamma\) 的运算得到的候选中有一个解。这是一条 Lean 定义，其中「\(B\) 对所有实例共用」的内容，按 §7.10 D 的对照，对应官方的存在见证；这是对照，不是定理；它有定理逐项与官方定义匹配：`settlesAt_official`、`deliveryStep_shared_iff_settlesAt`、`deliveryStep_official_k`（§7.5、§7.10）。
- `settleCard Γ m`（`:626`）：判定集大小的最小值；`taskCells Γ x`（`:631`）：所有判定集 \(R\) 上，读 \(R\) 的格数 \(\sum_{t\in R}\mathrm{candTotalCells}(x,t)\) 的最小值；第一步 `firstSteps := taskCells`（`:635`）。

由此得到的定理：

| 定理 | 内容 | 位置 |
|---|---|---|
| `firstSteps_min` | 任务格数 = 所有判定集上 \((m+1)\cdot|R|\) 的最小值 | `SettlingSetMinimum.lean:27` |
| `taskCells_eq`、`firstSteps_settle` | 任务格数 = \((m+1)\cdot\mathrm{settleCard}\) | `RulesM.lean:666`；`SettlingSetMinimum.lean:31` |
| `settleCard_eq` | `settleCard` 等于 `keptCands` 的大小 | `RulesM.lean:652` |
| `keptCands_canonical` | `keptCands` 是一个最小判定集，大小是 `settleCard`，并且是固定序 `candKey` 下的第一个 | `SettlingSetMinimum.lean:47` |
| `kept_least`、`least_settling_card` | 每个判定集都不比它小；所有最小判定集大小相同 | `Adequacy.lean:36, :41` |
| `kept_settles` | 在每个由 \(\Gamma\) 构成的实例上：有解 ⇔ 读这些候选、经 \(\Gamma\) 的运算之后得到一个解 | `RulesM.lean:682` |
| `kept_settles_cnf`、`satEnv_kept_settles` | 同一件事，在 cslib 的 CNF 上、在 \(\sigma_{\mathrm{SAT}}\) 自己的数据上 | `Wiring.lean:67, :88` |

`keptCands` 的定义里没有 `Classical.choose`：它是全部最小判定集中按固定序取的第一个（`minCover`，`RulesM.lean:384`）。这个序只给集合起一个确定的名字，所有计数只依赖 `settleCard`（依赖检查：`minCover`、`keptCands`、`leastSets`、`firstSteps`、`taskCells`、`settleCard` 的定义都不直接用 `Classical.choose`）。

**3.4 拟合过程的步数：规则 1.2、1.1、1.3，不带运行前提。** 按规则 1.2，让任务装进 \(n^k+k\) 的过程本身也是一次计算；按 1.1，一步一格；按 1.3，与 \(n^k+k\) 比较。在 Cook 的官方图灵机 `Env.TuringMachine` 上（`Audit/RunPremiseRemoved.lean`）：

- `fitSteps σ w C`（`:94`）：在输入 \(w\) 上，运行时写出比 \(w\) 多 \(C\) 格的 Env 机器中，步数 \(t_M(w)\) 的最小值。它只是任务的大小，写出这些格不等于到达终点（§8）。
- `cells_le_tM`（`CellsOnMachine.lean:58`）：规则 1.1 对每台机器成立：一次运行在输入之外写出 \(C\) 格，步数就至少是 \(C\)。
- `writerTM`、`writer_tM`（`RunPremiseRemoved.lean:24, :71`）：一台具体的 Env 机器，每步写一格，\(C\) 步后接受。
- `fitSteps_eq`（`:99`）：`fitSteps σ w C = C`。
- `loss_zero_iff_fitSteps`（`:106`）：在数据 \(x\) 和固定的 \(k\) 上，损耗为零，当且仅当第一步的拟合计算在 \(x\) 的 Cook 输入 \(w\) 上的步数不超过 \(|w|^k+k\)。输入长度一一对应：`cook_input_one_one`（`Wiring.lean:27`）。
- `ownKFit_iff_env`（`:120`）：§3.6 的 `OwnKFit` 等价于：存在只定一次的 \(k\)，使每个数据上拟合计算的步数都不超过 \(|w|^k+k\)。

这些桥接定理不带任何前提，也不说哪台机器判定了目标，所以不是机器下界，也不是 \(P\neq NP\)。曾带「运行写出了这些格」前提的两条（`loss_zero_of_run`、`no_run_fits_envOfSat`）已移入 `archive-detours/` 归档，主链不再用它们。

在 cslib 的官方单带图灵机上另有一层对照：输出比 \(\max(1,|l|)\) 多出 \(C\) 格，步数至少是 \(C\)（`cslib_cells_le_time`、`fitStepsCslib_ge`，`SettlingSetMinimum.lean:189, :201`，用的是 cslib 官方引理 `output_length_le_input_length_add_time`）。cslib 上的上界没有形式化，主链也不用它（§11 脚注 2）。

**3.5 损耗、轮次与计数（`RulesM.lean`）。**

```lean
lossAt Γ xa kb f i := roundCells Γ (xa f) i - stepU xa kb f      -- :872，第 i 轮没有放进 n^k+k 的格
lossD  Γ xa kb f   := lossAt Γ xa kb f 0                          -- :876，数据 f 上的损耗
roundStepsM Γ xa kb f i :=                                         -- :881
  if (∀ j ≤ i, lossAt Γ xa kb f j ≠ 0) then lossAt Γ xa kb f (i+1) else 0
fitCountM Γ xa kb f := (firstSteps Γ (xa f) - lossD Γ xa kb f) + ⨆ M, ∑ i < M, roundStepsM Γ xa kb f i   -- :885
FitRuleM Γ xa kb c := ∀ f, c f ≤ stepU xa kb f ∧ fitCountM Γ xa kb f ≤ stepU xa kb f                    -- :890
```

逐条读：

- 第 \(i\) 轮读 `roundCands Γ m i` 中的候选（`:616`）：第 0 轮读 `keptCands`，第 \(i+1\) 轮读第 \(i\) 轮候选经环境运算后仍要读的那些；`roundCells` 是这一轮各候选格数之和（`:622`）。
- `lossAt`：第 \(i\) 轮的格中没有放进 \(n^k+k\) 的部分；`lossD` 是第 0 轮的这一部分，即数据上的损耗。
- `roundStepsM`：此前各轮的损耗都不为零，就进入下一轮，这一轮按规则 1.1 每格一步；否则不再进入。
- `fitCountM`：放进上限的那部分第一步，加上所有进入的轮次的步数，取部分和的上确界。它是 \(\mathbb{N}\cup\{\infty\}\) 中由规则确定的一个值，不是存在量化的量。
- `FitRuleM`：在每个数据上，这一步自己的步数与 `fitCountM` 都不超过 \(n^k+k\)。

**3.6 机器带着一个固定的 \(k\)。** Clay 1.3 的 \(\exists k\)：\(k\) 只定一次，在所有数据上不变。

`OwnKFit Γ xa := ∃ k, FitRuleM Γ xa (fun _ => k) (fun f => polyBound (xa f) k)`（`RulesM.lean:1106`）。

`ClayStepsRuleM Γ p`（`:1147`）要求证明 \(p\) 中两类 \(\exists\) 步满足 `OwnKFit`：

1. 交下步：形如 `accessForm polyBoundGraph acceptsWithinFormula satFormula w τ` 的 \(\exists\) 步（`accessForm`：`Defs.lean:4178`），其中 `w 0` 是变量 `&m`，数据取 `exsData`（`Defs.lean:295`）；
2. 否定目标的步：形如 `negTargetBody w` 的 \(\exists\) 步（`Defs.lean:863`），数据取 `targetData`（`Defs.lean:868`）。

「是推导中的一步」用 `StepOf` 判定，它由 Foundation 的 LK 规则逐条构成。`clauses_official`（`Adequacy.lean:94`）：这两个子句都恰好是官方对象上的 Clay 1.3 \(\exists k\)：\(k\) 只定一次，对所有数据 \(x\)，拟合计算的步数（`fitSteps`，在 `Env.TuringMachine` 上）不超过 \(|w|^k+k\)（`polyBound`，\(w\) 是 \(x\) 的 Cook 输入）。两类步的数据都取遍全部自然数（`exsData_onto`、`targetData_onto`，`RulesM.lean:1140, :1136`；`stepData_values`，`Adequacy.lean:82`），子句只通过数据的值域依赖数据（`ownKFit_range`，`Adequacy.lean:69`）。

**评估方式。** 否定目标步与交下步（窗口那一步）都只在机器带着一个固定的 \(k\) 上评估：两类步的子句都是 `OwnKFit`（`RulesM.lean:1144–1146` 的注释记录了这一点）。子句问的是「存在一个固定的 \(k\)」，步骤里写出的 \(k\) 项本身不进入子句。

**3.7 严格 Clay 规则之下的推导。**

`ClayDerivesRuleM φ := ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRuleM envOfSat q.val`（`RulesM.lean:1157`）。

也就是：存在 \(\varphi\) 的 \(\mathsf{PA}\) 证明及其切消形，使切消形中上述两类步，在由 \(\sigma_{\mathrm{SAT}}\) 读出的环境 `envOfSat` 里，都在某个只定一次的 \(k\) 上按规则 1.1–1.3 放进 \(n^k+k\)。这个定义只列出所用的官方规则与官方对象：规则 1.1–1.3 [1]、Foundation 的 \(\mathsf{PA}\) 证明与切消形、cslib 与 Cook 的图灵机。它的范围就是 \(\mathsf{PA}\) 的切消证明：

- `clayDerivesRuleM_iff_cutFree`（`SettlingSetMinimum.lean:212`）：`ClayDerivesRuleM φ` ⇔ 存在 \(\varphi\) 的一个切消 \(\mathsf{PA}\) 证明满足 `ClayStepsRuleM envOfSat`；
- `provable_cutFree`（`:218`）：每个 \(\mathsf{PA}\) 可证的句子都有切消证明（Foundation 的 hauptsatz）；
- `clayDerivesRuleM_sound`（`:209`）：这样推出的句子都是 \(\mathsf{PA}\) 可证的。

我们不主张、也没有证明 `ClayDerivesRuleM` 与 \(\mathsf{PA}\) 可证性等价，所以本文的结果不是「\(\mathsf{PA}\) 推不出 \(\sigma_{\mathrm{SAT}}\)」。

**3.8 开头定义里没有什么。** 开头定义里没有「算完」条款，没有「最后一轮」条款，也不点名任何环境类。依赖检查表明：`FitRuleM`、`ClayStepsRuleM`、`ClayDerivesRuleM`、`firstSteps`、`lossD`、`fitCountM` 的闭包里没有 `SecondCompressionTask`、`FoldsLoss`、`AbsorbsLoss`、`NoSchaefer`、`FoldsBack`、`Millennium.ClayPVersusNP`，也没有旧规则集的任何名字（`old rule names still present: []`）。另一份依赖检查查的是 `Classical.choose` 的来源：在 `ClayDerivesRuleM` 只沿定义展开的闭包中，用到它的只有 cslib 官方机器的一步函数 `Turing.MultiTapeTM.step`，与 `keptCands` 无关。

---

## 4. 由 \(\sigma_{\mathrm{SAT}}\) 读出的环境：3-SAT 只有投影

**4.1 环境由句子读出。** 环境不是另行指定的，而是由 \(\sigma_{\mathrm{SAT}}\) 的可满足性分量读出：`envOfSat := envOfFormula satFormula`（`Defs.lean:9436`）。

| 定理 | 内容 | 位置 |
|---|---|---|
| `envOfSat_pol_iff` | `envOfSat` 的运算恰好是投影 | `Wiring.lean:101` |
| `envOfSat_between` | 3-SAT ⊆ `envOfSat` ⊆ CNF，两边都由 \(\sigma_{\mathrm{SAT}}\) 的谓词逼出 | `Wiring.lean:106` |
| `pol_threeSAT_proj` | 3-SAT 的多态只有投影 | `Defs.lean:1736` |
| `nae_pol_direct` | NAE 的多态恰是投影及其取反（直接计算，不用 Post 格） | `PolNAE.lean:59` |
| `envOf2Sat_eq_two` | 由 2-SAT 的句子读出的环境含有每一个 2-子句关系，就是 2-SAT 的环境 | `Wiring.lean:139` |

投影构造就是 3-SAT 环境本身的结构：`envOfSat` 的运算恰好是投影（`envOfSat_pol_iff`）。

多态描述的是环境的结构，即官方句子自身提供什么，不是对机器的要求。捷径可以是任何机器。链条从不要求、也不检查捷径用什么方法。

**4.2 各类环境的最小判定集。** 下表全是定理，每一类的界都由这一类自己的运算做了什么来证明（`kept_classes`，`CandidateObstacle.lean:135`；comparator 条目 `x_kept_classes`）：

| 环境 | 最小判定集的大小 | 来源 |
|---|---|---|
| Horn（AND 运算） | \(\le m+1\) | `kept_and`（`RulesM.lean:715`） |
| 对偶 Horn（OR 运算） | \(\le m+1\) | `kept_or`（`:717`） |
| 仿射（少数运算） | \(\le m+1\) | `kept_min`（`:719`） |
| 2-SAT（多数运算），含由 2-SAT 句子读出的环境 | \(\le m+2\) | `kept_maj`（`:721`）；`envOf2Sat_kept`（`CompositeChain.lean:252`） |
| 完整的 0-valid / 1-valid | \(=0\) | `kept_const`（`CandidateObstacle.lean:116`）：常值运算从空集给出常值候选，它满足每个实例 |
| 3-SAT（`envOfSat`） | 全体，\(=2^m\) | `keptCands_envOfSat`（`RulesM.lean:803`）；`settleCard_envOfSat`（`SettlingSetMinimum.lean:38`）；判定集唯一：`envOfSat_settles_unique`（`Adequacy.lean:53`） |
| NAE | \(2^m\le 2\cdot|\mathrm{kept}|+2\)，即 \(\ge 2^{m-1}-1\) | `nae_expKept`（`CompositeChain.lean:171`） |

3-SAT 一行的道理：只有投影时，闭包不产生新候选（`clo_only`，`RulesM.lean:342`）；每个候选 \(t\) 都是某个 3-SAT 实例的唯一解（`envOfSat_points`，`:785`）。所以每个候选都要读，第一步的格数是 \((m+1)\cdot 2^m\)（`firstSteps_envOfSat`，`:808`）。**这个 \((m+1)\cdot 2^m\) 是 Lean 中的计数（`firstSteps_envOfSat`，`RulesM.lean:808`）。**

NAE 一行需要说明：得到的是 \(2^{m-1}-1\) 而不是 \(2^{m-1}\)，因为这里的实例概念不带辅助变量，两个常值候选组成的集合不是任何 NAE 实例的解集。固定 \(k\) 下装不进只需要 `ExpKept`（`RulesM.lean:738`：\(2^m\le 2\cdot\mathrm{settleCard}+2\)），这个差别不影响结论。

---
## 5. 损耗与第二次压缩

这一节写损耗在 Lean 中的对应（§5.1、§5.2），第二次压缩的位置（§5.3），以及按损耗读 \(\sigma_{\mathrm{SAT}}\) 的两部分（§5.4）。

**5.1 损耗从目标来。** 损耗由目标要求的 1 bit 计算在环境中要读的格数决定，不由某条捷径的做法决定：`lossD` 只依赖数据、环境与上限，定义中没有机器；任务格数 `firstSteps` 是所有判定集上的最小值（`firstSteps_min`）。每个环境里损耗都有定义。有的环境由自己的运算把要读的候选压到很少（Horn、对偶 Horn、仿射、2-SAT、0-valid、1-valid，§4.2），损耗在某个固定的 \(k\) 下为零；3-SAT 只有投影，要读的候选是全体（`keptCands_envOfSat`），损耗在每个固定的 \(k\) 下都有数据不为零（§6.3）。进入下一轮不是另加的条件，而是同一个式子里「这一轮的损耗不为零」这一部分（`round_entered_iff`）。损耗不是 \(n\)：计数数的是 \(\{0,1\}^m\) 中要读的候选，\(n\) 小时损耗在上限之内（`n_one_done`、`small_datum_done`，§6.2）。

**5.2 Lean 中的对应。** 环境能把多少损耗装进上限，由最小判定集刻画：环境的运算能从少数候选得到其余候选，要读的候选就少；没有这样的运算，就全部要读。

| 内容 | Lean | 位置 |
|---|---|---|
| 损耗从目标来，与捷径无关 | `lossD` 只依赖数据、环境与上限，定义中没有机器；`firstSteps_min` 对所有判定集取最小值 | `RulesM.lean:876`；`SettlingSetMinimum.lean:27` |
| 别的环境由自己的结构把损耗装进上限 | 六类与 2-SAT 的最小判定集至多 \(m+2\)，在某个固定的 \(k\) 下第一步就装进去（`firstSteps_fit`、`ownKFit_of_bound`） | `RulesM.lean:857, :1124` |
| 环境的运算能否把候选合起来，与 `FoldsBack` 等价 | `spaceMerges_iff_foldsBack` | `RulesM.lean:205` |
| 3-SAT 只有投影，合不出任何东西 | `envOfSat_no_merge`；`keptCands_envOfSat` | `RulesM.lean:223, :803` |
| 数据上的损耗 | `lossD_eq_zero_iff`：损耗为零 ⇔ 任务格数不大于 \(n^k+k\)；`lossD_envOfSat`：3-SAT 中损耗是 \((m+1)\cdot 2^m-(n^k+k)\) | `RulesM.lean:893, :898` |
| 进下一轮，当且仅当损耗不为零 | `round_entered_iff`：第 1 轮进入 ⇔ 损耗不为零；`loss_requires_second`：损耗不为零时，第一步不在上限之内，进入第二次压缩，它的第 0 轮读的正是这份损耗 | `RulesM.lean:909, :984` |
| 损耗不是 \(n\) | 计数数的是 \(\{0,1\}^m\) 中要读的候选，\(m\) 是变量数，不是输入长度（`varCount_le_inputLen`） | `RulesM.lean:68` |
| \(n\) 小时损耗在上限之内 | `n_one_done`、`small_datum_done`（§6.2） | `RulesM.lean:973, :961` |

**5.3 二次压缩的位置。** Lean 中，第二次压缩就是 `roundStepsM` 的各轮：它们只在损耗不为零时进入（`round_entered_iff`），每一轮仍按规则 1.1 一步一格、按规则 1.3 计在同一个上限之内。六类与 2-SAT 在某个固定的 \(k\) 下损耗为零，不进入第二次压缩；3-SAT 的损耗在每个固定的 \(k\) 下都有数据不为零（§6.3）。

还要说明：「需要第二次压缩」不是 \(P\neq NP\) 的假设。`loss_under_clay`（`CompositeChain.lean:222`）在官方命题 `ClayPVersusNP` 成立的前提下陈述同一结论：3-SAT 的环境没有合并运算，并且在每个固定的 \(k\) 下，都有 \(m\) 要多大有多大的数据使损耗不为零。证明里没有用到这个前提。所以损耗是关于目标与环境的事实，不依赖 P 与 NP 的答案，也不是关于机器的陈述。

**5.4 按损耗读 \(\sigma_{\mathrm{SAT}}\) 的两部分。**

- \(\mathrm{PolyBound}(t,x,k)\) 是固定的上限 \(t=n^k+k\)。\(k\) 一台机器只定一次，它自己不压缩任何东西。在 Lean 中，它就是 `readT` 从形状读出的 \(t\)（`readT_poly`）。
- \(\mathrm{AcceptsWithin}(e,x,t)\leftrightarrow\mathrm{Sat}(x)\) 是 1 bit 读数要完成的目标：在上限 \(t\) 之内，对每个输入给出与可满足性一致的那 1 bit。
- 损耗是两部分之间的差：目标在环境中要读的格数（`firstSteps`），减去固定上限（`stepU`），即 `lossD`。环境的结构能装进去的部分由环境决定，剩下的部分交给下一轮。

---

## 6. 固定 \(k\)、不同变量的个数 \(m\) 增长：没有最后一轮

**6.1 「算完」是推出的定理，不在开头定义里。** 按 1.2，做成它的过程不省去，所以这个过程本身是一次计算；按 1.1，它仍是一步一格；按 1.3，它的步数也计在 \(n^k+k\) 之内。

- `fitRuleM_iff`（`RulesM.lean:947`）：规则成立，当且仅当在每个数据上，这一步自己的步数在上限之内，并且损耗为零。
- `fitCountM_loss_zero`（`:921`）：损耗为零时不进入任何轮次，计数就是第一步的格数。
- `fitCountM_top`（`:929`）：损耗不为零时，每一轮都进入，计数不是任何自然数。

**6.2 \(n\) 小的时候直接装进去。**

- `small_datum_done`（`RulesM.lean:961`）：在任何环境、任何一个具体的数据上，都存在某个 \(k\)，使损耗为零、规则成立。
- `n_one_done`（`:973`）：\(n=1\) 时 \(m=0\)，只有一个候选（空赋值，0 格）和它的 1 格判定，共 1 格；对每个 \(k\)（包括 \(k=0\)）损耗都为零，计数是自然数。

所以两端不可推导，说的不是某一个具体的数据，而是数据族里不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式）的情形（§6.5）。

**6.3 \(k\) 只定一次，数据取遍每个自然数。**

- `exists_datum_past`（`RulesM.lean:143`）：对每个固定的 \(K\) 与每个 \(M\)，都有数据 \(x\)，其变量数 \(m\ge M\)，并且 \(n^K+K<2^m\)（在具体公式 `unitCNF N` 上做的算术）。
- `fitRuleM_none`（`:1045`）、`ownKFit_none`（`:1131`）：只要最小判定集是指数大小（`ExpKept`），并且数据取遍每个自然数，就没有一个固定的 \(k\) 能使规则在所有数据上成立。3-SAT 与 NAE 都满足这两个条件（`envOfSat_expKept`，`:806`；`nae_expKept`）。
- `fitSteps_gt_envOfSat`（`RunPremiseRemoved.lean:128`）：在官方 Env 图灵机上，3-SAT 环境中，对每个固定的 \(k\)，都有数据（\(m\) 要多大有多大）使第一步任务的大小大于 \(|w|^k+k\)。

这些是关于任务格数的算术事实，不是对任何机器的断言。`exists_datum_past` 给出的数据，其变量数 \(m\) 要多大有多大。3-SAT 的两端到不了，起作用的是不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式），不是 \(k\) 的取值，也不是 \(n\) 单独变大（§6.5）：\(k\) 对每台机器只定一次，在每一个固定的 \(k\) 下结论都成立。

**6.4 每一轮读到的是同一个任务：没有最后一轮。**

- `roundCands_same`（`RulesM.lean:638`）：每一轮读的候选都与第 0 轮相同（由 `minCover_idem`，对每个环境成立）。
- `lossAt_same`（`:904`）：每一轮的损耗都等于第 0 轮的损耗。
- `rounds_same_of_among`（`:990`）：对只有投影的环境，「每一轮读到同一份损耗」与「每一轮交下同一个任务」出自同一个来源（3-SAT 是 `envOfSat_image_among`，即 `pol_threeSAT_proj`）。
- `no_last_round_target`（`CompositeChain.lean:329`）：在目标的数据和每个固定的 \(k\) 上，都有 \(m\) 要多大有多大的数据，使每一轮都进入，计数是 \(\top\)。

**6.5 同一个环境里分两种情况：输入长度有上界，与 \(m\) 增长。** 按情况分开，是对「把计数读成题目答案」那种理解的反驳（§7.4）。下面几条都在同一个环境 `envOfSat` 里陈述（`Audit/ReadingOne.lean`）。

- **输入长度有上界：\(k\) 定一次就装进去。** `ownKFit_envOfSat_of_bounded`（`ReadingOne.lean:59`）：若数据族的每个数据都有 \(n\le N\)，则 `OwnKFit envOfSat xa`，即存在一个只定一次的 \(k\)（证明中取 \(k=(N+1)\cdot 2^N\)），使 3-SAT 的计数 \((m+1)\cdot 2^m\) 在每个数据上都不超过 \(n^k+k\)。证明只用到 \(m\le n\)（`varCount_le_inputLen`，`RulesM.lean:68`）。这一前提不空：`bounded_family_exists`（`ReadingOne.lean:122`）给出一个满足 \(n\le N\) 的数据族，并且它满足 `OwnKFit`。
- **\(m\) 增长，且 \(n\) 至多是 \(m\) 的多项式：装不进去。** `ownKFit_envOfSat_none_of_growing`（`ReadingOne.lean:72`）：若有某个 \(d\)，使得对每个 \(M\) 都有数据满足 \(m\ge M\) 且 \(n\le (m+1)^d\)，则 \(\neg\)`OwnKFit envOfSat xa`，即没有一个固定的 \(k\) 能使计数在所有数据上装进 \(n^k+k\)。
- **这一前提由 `chainM` 的交付数据满足。** `exsData_growing`（`ReadingOne.lean:111`）：交下步的数据 `exsData` 满足上一条的前提，\(d=5\)；辅助定理 `unitCNF_poly`（`ReadingOne.lean:97`）：unit 子句公式 \(x_0\wedge\cdots\wedge x_{N-1}\) 满足 \(n\le (m+1)^5\)。所以「\(m\) 增长」这一情形不是空的，它正是 \(\sigma_{\mathrm{SAT}}\) 一端的证明中用到的数据（§7.2：`chainO` 的第 3 步，较早的 `chainM` 也用它）。
- **\(n\) 单独变大不够。** `n_unbounded_not_enough`（`ReadingOne.lean:136`）是一个反例：把同一个子句 \(x_0\) 重复 \(N\) 次，输入长度 \(n\) 可以大于任何给定的数，但不同的变量只有 \(x_0\) 一个，\(m\le 1\)，\(k=4\) 就使这一族的每个数据都装进 \(n^k+k\)。所以 3-SAT 的两端到不了，起作用的不是「\(n\) 单独变大」，而是「不同变量的个数 \(m\) 增长，且 \(n\) 至多是 \(m\) 的多项式」。

这就是按情况分开之后得到的反驳。若计数说的是 \(P=NP\) 本身成立与否（写法二），它对所有数据就该给出同一个是或否，而不会随数据分成两种局面：输入长度有上界时装得进，\(m\) 增长时进循环。现在它恰好分成这两种局面，说明它管的是推导那一步能不能做完，也就是写法一。2-SAT 在同样的规则下满足 `OwnKFit`（§9.2），也说明计数不是对所有环境一刀切地装不进。

需要说明一点：这一小节的定理都是关于 `envOfSat`（3-SAT）的。NAE 在每个固定的 \(k\) 下的结果由 `nae_blockedM`（`CompositeChain.lean:229`）给出；NAE 没有单列的按 \(m\) 分情况的定理。

---

## 7. 主定理：两端在严格 Clay 规则之下都不可推导，⊤ 推得出

**7.1 陈述。**

> **定理（`chainO`，`Audit/NeverEmptyEnds.lean:79`；comparator 条目 `x_chainO`，`Challenge.lean:4789`）。** 设 `hCon : Entailment.Consistent 𝗣𝗔`。则
> `¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT)`。
>
> **定理（`verumM`，`Audit/RulesM.lean:1171`；comparator 条目 `m_verumM`，`Challenge.lean:3151`）。** `ClayDerivesRuleM ⊤`。

`chainT`（`Audit/NeverEmptyBridge.lean:60`；comparator 条目 `x_chainT`，`Challenge.lean:4769`）把两端的结论和 `verumM` 写在同一条定理里；它还带上「每一轮必须完成的任务相同、不空」等事实（`compTaskI_empty_iff`、`roundCands_closes_task`，`NeverEmptyBridge.lean:24, :41`）。comparator 条目 `chain`（`Challenge.lean:81`）与 `chainM` 的陈述逐字相同，`chainO` 与它们是同一个类型（打印见 §1）。由第 2 节，\(\sigma_{\mathrm{SAT}}\) 就是官方的 P 与 NP 命题，\(\sim\sigma_{\mathrm{SAT}}\) 是它的否定。

**这是一条已证明的正面定理：只用 `hCon`，在严格的 Clay 环境里，`ClayDerivesRuleM σ_SAT` 与 `ClayDerivesRuleM (∼σ_SAT)` 都不成立，即两端都不可推导，而 \(\top\) 可以推出。** 我们是发现两端真的到不了。

**7.2 证明（`Audit/NeverEmptyEnds.lean`）。** 两端的推理形式相同。设某一端有 \(\mathsf{PA}\) 证明 \(p\)、切消形 \(q\)，且 `ClayStepsRuleM envOfSat q.val`。

1. **切消形里必有一个受规则约束的 \(\exists\) 步。** \(\sigma_{\mathrm{SAT}}\) 一端：交下步，`deliveryStep_access`（`Defs.lean:4211`），主公式是 `accessForm polyBoundGraph acceptsWithinFormula satFormula w τ`，只由规则分量、环境分量和这一步的项组成，`w 0` 是变量 `&m`。\(\sim\sigma_{\mathrm{SAT}}\) 一端：否定目标的 \(\exists\) 步，`descent_ne_target`（`Defs.lean:993`）。这两条只用 `hCon`。
2. **这一步的要求就是 `OwnKFit`**（规则 1.2、1.3：每一步都计数，\(k\) 只定一次）。按 `ownKFit_iff`（`RulesM.lean:1109`），它给出一个只定一次的 \(k\)，使目标所需的计数 `firstSteps envOfSat` 在这一步的每个数据上都不超过 \(n^k+k\)。
3. **`fit_reads_proper_subset`（`NeverEmptyEnds.lean:44`）。** 设数据族满足「\(m\) 增长，且 \(n\) 至多是 \(m\) 的多项式」（\(\sigma_{\mathrm{SAT}}\) 一端由 `exsData_growing` 给出，`ReadingOne.lean:111`；\(\sim\sigma_{\mathrm{SAT}}\) 一端由 `targetData_growing` 给出，`ComponentTheorems.lean:197`），并设第 2 步的 \(k\) 成立。那么某个数据上，被计数的那个读集 \(R\) 定下了目标（`SettlesAt envOfSat R`），它的格数 \((m+1)\cdot|R|\) 不超过 \(n^k+k\)，候选数 \(|R|<2^m\)；于是必须完成的任务（`compTaskI R`）在每一轮都不空，并且下一轮的任务相同（`nextRound_same_open`，`NoLastRound.lean:24`；没有最后一轮）。**这是一条归谬引理**：它的前提在 `envOfSat` 里不可能成立（\(m\) 增长时，第 2 步里 \(k\) 的那个前提本身就不成立，而结论里的读集又与 `settling_full_of_never_empty`，`NeverEmptyEnds.lean:37`，矛盾），所以这条定理是在为反证铺路，不是在说这样的读集存在。这里 `SettlesAt` 的定义（`RulesM.lean:312`）本身不含机器与 \(k\)；它与 §7.10 D 里的对照的联系是：按这个对照，只依赖在 \(\forall x\) 之前定下的值的候选集，与 `SettlesAt` 等价（`shared_iff_settlesAt`，`DeriveShared.lean:48`；在交下步上取 \(k\) 项的值，`deliveryStep_shared_iff_settlesAt`，`:64`）；主链用到的就是这同一个联系。
4. **`settling_task_empty`（`NeverEmptyEnds.lean:29`）。** 定下目标的读集，让必须完成的任务在每一轮都为空。
5. **`ownKFit_none_via_open`（`NeverEmptyEnds.lean:68`）。** 对第 3 步给出的同一个读集：第 0 轮的任务非空（`compTaskI_open`，`RequiredTask.lean:106`，经 `nextRound_same_open`），而第 4 步说任务为空，矛盾，所以 `OwnKFit envOfSat xa` 不成立。**`chainO` 最后一步用的就是第 0 轮的非空任务**（`NeverEmptyEnds.lean` 里 `ownKFit_none_via_open` 的末行用的是 `(hopen 0)`）。
6. `chainO` 对两端各做一次，得到两个 \(\neg\)。

必须完成的任务 `compTaskI C i`（`RequiredTask.lean:91`）就是目标自己的任务（`compTaskI_iff_target`，`RequiredTask.lean:100`）：候选 \(t\) 在其中，当且仅当在只有解 \(t\) 的实例上，环境的运算从 \(C\) 出发定不下目标。它来自目标，与枚举无关，也不是对任何机器的下界。

`chainO` 不经过 `chainM_rounds`、`chainM`、`chainM_loop`、`ownKFit_none`、`no_round_fits_of_growing`：依赖检查确认它的证明项里没有这些名字。每一轮计数等于 \((m+1)\cdot 2^m\) 的等式（`roundCells_envOfSat`）也没有用到：这里不需要每一轮的计数相等，要的只是同一个任务、第 0 轮不空。`rounds_unbounded`、`no_round_empty`、`approach_never_ends` 同样不在它的依赖路径上；「没有最后一轮」在这条推理里只是同一个事实的另一种说法。

仍然需要的，是每一端的 \(\exists\) 步上的计步要求（规则 1.2、1.3），也就是 `ClayStepsRuleM` 已经写出的那一条；没有新增任何假设。只靠「任务不空 + `hCon`」而不用 \(\exists\) 步的计步要求，只能得到两端不能同时推出，所以这一条要求是需要的。

`hCon` 只用在第 1 步，保证切消形里确实有那样一步。`ClayStepsRuleM` 在 `envOfSat` 下的明确写法是 `stepsRuleM_envOfSat_iff`（`StepsRuleIff.lean:28`）：它成立，当且仅当证明里既没有 `accessForm` 的 \(\exists\) 步，也没有 `negTargetBody` 的 \(\exists\) 步。它只是把 `ownKFit_none_via_open` 在这两类步上说的话写明；它不说这个条件对每一族数据都不成立（`bounded_family_exists`，`ReadingOne.lean:122`），也不说对每个环境都不成立（`ownKFit_of_bound`，`RulesM.lean:1124`）。

**较早的一条路线（`chainM`，仍然保留，没有改动）。** `chainM`（`RulesM.lean:1161`；comparator 条目 `m_chainM`，`Challenge.lean:3148`）给出同一个陈述，走的是另一条路：两端的证明形式相同，各分两步（`RulesM.lean:1161–1169`）。`chainO` 不经过它。

*\(\sigma_{\mathrm{SAT}}\) 一端。* 设有 \(\mathsf{PA}\) 证明 \(p\)、切消形 \(q\)，且 `ClayStepsRuleM envOfSat q.val`。

1. 由 `hCon`，\(q\) 中有一个交下步：`deliveryStep_access`（`Defs.lean:4211`）。它的主公式是 `accessForm polyBoundGraph acceptsWithinFormula satFormula w τ`，只由规则分量、环境分量和这一步的项组成，`w 0` 是变量 `&m`。
2. `ClayStepsRuleM` 要求这一步 `OwnKFit`。这一步的数据取遍每个自然数（`exsData_onto`），3-SAT 的环境最小判定集是全体（`envOfSat_expKept`），由 `ownKFit_none`，没有一个固定的 \(k\) 满足要求，矛盾。

*\(\sim\sigma_{\mathrm{SAT}}\) 一端。* 设有切消形 \(q\) 满足 `ClayStepsRuleM envOfSat q.val`。

1. 由 `hCon`，\(q\) 中有一个否定目标的 \(\exists\) 步：`descent_ne_target`（`Defs.lean:993`）。
2. 这一步的数据也取遍每个自然数（`targetData_onto`），由 `envOfSat_expKept` 与 `ownKFit_none`，矛盾。

`hCon` 只在第 1 步用到，用来保证切消形里确实有那样一步。依赖检查中，`chainM` 闭包里出现的被监视名字只有 `pol_threeSAT_proj` 与 `verdictCells_eq_one`，没有 `Millennium.ClayPVersusNP`，也没有旧规则集的名字。

**7.3 这条定理说了什么，没有说什么。**

- 前提只有 `hCon`。规则 1.1–1.3 是 `ClayDerivesRuleM` 的内容，不是前提。
- 可推性指 `ClayDerivesRuleM`，不是普通的 `𝗣𝗔 ⊢`。所以这条定理不是「\(\mathsf{PA}\) 推不出 \(\sigma_{\mathrm{SAT}}\)」，也不是 \(\mathsf{PA}\) 的独立性命题。
- 它不是 \(P\neq NP\)，不是 \(P=NP\)，也不是对某类机器的下界；没有任何一条定理把它与 \(P\neq NP\) 写成等价。损耗的存在与 P 与 NP 的答案无关（`loss_under_clay`，§5.3），任务的计数与机器无关（§3.4）。
- 它断言的就是上面那个明确的结论：两端都不可推导，\(\top\) 推得出。它没有断言目标被完成，对任何机器也没有说什么。
- 它不依赖 \(k\) 与 \(n\) 的往返（§7.7）；`chainO` 和所有主链定理都不用它。

**7.4 计数是规则对推导步的要求（写法一），不是题目的答案（写法二）。** 这一小节把这一区分写清楚，并列出为此补证的 Lean 定理（`Audit/ReadingOne.lean`）。

- **写法一。** 「计数就是题目的判断」，意思是：计数是 Clay 规则 1.1–1.3 对推导步的要求。推导中受规则约束的那一步，要在机器带着一个固定的 \(k\) 上把目标要求的计数放进 \(n^k+k\)；这一步到不了，两端都够不着。这就是 `chainO`（以及 `chainM`）的内容。也就是说：要到 = 那一端，得把计数真正装进上限；要到 \(\sim\sigma_{\mathrm{SAT}}\) 那一端，否定目标的那一步同样在机器带着一个固定的 \(k\) 上评估（§3.6）。两条路都绕不开同一个要求，所以两端都够不着。
- **写法二。** 另一种理解是：「计数装得进，当且仅当 \(P=NP\) 成立」。我们不是这个意思。Lean 表明，写法二本身就等于断言一端：
  - `reading2_settles`（`ReadingOne.lean:42`）：若（交下步数据上）`OwnKFit envOfSat` ⇔ `ClayPVersusNP`，则 \(\neg\)`ClayPVersusNP`；
  - `reading2_iff_not_clay`（`ReadingOne.lean:48`）：更强，（交下步数据上）`OwnKFit envOfSat` ⇔ `ClayPVersusNP`，恰好等价于 \(\neg\)`ClayPVersusNP`。

  所以采用写法二，就是预先放进了一端的答案。正因为这样，我们不用写法二。
- **计数装不进这一点与答案无关。**
  - `count_indep_answer_exs`（`ReadingOne.lean:23`）：（`ClayPVersusNP` ⇒ 交下步数据上 \(\neg\)`OwnKFit envOfSat`）∧（\(\neg\)`ClayPVersusNP` ⇒ 交下步数据上 \(\neg\)`OwnKFit envOfSat`）；
  - `count_indep_answer_target`（`ReadingOne.lean:30`）：同一件事，换成否定目标步的数据 `targetData`。

  需要说明：这两条的证明就是 `ownKFit_none`，两个前提都没有用到。它们在数学上是 `ownKFit_none` 的直接推论，没有新的数学内容；作用是把「计数装不进这一点不随 P 与 NP 的答案变」写成 Lean 里看得见的形式。这与 §5.3 的 `loss_under_clay` 是同一类事实。
- **按情况分开，也说明计数不是答案。** 同一个环境里，输入长度有上界时装得进，\(m\) 增长时（\(n\) 至多是 \(m\) 的多项式）装不进，而 \(n\) 单独变大不够（§6.5）。题目的答案只有一个，不会随数据分成两种局面；计数随数据分开，说明它管的是推导那一步能不能做完。

需要说明：「Clay 题目的意思就是写法一」不是 Lean 定理，也不能是 Lean 定理，它是对官方文字的理解。本文按规则 1.1–1.3 论证这一点（§6.1）：按 1.2，做成它的过程本身是一次计算；按 1.1，它仍是一步一格；按 1.3，它的步数也计在 \(n^k+k\) 之内。上面的定理只说明写法二不是中性的理解，它本身就等于选了一端；它们不把「题目的意思」写成定理。

按规则 1.1–1.2，每一步都以 1 bit 为单位，计算过程不得省略。如果 \(\mathsf{PA}\) 无切证明中的交下步能够以零计算损耗把任务放进 \(n^k+k\)，即不计步数就读出各位或完成压缩，那么这与规则 1.1–1.2 直接冲突。
本文的推导就是这道题的规则本身会发生的事情：按规则 1.1–1.3 的原文，每一步以 1 bit 为单位，过程不得省略，步数不超过 \(n^k+k\)。关于如何读这些规则的争论，本来就包含在这道题本身之中，本文只是把它引了出来。


**7.5 与官方对象对应的支撑定理。** 下面每一条都是 Lean 定理（名字与位置在 `6e59531` 逐条核对过；comparator 中的条目名是定理名加 `x_` 或 `m_` 前缀）。

| 定理 | 位置 | 含义 |
|---|---|---|
| `candTotalCells_official`、`candCells_official` | `CandidateCells.lean:28`、`:22` | 每个候选的格数 = cslib 自己编码的候选码长 + 判定码长，等于 `varC φ + 1`，即 \(m+1\)。 |
| `clayStepsRuleM_official` | `ComponentTheorems.lean:277` | `ClayStepsRuleM` 在官方对象上的写法：若证明里有交下的 \(\exists\) 步（或否定目标的 \(\exists\) 步），则存在一个只定一次的 \(k\)，使官方 Env 机器上的步数在每个数据的 Cook 输入 \(w\) 上都不超过 \(\lvert w\rvert^k+k\)。 |
| `clauses_official` | `Adequacy.lean:94` | `ClayStepsRuleM` 的每个窗口子句就是规则 1.3 的 \(\exists k\)（只定一次、覆盖每个数据）：拟合计算的步数 \(\le\lvert w\rvert^k+k\)。 |
| `clayDerives_sat_official`、`clayDerives_negSat_official` | `ComponentTheorems.lean:303`、`:313` | 只用 `hCon`：`ClayDerivesRuleM σ_SAT` ⇔ \(\mathsf{PA}\) 证明 \(\sigma_{\mathrm{SAT}}\)，且存在一个只定一次的 \(k\)，使官方 Env 机器对 3-SAT 计数的步数在每个数据上都不超过 \(\lvert w\rvert^k+k\)；\(\sim\sigma_{\mathrm{SAT}}\) 同样。 |
| `official_window_none` | `ComponentTheorems.lean:324` | 用官方对象写下的 3-SAT 计数窗口要求，在任何 \(k\) 上都不成立。 |
| `accessForm_official`、`negTargetBody_official`、`deliveryStep_official`、`targetStep_official`、`components_official` | `ComponentTheorems.lean:354, :383, :400, :425, :443` | 步的公式由 \(\sigma_{\mathrm{SAT}}\) 的三个官方分量原样构成。 |
| `ownKFit_iff_env`、`loss_zero_iff_fitSteps`、`fitSteps_eq` | `RunPremiseRemoved.lean:120, :106, :99` | `OwnKFit` 就是「某个只定一次的 \(k\)，使任务格数在官方 Env 机器上的 `fitSteps`（规则 1.1、1.2）不超过 \(\lvert w\rvert^k+k\)（规则 1.3）」；`fitSteps_eq` 说这个步数恰好等于格数，不涉及哪台机器判定目标（§3.4）。 |
| `count_official` | `StepsRuleIff.lean:126` | 对 cslib 的 CNF \(\varphi\)，把 \(\{0,1\}^m\) 每个候选的 `candTotalCells` 加起来，等于 \((m+1)\cdot 2^m\)，\(m=\) `varC φ`。 |
| `firstSteps_cannot_supply` | `StepsRuleIff.lean:48` | `firstSteps envOfSat x` 是「使环境供不出来的任务 `compTaskI B 0` 为空」的最少共用读集 \(B\)（「共用」即候选集对照到官方的存在见证，这是 §7.10 D 的对照，不是定理）的格数 \((m+1)\cdot\lvert B\rvert\)。这是关于环境与目标的陈述，不涉及任何机器，不是机器下界，也不说任何机器必须做这个计数。 |
| `stepsRuleM_envOfSat_iff` | `StepsRuleIff.lean:28` | 在 3-SAT 环境里，`ClayStepsRuleM envOfSat p` ⇔ \(p\) 里既没有 `accessForm` 的 \(\exists\) 步，也没有 `negTargetBody` 的 \(\exists\) 步。 |
| `settlesAt_official` | `OfficialMatch.lean:60` | 在 3-SAT 环境 `envOfSat` 里，候选集 \(B\subseteq\{0,1\}^m\) 定下目标（`SettlesAt envOfSat B`），当且仅当：对每个有 \(m\) 个不同变量的 cslib CNF 公式 \(\varphi\)，\(\sigma_{\mathrm{SAT}}\) 的谓词 `SatNat` 在 \(\varphi\) 的 Cook 输入上成立 ⇔ \(B\) 里有某个候选（作为 \(\varphi\) 的变量的赋值）在 cslib 的 `CNF.eval` 下满足 \(\varphi\)。定义说的是抽象的约束实例与闭包；定理只用 cslib 的 CNF 公式、cslib 的求值与 \(\sigma_{\mathrm{SAT}}\) 的谓词。它不是展开定义就能得到的：反方向要为每个候选 \(t\) 构造只有这一个解的 CNF 公式（`pointCNF`）。`SettlesAt` 的定义不含机器与 \(k\)；它与候选集对官方存在见证的对照的联系是 `deliveryStep_shared_iff_settlesAt`，见 §7.10 D。 |
| `taskCells_official` | `OfficialMatch.lean:75` | 在每个数据 \(x\) 上，`taskCells envOfSat x` 是如下集合的最小值，并且取得到（`IsLeast`）：对满足上一条官方条件的候选集 \(R\)，把每个候选的 cslib 编码长度（`encFintype`）加上其判定位的 cslib 编码长度（`encBool`）求和。在 cslib 的 CNF 公式 \(\varphi\) 上它等于 \((m+1)\cdot 2^m\)，\(m=\) `varC φ`。 |
| `firstSteps_official` | `OfficialMatch.lean:110` | `firstSteps envOfSat x` 是同一个最小值；并且对每个 \(k\)，它落在规则 1.3 的窗口 \(|w|^k+k\) 之内（\(w\) 是 \(x\) 的 Cook 输入），当且仅当存在一台官方 `Env.TuringMachine`，在 \(w\) 上运行后在 \(w\) 之外有这么多格，且官方步数 `Env.tM` 不超过 \(|w|^k+k\)（规则 1.1：一格一步；规则 1.2：过程计数）。 |
| `deliveryStep_machine_k_fixed`、`deliveryStep_official_k` | `OfficialK.lean:87, :157` | 在每个 \(\sigma_{\mathrm{SAT}}\) 切消证明的交下步里，实例变量既不在 \(k\) 项里，也不在机器项里；这一对（机器，\(k\)）对上官方的 `FitsWith` 与 `Millennium.ClayPVersusNP` 里的（机器，\(k\)）。规则 1.3 的原文与这条定理并排写在 §7.10 的 C。 |
| `taskCells_fixedWidth`、`taskCells_encList` | `DeriveShared.lean:153, :178` | 按候选求和的编码长度：cslib 每对编码定宽拼接，长度恰好是每个候选 \(m+1\) 格的和，在能定下目标的候选集上的最小值恰好是 `taskCells`；cslib 的列表编码 `encList` 的最小值是 \((4m+5)\cdot 2^m\)，介于 `taskCells` 与 \(5\) 倍的 `taskCells` 之间（§7.10、§11）。 |

这三条把 `SettlesAt`、`taskCells`、`firstSteps` 各自逐项与官方定义匹配：陈述里只出现 cslib 的 CNF 公式、cslib 的求值与编码长度、\(\sigma_{\mathrm{SAT}}\) 的谓词，以及官方 `Env` 机器的步数。`firstSteps_official` 里的机器是量词 \(\exists M\) 所指的任意官方 `Env` 机器；证明里用 `writerTM`（`RunPremiseRemoved.lean:24`）只是作见证，它不是目标的判定机器，这条定理对判定机器不作任何断言。需要说明两点：（一）三条都只针对 3-SAT 的环境 `envOfSat`（`ClayDerivesRuleM` 只用这一个环境），不是对一般环境 \(\Gamma\) 的陈述；（二）在 `envOfSat` 里，能定下目标的候选集只有全体 \(\{0,1\}^m\)（`settlesAt_envOfSat_iff`），所以 `taskCells_official` 里的最小值实际上取在唯一一个允许的集合上。三条只加定理，没有改动任何已有定义，也不改变 `chainO`；`firstSteps_cannot_supply` 仍把 `firstSteps` 与已证的「环境供不出来」对应起来（§11）。

**7.6 规则 1.3 与 3-SAT 的计数。**

- 规则 1.3 的要求是，存在一个只定一次的 \(k\)，使窗口 \(n^k+k\) 覆盖所有输入。只要满足这一点，中间的计算量即使是指数级的，也在规则之内。

- 对 3-SAT：随着不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式），没有单个固定的 \(k\) 能盖住目标的计数 \((m+1)\cdot 2^m\)：`window_exceeded`（`StepsRuleIff.lean:132`）对每个 \(k\) 给出 cslib 的 CNF \(\varphi\)，使 `(encCNF φ).length ^ k + k < (varC φ + 1) * 2 ^ varC φ`；用官方对象写下的窗口要求在任何 \(k\) 上都不成立：`official_window_none`（`ComponentTheorems.lean:324`）。但每个输入各自都有某个 \(k'\) 盖住它：`window_covers`（`StepsRuleIff.lean:154`），\(k'\) 可以取这个计数本身。
- 这里说的是**目标的计数**，不是机器。它不对任何机器加下界。\(k\) 是和机器一起只定一次的那个数，它本身不是多项式时间；窗口 \(n^k+k\) 是固定的上界，它本身不做任何压缩。

**7.7 \(k\) 与 \(n\) 的往返：侧面印证，主链不依靠它。** `chainO` 和所有主链定理都不用这条往返，也不被它引入。往返的定理只说「随着 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式）」，并且只用官方对应的对象（`Audit/StepsRuleIff.lean`）：

- `count_official`（`:126`）：计数 \((m+1)\cdot 2^m\) 是对 \(\{0,1\}^m\) 每个候选的 `candTotalCells` 求和，每个候选的 \(m+1\) 来自 cslib 自己的编码（`candTotalCells_official`）。
- `window_exceeded`（`:132`）：对每个 \(k\)，存在 cslib 的 CNF \(\varphi\)，使 `(encCNF φ).length ^ k + k < (varC φ + 1) * 2 ^ varC φ`。
- `window_covers`（`:154`）：对每个 \(\varphi\)，存在 \(k'\)，使 `(varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k'`。
- `race_official`（`:160`）：(i) 对每个 \(k\)：存在 \(\varphi\)，其计数越过 \(k\) 的窗口；对这个 \(\varphi\) 存在更大的 \(k'\)（\(k<k'\)）盖住它；对 \(k'\) 又存在 \(\varphi'\)，其计数越过 \(k'\) 的窗口。(ii) 每个 \(\varphi\) 都有盖住它的 \(k'\)。(iii) 没有单个 \(k\) 盖住所有 \(\varphi\)。
- `race_official_and_rounds`（`:176`）：上面的 (i) 与按轮次的「没有最后一轮」（`nextRound_same_open`：\(|C|<2^m\) 时，每一轮之后下一轮任务相同且非空）同时成立。

往返在 cslib 官方列表编码下的形式（`Audit/OfficialK.lean`；纯算术）：

- `race_of_ge`（`OfficialK.lean:28`；comparator 条目 `x_race_of_ge`，`Challenge.lean:4898`）：对 cslib 的 CNF 公式上的任何计数 \(c\)，只要对每个 \(\varphi\) 有 \(c\,\varphi\ge(m+1)\cdot 2^m\)（\(m=\) `varC φ`），`race_official` 的三条结论对 \(c\) 原样成立：对每个 \(k\) 有 \(\varphi\) 使 \(c\,\varphi\) 越过窗口 \(\lvert w\rvert^k+k\)，对它有更大的 \(k'\) 盖住它，对 \(k'\) 又有 \(\varphi'\) 越过它；每个 \(\varphi\) 都有盖住它的 \(k'\)；没有单个 \(k\) 盖住所有 \(\varphi\)。证明只用 \(c\,\varphi\ge(m+1)\cdot 2^m\) 这一半不等式。
- `race_of_sandwich`（`OfficialK.lean:47`；`x_race_of_sandwich`，`:4901`）：同样的结论，条件写成 \((m+1)\cdot 2^m\le c\,\varphi\le K\cdot(m+1)\cdot 2^m\)，\(K\) 是固定的数。
- `race_official_encList`（`OfficialK.lean:59`；`x_race_official_encList`，`:4904`）：在每个 cslib CNF 公式 \(\varphi\) 上，用 cslib 自己的列表编码 `encList (encProd encFintype encBool)` 写下（候选，判定）的列表，其长度在能定下目标的候选集上的最小值是 \((4m+5)\cdot 2^m\)（`IsLeast`），介于 \((m+1)\cdot 2^m\) 与 \(5\cdot(m+1)\cdot 2^m\) 之间；以这个数作计数，`race_official` 的三条结论原样成立。

这三条是纯算术，不断言任何一端；与 `race_official` 一样，往返只排除 \(\neq\) 端，不排除 \(=\) 端（§7.8）。分层来看：「\(k\) 永远追得上」是 `race_official` 第二个合取项的内容（`window_covers`：每个实例都有盖住它的 \(k'\)），连同第一个合取项里没有最后一轮的往返；「\(\neq\) 端不可推导」由 `chainO`（在 `hCon` 下）证明（`chainO` 对两端都给出不可推导）；`chainO` 不使用这三条。精确相等只对定宽拼接的编码成立（`taskCells_fixedWidth`，§7.10、§11）；换用 cslib 的列表编码只差不超过 5 倍的常数，随 \(m\) 增长的量级不变。

**性质**（依赖检查）：

- `race_official` 是侧面印证，`chainO` 的证明不使用它。它里面的计数 \((m+1)\cdot 2^m\) 是写出每个候选（\(m\) 格）及其判定（1 格）所需的格数之和（`count_official`）；它不是对机器运行的计数，也不断言任何机器必须写出这些格（§8）。

- `race_official` 的闭包里没有 `firstSteps`、`SettlesAt`、`taskCells`、`keptCands`、`OwnKFit`、`ClayStepsRuleM`。
- 它的陈述里只出现 `varC`、cslib 的 `encCNF` 和自然数运算。证明里用到的见证族 `unitCNF`（单位子句公式 \(x_0\wedge\cdots\wedge x_{N-1}\)，`RulesM.lean:115`）是早先的定义，它的长度和变量数都已证成定理（`length_unitCNF`、`varC_unitCNF`、`unitCNF_poly`，`RulesM.lean:127, :124`；`ReadingOne.lean:97`），而且只出现在证明里。
- 往返定理没有新定义。
- **排中律：`count_official`、`window_exceeded`、`window_covers`、`race_official`、`race_official_and_rounds` 都用 0 次**（§12.3）。
- 往返的意思是：每个 \(k\) 之后都有 \(\varphi\) 越过它，对那个 \(\varphi\) 又有更大的 \(k'\) 盖住它，对 \(k'\) 又有 \(\varphi'\) 越过它，哪一边都没有最后一步。这些定理不断言任何一端。
- \(k\) 是和机器一起固定一次的那个数；窗口 \(n^k+k\) 是固定的上界，它本身不做任何压缩。
- 另有第一版往返定理（`past_window`、`covered_by_some_k`、`race_no_last_move`、`race_and_rounds`，`StepsRuleIff.lean`）：用 `firstSteps` 写的，保留但不推荐，内容相同，计数要经 `firstSteps_envOfSat` 才等于 \((m+1)\cdot 2^m\)；它们也不被主链使用。

**7.8 两端不对称与排中律。**

- **不对称。** \(k\) 与 \(n\) 的往返只排除 \(\neq\) 端：在往返里，\(P\neq NP\) 到达不了。
- **\(=\) 端不能被完全排除。** \(k\) 固定不动时，可能有一条我们不知道的捷径（可以是任何机器）过来压缩。所以往返对 \(=\) 端没有排除什么。对 \(=\) 端作任何排除的断言，都等于给机器加下界，越出了规则。
- 排中律的排除法是这样的：\(=\) 与 \(\neq\) 必有一方成立；\(\neq\) 被排除；所以 \(=\)。按这一步，下一步就直接推出 \(P=NP\)。
- **本文不采用这种逻辑。我们的证明从不走这一步：** `chainO` 只用 `hCon`，证明两端都不可推导；`race_official` 用 0 次排中律；两者都不从往返里挑任何一端。
- 捷径不是多态：多态只描述环境提供的结构，捷径可以是任何机器。
- 排中律不是加在我们身上的硬性规则：经典的 Clay 环境只是允许使用它，并不要求使用它；不走它的证明在这个环境里同样合法。


**\(k\) 与 \(n\) 在规则 1.3 中的等权。** 在规则 1.3 中，\(k\) 与 \(n\) 都是自然数，二者等权：二者都取遍全体 \(\mathbb{N}\)，二者都没有上限，规则在取值范围上也没有给其中任何一个优先。因此，只让 \(n\) 向前走、而把 \(k\) 当作停在后面，并不是规则写下的内容；\(k\) 与 \(n\) 的往返（`race_official`）是在两个等权的自然数之间进行的。这与 15.6 所说的「\(k\) 也有自己的目标」一致。下面的量词次序不变：对一台固定的机器，\(k\) 先定下来，\(n\) 随后取遍所有自然数；这是规则原文的量词次序，不是 \(n\) 的取值优先于 \(k\)。这一段与往返一样是侧面印证：往返只排除 \(\neq\) 端，不排除 \(=\) 端（§7.8）；这里没有对任何机器加下界；`chainO` 是已证明的定理，不依赖这一段。

**一台机器的 \(k\) 与 \(n\)：量词次序。** 规则 1.3 的原文是「存在 \(k\)，使对所有 \(n\)」（§7.10 C）。对一台固定的机器，\(k\) 先定下来，\(n\) 随后取遍所有自然数。这只是规则原文的量词次序，不是额外的假设（\(n\) 与 \(k\) 都是自然数，对每个 \(k\) 都有比它大的 \(n\)，这一点本身是平凡的）。与数据有关的是计数与窗口的比较：对每个固定的 \(k\)，总有数据使目标的计数 \((m+1)\cdot 2^m\) 越过窗口 \(n^k+k\)（`window_exceeded`，`StepsRuleIff.lean:132`）；这靠的是不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式），\(n\) 单独变大不够（`n_unbounded_not_enough`，`ReadingOne.lean:136`）。若把「计数越过窗口」当成 \(k\) 与 \(n\) 之间的全局关系，也就是假设计数总是走在前面，就多走了一步：别的 \(k\) 同样取遍所有自然数，计数走到哪里，总有某个 \(k\) 的窗口盖住它（`race_official`：每个 \(\varphi\) 都有盖住它的 \(k'\)，也没有单个 \(k\) 盖住所有 \(\varphi\)）。反过来，假设 \(k\) 总是落在后面，就等于已经选定了 \(\neq\) 端；把「要么有某个固定的 \(k\) 的窗口够用，要么计数越过每一个 \(k\) 的窗口」当作二者必有其一，正是上面说的排中律的排除步骤，本文不走这一步。往返只排除 \(\neq\) 端，不排除 \(=\) 端（§7.8）：「\(k\) 永远追得上」是 `race_official` 第二个合取项的内容（`window_covers`），连同第一个合取项里没有最后一轮的往返；「\(\neq\) 端不可推导」由 `chainO`（在 `hCon` 下）证明（`chainO` 对两端都给出不可推导）；这里没有对任何机器加下界，`chainO` 是已证明的定理，不依赖这一段。

**关于「每一轮任务相同、不空」的两种读法。** 读成「已完成的极限」，要多出一个「无穷过程走完了」的对象，规则里没有；读成「永远到不了」，要多出一个对所有机器、所有 \(k\) 的下界断言，规则里也没有。定理 `approach_never_ends`（`NoLastRound.lean:45`）两样都没加：它只说每一轮任务相同、不空，每一步逐实例正确，没有把它放到任何一端。

**直观类比（不属于证明）。** 可以用 Brouwer 讨论过的例子作一个直观的参照：\(\pi\) 的十进制展开中是否含有连续 100 个 9，在没有证明的情况下，任何有限步的检查都不能给出答案。与此相似，每一轮任务相同、不空的过程没有最后一轮，因此没有哪一个终点步骤可供读出任何一端。本文的推导不使用排中律的排除步骤来选定一端；经典的 Clay 环境允许使用排中律，但并不要求使用它（§12.3）。

**7.9 设任意机器或判定器拟合 3-SAT（前提，不断言存在）：每一轮的任务相同、不空，并落在它的读集里（`chainK`、`chainJ`、`shortcut_task_as_m_grows`）。** 下面三条定理对任意机器、任意判定器成立，不要求它使用多态，也不断言任何一端。

- `chainK`（`Audit/SearchMachine.lean:309`；comparator 条目 `x_chainK`，`Challenge.lean:4682`）。设 `e` 是任一机器编码，\(k\) 是固定的指数，并设 `FitsWith SatNat e k`，即对每个输入 \(x\)，`e` 在 \(n^k+k\) 步内接受当且仅当 `SatNat x`（这是到达 \(=\) 端的条件，在定理里是被陈述的前提，不是被断言的）。则对每个 \(m\ge 1\)：由 `e` 构造的搜索是一台官方机器，在每个输入上于 \(|x|^K+K\) 步内完成（全部记账都计入），输出在可满足的输入上满足公式，问题数不超过编码的长度 \(n\)；它给出的读集在每个环境的每个实例上定下目标，在只有解 \(t\) 的实例 `ptCons t` 上恰是 \(\{t\}\)；读集随实例变化（有两个 3-SAT 实例读集不同）；对每个共用的候选集 \(C\)（\(|C|<2^m\)），环境自己供不出来的任务 `compTaskI C i` 在每一轮都相同、每一轮都不空（没有最后一轮），并且其中每个 \(t\) 都落在 `e` 在 `ptCons t` 上的读集里。
- `chainJ`（`Audit/SearchFromDecision.lean:444`；comparator 条目 `x_chainJ`，`Challenge.lean:4593`）。对任一在每个输入上正确判定可满足性的判定器 `D`（`DecidesSat D`），同样的结论成立；搜索恰好问 \(m\) 个问题（`varC φ` 个），每个问题的长度至多 \(8n^2+12n\)；不可满足的实例不要求读任何东西。
- `shortcut_task_as_m_grows`（`Audit/OfficialMatch.lean:139`；comparator 条目 `x_shortcut_task_as_m_grows`，`Challenge.lean:4844`）。设 `e`、\(k\) 如 `chainK`，并设 `FitsWith SatNat e k`（仍是被陈述的前提，不是被断言的）；再设数据族 `xa` 满足「\(m\) 增长，且 \(n\) 至多是 \(m\) 的多项式」（存在 \(d\)，对每个 \(M\) 有数据使 \(m\ge M\) 且 \(n\le(m+1)^d\)，与 `ownKFit_envOfSat_none_of_growing` 的前提相同）。则：(i) 对每个 \(M\)，有一个数据，其 \(m\ge M\)，并且目标所需的计数 \((m+1)\cdot 2^m\) 已经超过 `e` 自己的窗口 `polyBound x k`（即 \(n^k+k\)）；(ii) 在那个数据上，凡格数 \((m+1)\cdot\lvert C\rvert\) 落在这个窗口之内的共用候选集 \(C\)，候选数都少于 \(2^m\)；对这样的 \(C\)，环境自己供不出来的任务 `compTaskI C i` 每一轮都相同、每一轮都不空；一个候选在这个任务里，恰好当环境从 \(C\) 出发的运算定不下以它为唯一解的那个实例；任务里的每个候选都落在 `e` 的搜索在那个实例上的读集里（来自 `chainK`）；(iii) 并且在这族数据上，没有任何一个只定一次的 \(k\) 满足环境自己的窗口（`¬OwnKFit envOfSat xa`，即 `ownKFit_envOfSat_none_of_growing`）。这条定理不断言任何一端，不给任何机器下界，不说这样的 `e` 是否存在，也没有与 `chainO` 相连。

需要说明两点。（一）`chainK` 与 `chainJ` 各自对每个 \(m\ge 1\) 都成立；「\(m\) 增长，且 \(n\) 至多是 \(m\) 的多项式」只出现在 `ownKFit_envOfSat_none_of_growing` 与 `chainO` 一类不涉及机器的定理里。`shortcut_task_as_m_grows` 把 `chainK` 的结论与「\(m\) 增长」写在同一条定理里，所以 `chainK` 与 \(m\) 增长之间没有缺口；它只针对 `chainK` 的机器 `e`（`chainJ` 的判定器没有写成这样的组装定理），并且仍以 `FitsWith SatNat e k` 为前提。（二）`chainK`（连同 `shortcut_task_as_m_grows`）与两端的定理 `chainO` 之间仍然没有定理相连。这是有意的：这样的连接若写成「到达 \(=\) 端的机器不存在」，就等于取了 \(\neq\) 端，而本文不断言任何一端。


**7.10 交下步里在「对所有输入」之前固定的数据，与逐实例的选择。** 下面的定理在三个文件 `Audit/DeriveShared.lean`、`Audit/SelectionTask.lean`、`Audit/OfficialK.lean` 里，位置与 comparator 条目都按 `6e59531` 写。它们只加定理，没有改动任何已有定义；不断言任何一端，不涉及机器的步数；`chainO` 的陈述与证明都没有改动，它用到的 `SettlesAt` 的定义（`RulesM.lean:312`）本身不含机器与 \(k\)；它与 D 里的对照的联系是：按这个对照，只依赖在 \(\forall x\) 之前定下的值的候选集，与 `SettlesAt` 等价（`shared_iff_settlesAt`，`DeriveShared.lean:48`；在交下步上取 \(k\) 项的值，`deliveryStep_shared_iff_settlesAt`，`:64`）。

*A. 交下步里固定在 \(\forall x\) 之前的数据。* 设 `hCon : Entailment.Consistent 𝗣𝗔`，\(p\) 是 \(\sigma_{\mathrm{SAT}}\) 的 \(\mathsf{PA}\) 证明，且它的推导是切消形。

- `deliveryStep_k_fixed`（`DeriveShared.lean:27`；comparator 条目 `x_deliveryStep_k_fixed`，`Challenge.lean:4852`）。\(p\) 里有一个交下的 \(\exists\) 步（主公式是 `accessForm polyBoundGraph acceptsWithinFormula satFormula w τ`，`w 0` 是变量 `&m`）；这一步所带数据的实例就是 `m` 的值，取遍每个自然数，而这一步的 \(k\) 值在实例改变时不变。这是从 \(\sigma_{\mathrm{SAT}}\) 的量词次序 \(\exists e\,\exists k\,\forall x\) 读出的：\(k\) 在 \(\forall x\) 之前就定了。
- `deliveryStep_machine_k_fixed`（`OfficialK.lean:87`；`x_deliveryStep_machine_k_fixed`，`Challenge.lean:4907`）。同一个交下步里，实例变量 `m` 既不在 \(k\) 项（`w 1`）里，也不在机器项（`w 2`）里。所以机器与 \(k\) 都定在 \(\forall x\) 之前（由量词次序与特征变量条件读出）。
- `deliveryStep_official_k`（`OfficialK.lean:157`；`x_deliveryStep_official_k`，`Challenge.lean:4910`）。把这一对（机器，\(k\)）逐项与官方定义匹配，见下面的 C。
- `deliveryStep_data_length_free`（`OfficialK.lean:212`；`x_deliveryStep_data_length_free`，`Challenge.lean:4913`）。同一个交下步里，对除实例变量 `m` 之外的每一组赋值，有一对（机器 \(e\)，\(k\)），在每个实例 \(x\)（任意长度）上，机器项的值是 \(e\)，\(k\) 项的值是 \(k\)，并且这一步的公式成立，当且仅当交下的时间值等于 \(\lvert x\rvert^k+k\)，且（\(e\) 在 \(\lvert x\rvert^k+k\) 步内接受 \(x\)，当且仅当 `SatNat x`）。所以，任何只是（机器，\(k\)）这一对的函数的数据，在所有实例、所有长度上取同一个值；每个长度（`inputLen x = n`）都是某个实例的长度。它只说交下步里的数据；没有说候选集是（机器，\(k\)）的函数（把候选集对照到（机器，\(k\)）上，是 D 里的对照；按这个对照，这条定理给出候选集不随长度、不随实例变化）；不涉及机器的步数，不断言任何一端。
- `shared_iff_settlesAt`（`DeriveShared.lean:48`；`x_shared_iff_settlesAt`，`:4855`）与 `deliveryStep_shared_iff_settlesAt`（`DeriveShared.lean:64`；`x_deliveryStep_shared_iff_settlesAt`，`:4858`）。设候选集 `G` 只是 \(k\) 值这一个在 \(\forall x\) 之前定下的数据的函数。那么，`G` 在每个用到它的实例上定下目标（\(\sigma_{\mathrm{SAT}}\) 的谓词在有 \(M\) 个不同变量的 cslib CNF 公式 \(\varphi\) 上成立，当且仅当 `G` 里有候选满足 \(\varphi\)），当且仅当它（对每个数据）满足 `SettlesAt envOfSat`；在 3-SAT 的环境里，这又当且仅当它是全体 \(\{0,1\}^M\)（`settlesAt_envOfSat_iff`）。前一条是一般形式，后一条把它放到交下步上。

*B. 逐实例的选择。* 设 `S` 是一个逐实例的选择：对 3-SAT 环境里 \(m\) 个变量上的每个实例 `cs`（约束的列表），`S cs` 是一个候选集；并设它在每个实例上定下目标（`SettlesInst envOfSat cs (S cs)`）。`solSet cs` 是 `cs` 的解集。

- `settlesInst_envOfSat_iff`（`SelectionTask.lean:28`；`x_settlesInst_envOfSat_iff`，`:4878`）。在 `envOfSat` 里，候选集定下一个实例，当且仅当：只要这个实例有解，集合本身就含一个解。环境的运算只有投影，什么也没有添上。
- `selection_is_task`（`SelectionTask.lean:42`；`x_selection_is_task`，`:4881`）。定下每个实例的选择 `S`，在每个可满足的实例上，`S cs` 含一个解；若每个实例至多选一个候选，则在每个可满足的实例上恰好选了一个候选 `t`（`S cs = {t}`），并且 `t` 是解。所以逐实例地选，选出的那个候选本身就是这个实例的解。环境的运算只有投影，不会在所选的集合之外添上任何候选（`envOfSat_supplies_nothing`，`SettlesPerInstance.lean:38`；`settlesInst_envOfSat_iff`），所以这个解必须已经在所选的集合里。至于这个候选算不算「环境提供的」，要看 D 里的对照（§7.10 D）。
- `selection_task_rounds`（`SelectionTask.lean:60`；`x_selection_task_rounds`，`:4884`）。`chainK` 的读集结论推广到任意定下每个实例的选择：设共用的候选集 \(C\) 的候选数少于 \(2^m\)，则必须完成的任务 `compTaskI C i` 在每一轮都相同、每一轮都不空；一个候选 \(t\) 在其中，当且仅当环境从 \(C\) 出发的运算定不下以 \(t\) 为唯一解的那个实例（`ptCons t`）；其中每个 \(t\) 都落在 `S (ptCons t)` 里。
- `selection_decomp`（`SelectionTask.lean:73`；`x_selection_decomp`，`:4887`）与 `deliveryStep_read_decomp`（`SelectionTask.lean:97`；`x_deliveryStep_read_decomp`，`:4890`）。读 = 共用部分 + 任务部分。任取共用的候选集 \(C\)：每个实例都被 \(C\cup(S\,cs\setminus C)\) 定下；任务部分 \(S\,cs\setminus C\) 落在 `compTaskI C 0` 里；任务部分在所有实例上都为空，当且仅当 \(C\) 满足 `SettlesAt`，当且仅当 \(C\) 是全体 \(\{0,1\}^m\)，当且仅当 `compTaskI C 0 = ∅`。`deliveryStep_read_decomp` 把这一点放到交下步上：对只是 \(k\) 值的函数的候选集 `G`，「单靠 `G` 定下每个实例」「对定下每个实例的选择，任务部分处处为空」「`G` 是全体」这三者是同一个条件。

合起来：不共用的那一部分 `S cs \ C` 落在目标自己的任务 `compTaskI C 0` 里（这个任务只由共用的候选集 \(C\) 决定，与选择 `S` 无关）；`SettlesAt` 恰好刻画「任务部分在所有实例上都为空」。这些定理不说这样的选择不存在，也不说做出这个选择要多少步，不涉及任何机器。

*C. 规则 1.3 的原文，与 `deliveryStep_official_k`。* 规则 1.3（这个编号是本文对 Cook §1 这两句话的归类，官方 PDF 本身没有这些编号）取自 Cook 的原文 [1]；Lean 里把它逐字抄在 `PCNP/Environment.lean` 的 1.3 一节（`Env.TM` 在 `:309`，`Env.RunsInPolynomialTime` 在 `:322`）：

> “For `n ∈ ℕ` we denote by `T_M(n)` the worst case run time of `M`; that is, `T_M(n) = max { t_M(w) | w ∈ Σ^n }`, where `Σ^n` is the set of all strings over `Σ` of length `n`.”
>
> “We say that `M` runs in polynomial time if there exists `k` such that for all `n`, `T_M(n) ≤ n^k + k`.”

Lean 里是 `∃ k : ℕ, ∀ n : ℕ, TM M n ≤ n ^ k + k`（`Env.RunsInPolynomialTime`）：「存在 \(k\)，使对所有 \(n\)」，\(k\) 在「对所有 \(n\)」之前。与之并排的是 `deliveryStep_official_k`（同一个交下步，同样的前提），它说的是：

1. 步里的 \(k\) 项与机器项，在每个实例上的值相同；
2. 步的公式成立，当且仅当 \(\tau=\) `polyBound x k`（即 \(\lvert x\rvert^k+k\)，`polyBound` 在 `MachineCodes.lean:196`）并且（这一步的机器在 \(\lvert x\rvert^k+k\) 步内接受 \(x\)，当且仅当 `SatNat x`），其中 \(x\) 是这一步的实例，\(k\) 与机器是这一步的 \(k\) 值与机器值；
3. 若步的公式对每个实例都成立，则（机器，\(k\)）满足 `FitsWith SatNat e k`（`Defs.lean:1825`：对每个输入 \(x\)，`acceptsWithin e x (polyBound x k) ↔ SatNat x`）；
4. 满足 `FitsWith SatNat e k`，就是对每个 cslib CNF 公式 \(\varphi\)：`acceptsWithin e (encode (encCNF φ)) ((encCNF φ).length ^ k + k) ↔ φ.Satisfiable`；
5. （存在 `e`、`k` 使 `FitsWith SatNat e k`）当且仅当 `Millennium.ClayPVersusNP`（经 `window_clay_iff`，`ComponentTheorems.lean:256`）。

读者可以把上面 Cook 的两句话，与这里的第 3、4、5 条以及 `Env.RunsInPolynomialTime` 并排读，自行核对。

*D. 候选集与官方量词结构的直接对照，不是定理。* 上面的 A、B、C 都是 Lean 定理。官方文字里没有一个叫「候选集」的对象；本文的 `SettlesAt` 里的候选集，是直接对照到官方量词结构里在「对所有输入」之前固定的那一部分，即交下步的存在见证（机器 \(e\)，\(k\)）。这个对照全文只写在这里；其他各处提到 `SettlesAt` 或共用读集时，都只指向这里：

> 候选集，对照官方在「对所有输入」之前固定的存在见证（机器 \(e\)，\(k\)）。

这个对照是把「候选集」这个词对到官方存在见证上的形式化层匹配，不是 Lean 定理，因为官方文字里没有叫候选集的对象；本文不声称它被证明。它与「写法一」同属每个形式化都有的那一层：Lean 保证命题已经被证出来，「这个命题就是原题」要由人对照陈述来确认（「写法一」也在这一层，见 §11）。有了这个对照，`deliveryStep_data_length_free` 给出：候选集不随输入长度、也不随实例变化。这一层的存在并不说明这个对照正确，只说明它不可能写成定理；本文把它单独写明，是为了让读者可以单独检验它。

**这个对照的三步依据。** 下面是论证，不是 Lean 定理；每一步都标明依据，供读者逐步核对。

*第一步：规则原文的量词次序。* Cook 的原文（C 里已并排写出）是：

> “We say that `M` runs in polynomial time if there exists `k` such that for all `n`, `T_M(n) ≤ n^k + k`.”

机器 `M` 由规则 1.1 给出，`k` 在这句话里先于「对所有 `n`」。\(\sigma_{\mathrm{SAT}}\) 的量词次序是 \(\exists e\,\exists k\,\forall x\)，与之一致。Lean 里，`deliveryStep_official_k`（`OfficialK.lean:157`）把交下步的（机器，\(k\)）对上官方的 `FitsWith` 与 `Millennium.ClayPVersusNP`（C 的第 1、3、5 条）；`deliveryStep_machine_k_fixed`（`OfficialK.lean:87`）证明，交下步里的实例变量既不出现在机器项里，也不出现在 \(k\) 项里。所以，规则原文明文写在「对所有输入」之前的数据，只有机器与 \(k\)。

*第二步：另外两种对照方式为什么不取。* 另外有两种对照方式。

（甲）把随实例变化的数据也算作候选集，即环境提供的。设有一个逐实例的选择 `S`，它定下每个实例，并且每个实例至多选一个候选。由 `selection_is_task`（`SelectionTask.lean:42`），在每个可满足的实例上，选出的那一个候选就是这个实例的解。若把它算作环境提供的，那么找出这个解的那一段计算，就没有计入任何步数。规则 1.2 里，计算是由开始格局出发的格局序列，步数是格局数减一（Cook 原文：“If the computation is finite, then the number of steps is one less than the number of configurations”，抄在 `PCNP/Environment.lean:259`；计算的定义在 `:222`），没有给任何一步留下免于计数的位置。需要明说：规则 1.2 并不禁止这样的选择存在，`selection_is_task` 也不说它不存在、不说做出它要多少步、不涉及任何机器。冲突只在于：若把它的工作算作免费供给，就会有若干计算步没有计数，与规则 1.2 里每一步都计入步数的写法不一致。

（乙）中间的对照方式：数据只随输入长度 \(n\) 变化，仍算环境提供的。规则 1.1 的机器是一个固定的组（Cook 原文：“Formally, a Turing machine `M` is a tuple `⟨Σ, Γ, Q, δ⟩`, where `Σ`, `Γ`, `Q` are finite nonempty sets …”，`Environment.lean:49`），`δ` 是一个函数，一步的动作只取决于（状态，扫描的符号）（`:59`）：同一台机器用于所有长度，其中没有「按长度换一张表」。按长度变化的数据若放进机器，就不再是同一台机器；若放在带上，就是输入，要按步计数。Lean 一侧，`deliveryStep_machine_k_fixed` 说明交下步里的实例变量不在机器项与 \(k\) 项里；在它之上，`deliveryStep_data_length_free`（`OfficialK.lean:212`；证明只用 `deliveryStep_official_k`，没有新的定义）把这一点写成对所有长度的陈述：对除实例变量之外的每一组赋值，有一对（机器 \(e\)，\(k\)），在每个实例 \(x\)（任意长度）上，机器项的值是 \(e\)，\(k\) 项的值是 \(k\)，并且这一步的公式成立，当且仅当交下的时间值等于 \(\lvert x\rvert^k+k\)，且（\(e\) 在 \(\lvert x\rvert^k+k\) 步内接受 \(x\)，当且仅当 `SatNat x`）。所以，任何只是（机器，\(k\)）这一对的函数的数据（定理里的 `G`），在所有实例、所有长度上取同一个值，而每个长度都是某个实例的长度。长度只经由两处进入这一步：窗口 \(\lvert x\rvert^k+k\)，以及 \(e\) 在 \(x\) 上的行为；这一步的公式里，除（机器，\(k\)）与实例本身之外，没有别的随长度变化的数据。需要如实说明这条定理覆盖到哪里：它是关于交下步的机器项、\(k\) 项与步的公式的定理，不涉及机器的步数，也不断言任何一端；交下步的公式里不带候选集，所以它没有证明「候选集是（机器，\(k\)）的函数」，也就没有直接证明「任意候选集都不随长度变」；把候选集对到（机器，\(k\)）上，正是 D 里的对照，按这个对照，由这条定理，候选集不随长度、不随实例变化。不取中间的对照方式，靠的是规则 1.1 的原文（同一台机器用于所有长度）加上这条定理对机器项、\(k\) 项与步的公式的结论。

*第三步：对照。* 有了第一步与第二步，候选集直接对照到官方在「对所有输入」之前固定的存在见证（机器 \(e\)，\(k\)）：这就是 D 开头的那一句。按这个对照，由 `deliveryStep_data_length_free`，候选集不随长度、不随实例变化。需要明说：这一步是形式化层的对照，不是 Lean 定理，也不声称它被证明（官方文字里没有叫候选集的对象）。第一步由规则原文与 `deliveryStep_official_k` 并排核对；第二步是按规则 1.1、1.2 的原文做的论证，不是 Lean 定理（其中（乙）一处有 `deliveryStep_data_length_free` 对交下步的数据作支撑；规则 1.2 并不禁止（甲）里的选择存在）。读者可以对这两步分别检验。

---

## 8. 方向：到达终点，就是完成任务

本节说明一个方向：到达终点就是完成任务，而写下并不等于到达终点。

「到达目标 ⇒ 完成任务」是不带前提的定理（`Audit/SettlingSetMinimum.lean`；陈述也写在 `Challenge.lean` 中）：

- `ShapeTaskDone P A S e k`（`:136`）：从形状读出的任务在机器 \(e\) 和它自己的 \(k\) 上完成，即对每个数据 \(x\)，形状的矩阵在 \(P\) 指派的 \(t\) 上成立。
- `reach_target_done`（`:149`）：对每个 \(e\)、\(k\)，若对每个 \(x\)，`acceptsWithin e x (polyBound x k) ↔ SatNat x`，则对 \(\sigma_{\mathrm{SAT}}\) 的（唯一的）分解，`ShapeTaskDone P A S e k` 成立。
- `shapeTaskDone_iff`（`:140`）：反方向也成立。所以这条定理说的正是终点是什么，不说能不能到达。
- `clay_reach_done`（`:155`）：若 `ClayPVersusNP`，则存在 \(e\)、\(k\) 完成该任务，经由官方定理 `SAT_mem_P_iff_ClayPVersusNP` 与 `SAT_mem_P_iff_exists_acceptsWithin_polyBound`。

它不是同义反复：前提说的是 cslib 的 `acceptsWithin` 与 `SatNat`，结论是对 Foundation 语法分量的求值，这些分量由唯一分解从 \(\sigma_{\mathrm{SAT}}\) 读出；两边由官方的公式正确性定理连起来（`acceptsWithinFormula_spec`、`satFormula_spec`、`polyBoundGraph_eq`，经 `σ_SAT_matrix_spec`，`SigmaSAT.lean:201`）。若分量不同，例如 \(P\) 不是时钟图，结论就会改变。定义里没有写「完成 ⇔ 前提」。

方向只有一个：到达终点 ⇒ 完成任务。反过来不成立：写下了不等于到达了终点。`firstSteps`、`taskCells`、`fitSteps` 这些格数只是任务的大小；在 3-SAT 中，每一轮写下的东西把同一个任务交给下一轮（§6.4），写下多少格都只是在朝终点走。`clay_reach_done` 也不改变两端不可推导：它说的是官方命题在自然数上成立时会怎样，不是严格 Clay 规则下的推导已经到达。

我们刻意不证「任何判定 SAT 的机器都必须写下这份拟合任务的格」。那是对每台机器运行轨迹的说法，证了它，再加上任务格数随 \(m\) 增长，就成了机器下界。链条只停在目标这一层。

---
## 9. 这一结果不是空的，以及它覆盖到哪里

**9.1 \(\top\) 可以推出。** `verumM : ClayDerivesRuleM ⊤`（`RulesM.lean:1171`；comparator 条目 `m_verumM`、`verum`）。另有 `nonconst_clayDerivesRule`（`Challenge.lean:105`）：`ClayDerivesRuleM ⊤ ∧ (Consistent 𝗣𝗔 → ¬ ClayDerivesRuleM σ_SAT)`。所以 `ClayDerivesRuleM` 不是一个处处为假的谓词。

需要说明：`ClayDerivesRuleM ⊤` 是空真地满足的。\(\top\) 的切消证明里没有交下步，也没有否定目标的步，两类受规则约束的步一步也没有（`verumM` 的证明正是由 `isVerumStep_of_stepOf` 排除这两类步）。在 `envOfSat` 中，任何一个受约束的步，其数据都取遍每个自然数（`exsData_onto`、`targetData_onto`），由 `ownKFit_none` 都不满足子句（分析：这一推论由这三条定理直接得到，没有单列成一条定理）。所以「含一个受约束的步、又满足 `ClayStepsRuleM envOfSat` 的证明」不存在；要求这样的例子，就是要求 `ownKFit_none` 不成立。\(\top\) 的可推性因此只能是空真的，这是 `ownKFit_none` 的另一面，不是定义上的空。

**9.2 在固定 \(k\) 下装得进的环境。** 在机器带着一个固定的 \(k\) 上（`OwnKFit`），下面的环境满足子句：

| 定理 | 内容 | 位置 |
|---|---|---|
| `ownK_contrast` | 2-SAT（`twoLangS` 与 `envOf2Sat`）、Horn、对偶 Horn、仿射、\(x=1\)、\(x=0\) 都满足 `OwnKFit`；3-SAT 与 NAE 都不满足 | `CompositeChain.lean:298`；`Challenge.lean:3391` |
| `valid_ownK` | 完整的 0-valid、1-valid 类满足 `OwnKFit` | `CandidateObstacle.lean:145`；`Challenge.lean:3514` |
| `ownKFit_of_bound` | 最小判定集不超过 \(m+2\) 的环境，在某个固定的 \(k\) 上满足子句 | `RulesM.lean:1124` |
| `exists_k_quad` | 存在 \(k_0\)，对每个 \(k\ge k_0\) 与每个 \(n\)，\((n+1)(n+2)\le n^k+k\)；\(k_0\) 是存在量词，不是任何定理的前提 | `RulesM.lean:831` |

需要说明两点。其一，这里的计数只数要读的候选；环境的运算作用的过程不另计格。其二，\(k=0\) 的情形另有记录：在 \(k=0\) 时，\(m\ge 2\) 的数据在 2-SAT 的环境里也装不下（`fitRuleM_k_zero_blocked`，`RulesM.lean:1061`；`envOf2Sat_k_zero_blocked`，`Wiring.lean:142`）。子句问的是「存在一个固定的 \(k\)」，不会只在 \(k=0\) 上评估 2-SAT。

**9.3 在固定 \(k\) 下装不进的环境。** 3-SAT 与 NAE：它们的最小判定集是指数大小（`envOfSat_expKept`、`nae_expKept`），在每一个固定的 \(k\) 下都有数据使规则不成立（`nae_blockedM`、`threeSAT_blockedM`，`CompositeChain.lean:229, :232`；`ownK_contrast`）。装不进的原因不是 \(k\) 的取值，而是步骤的数据取遍每个自然数。就 3-SAT 而言，起作用的是不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式），\(n\) 单独变大不够（§6.5）。

**9.4 形状相同、环境不同的句子，在同一规则下推得出。** 同一规则作用在与时间层级结论形状相同、却没有读到约束结构的句子上，并不使它不可推导。`diagTH_transfer_uncond`（`Audit/PAOff.lean:133`）：`ClayDerivesOf envOfFormulaP ρDiagTH (∼σOf ρDiagTH)`，没有任何前提；其中 `∼σOf ρDiagTH` 在 \(\mathsf{PA}\) 内部纯语法地推出（`PA_not_σOf_TH`，`PAOff.lean:130`）。`ClayDerivesOf`（`Audit/Diag.lean:42`）是同一规则对一般的一元公式 \(\rho\) 的写法，除窗口谓词 \(\rho\) 作为参数外与 `ClayStepsRuleM` 逐字相同，两个子句都是 `OwnKFit`（`Diag.lean:32`）。同一写法下，\(\sigma_{\mathrm{SAT}}\) 两端仍不可推导（`chain_fixed`，`Challenge.lean:135`）。需要说明一点：在迁移定理里，交下步的子句是空真满足的，因为那些切消证明里没有这样的步（子公式性质）。这一部分的构造见附录 A.3。

---

## 10. 常见疑问

**问 1：式子一直在规则中循环，为什么不能判定为 \(P\neq NP\)？**

答：循环是目标交下的任务按规则走下去的样子，不是「做不到」的结论。要把循环说成 \(P\neq NP\)，必须先证明所有机器都做不到，而那就是 \(P\neq NP\) 本身，本文不证明它。链条证明的是另一件事：目标要求这个任务，每一轮读到的都是同一个任务（`roundCands_same`、`lossAt_same`），3-SAT 里不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式），所以没有最后一轮（`fitCountM_top`、`no_last_round_target`）。另一端也到不了：否定目标一端，在否定目标的 \(\exists\) 步上受同一个要求约束（§7.2）。所以结论是两端都不可推导，不是某一端为真。

**问 2：第一步压缩完不成，为什么不能判定为 \(P\neq NP\)？**

答：「第一步装不进去」不是前提，也不是对机器的断言。它是关于任务格数的算术事实：在 3-SAT 的环境里，每个固定的 \(k\) 下都有数据，使第一步任务的格数大于 \(n^k+k\)（`exists_datum_past`、`fitSteps_gt_envOfSat`）。这件事在官方命题 `ClayPVersusNP` 成立的前提下也照样成立（`loss_under_clay`，§5.3），所以它不依赖 P 与 NP 的答案，更不是 \(P\neq NP\) 的假设。第一步没装进去，只是说这份计算量中没被环境装进上限的部分交给下一轮，即第二次压缩。有没有机器能完成它，主链不问。

**问 3：这是不是机器下界？**

答：不是。链条里没有一条定理说「某台机器做不到」或「每台机器都慢」。所有计数（`firstSteps`、`taskCells`、`fitSteps`）都是任务的大小，定义里没有机器；`fitSteps_eq` 说的是写出 \(C\) 格的计算最少需要的步数，取最小值时一切机器都在考虑之内。我们刻意不证「任何判定 SAT 的机器都必须写下这份拟合任务的格」，因为证了它就是机器下界。方向是「到达目标 ⇒ 完成任务」，不是「必须写下」，写下不等于到达终点；这一方向是不带前提的定理 `reach_target_done`（§8），它对每台机器都成立，不需要「有机器到达」作前提。

**问 4：为什么唯一的前提是 \(\mathsf{PA}\) 一致？**

答：`chainO`（以及 `chainM`）的类型里只有 `Entailment.Consistent 𝗣𝗔` 这一个前提（§1），公理只有 `propext`、`Classical.choice`、`Quot.sound`。规则 1.1–1.3 是定义的内容，不是前提；「需要第二次压缩」、「没有最后一轮」、「算完」都是推出的定理。\(\mathsf{PA}\) 一致只用在一处：保证切消证明里确实有交下步或否定目标的步（`deliveryStep_access`、`descent_ne_target`）。如果 \(\mathsf{PA}\) 不一致，任何句子都推得出，「推得出」与「推不出」就没有区别。

**问 5：万一捷径根本不做压缩呢？**

答：损耗由目标给出，不由捷径的方法给出。任务格数是所有判定集上的最小值（`firstSteps_min`），损耗只依赖数据、环境与上限（`lossD`），对任何路线都相同，包括什么压缩也不做的路线。能不能装进上限，只看环境的结构。

**问 6：多项式时间也随着 \(n\) 长大，损耗变大时上限也变大，为什么装不进？**

答：第一，\(n^k+k\) 什么也不压缩，它只是固定的上限，\(k\) 对每台机器只定一次。第二，上限变大，只是能多数几个 1 bit 的格，并没有给出把候选合起来的运算；把候选合起来只来自环境的结构（`spaceMerges_iff_foldsBack`），3-SAT 只有投影（`envOfSat_pol_iff`）。第三，损耗不是 \(n\)：装得下 \(n\)，不等于装得下这份计算量。在每个固定的 \(k\) 下，结论都由 `exists_datum_past` 给出。

**问 7：你们的规则是不是把任务强行写成了「全部展开」的计数？**

答：对任意机器，这个计数不是机器要跑的步数。下面只列 Lean 中已有的事实。

- `SettlesAt` 用的是一个共用的读集（即候选集对照到官方的存在见证，这是 §7.10 D 的对照，不是定理），并且只用环境自己的运算去闭合。在 3-SAT 里，这样的读集只能是全体 \(\{0,1\}^m\)（`settlesAt_envOfSat_iff`，`LossTheorem.lean:91`），所以第一步的格数是 \((m+1)\cdot 2^m\)（`firstSteps_envOfSat`，`RulesM.lean:808`）。
- 这个计数是目标在环境中的要求。它约束的是推导步（`ClayStepsRuleM` 要求 `OwnKFit`，§3.6），不是机器的步。
- 没有任何一条定义要求机器枚举 \(2^m\) 个赋值，也没有机器下界（问 3）。
- 在 `chainK` 里，机器的读集在 `ptCons t` 上是单个候选 \(\{t\}\)，搜索的问题数不超过编码长度 \(n\)（`chainJ` 里恰好问 \(m\) 个，§7.9）。不全部展开的捷径，本身就在模型里。
- 随实例变化的这条路，落在必须完成的任务里（`selection_decomp`：`S cs \ C ⊆ compTaskI C 0`，§7.10 B）：`chainK` 说明，环境自己供不出来的任务每一轮相同、不空，并且落在这台机器的读集里（§7.9）。

---

## 11. 现状：定义只含官方规则与 \(\mathsf{PA}\)

除每个形式化都有的那一层（本文在这一层里明写两处对照：「写法一」，以及候选集对照到官方的存在见证，§7.10 D）之外，定义里只有官方规则 1.1–1.3 和 \(\mathsf{PA}\)，每一个分量都由一条定理逐项与一个官方定义或标准对象匹配（其中 `SettlesAt`、`taskCells`、`firstSteps` 的对应定理只针对 3-SAT 的环境 `envOfSat`，见表后）：

| 分量 | 官方或标准对象 | 定理 | 位置 |
|---|---|---|---|
| 题目 | 官方的 `ClayPVersusNP` | `step1_official`、`neg_sigma_SAT_models` | `Challenge.lean:57, :147` |
| \(\sigma_{\mathrm{SAT}}\) 的形状与数据 | Cook 的写法；Foundation 的语法 | `σ_SAT_shape`、`shape_unique`、`targetData_from_shape`、`exsData_from_shape` | `SettlingSetMinimum.lean:79, :81, :111, :123` |
| 闭包与判定 | 标准的多态闭包 | `clo_iff_closure` | `Adequacy.lean:23` |
| 任务格数 | 对判定集取最小值 | `firstSteps_min`、`firstSteps_settle` | `SettlingSetMinimum.lean:27, :31` |
| 候选的比特编码 | cslib 的 `encFintype`；任意单射编码 | `encFintype_minmax`、`exists_long_code` | `SettlingSetMinimum.lean:181, :169` |
| 判定格 | 规则 1.1；cslib 的 `encBool` | `verdictCells_eq_one` | `RulesM.lean:592` |
| 拟合计算的步数 | Cook 的 `Env.TuringMachine`，规则 1.2、1.1、1.3 | `fitSteps_eq`、`loss_zero_iff_fitSteps`、`ownKFit_iff_env` | `RunPremiseRemoved.lean:99, :106, :120` |
| 窗口子句 | 官方对象上 Clay 1.3 的 \(\exists k\) | `clauses_official` | `Adequacy.lean:94` |
| 环境 | 由 \(\sigma_{\mathrm{SAT}}\) 读出，只有投影 | `envOfSat_pol_iff`、`envOfSat_between` | `Wiring.lean:101, :106` |
| 推导对象 | \(\mathsf{PA}\) 的切消证明；每个可证句子都有切消证明 | `clayDerivesRuleM_iff_cutFree`、`provable_cutFree` | `SettlingSetMinimum.lean:212, :218` |
| 到达目标即完成任务 | 官方的 `acceptsWithin`、`SatNat`、`ClayPVersusNP` | `reach_target_done`、`shapeTaskDone_iff`、`clay_reach_done` | `SettlingSetMinimum.lean:149, :140, :155` |
| 每个候选的格数 | cslib 的 `encFintype`、`encBool` | `candTotalCells_official`、`candCells_official` | `CandidateCells.lean:28, :22` |
| 受约束的 \(\exists\) 步与窗口，写在官方对象上 | Cook 的 `Env.TuringMachine`；规则 1.3 | `clayStepsRuleM_official`、`clayDerives_sat_official`、`clayDerives_negSat_official`、`official_window_none` | `ComponentTheorems.lean:277, :303, :313, :324` |
| \(\exists\) 步的公式 | \(\sigma_{\mathrm{SAT}}\) 的三个官方分量 | `accessForm_official`、`negTargetBody_official`、`deliveryStep_official`、`targetStep_official`、`components_official` | `ComponentTheorems.lean:354, :383, :400, :425, :443` |
| 往返的计数与窗口 | cslib 的 `encCNF`；规则 1.3 | `count_official`、`window_exceeded`、`window_covers`、`race_official` | `StepsRuleIff.lean:126, :132, :154, :160` |
| 环境供不出来的任务 | 环境与目标 | `firstSteps_cannot_supply`、`stepsRuleM_envOfSat_iff` | `StepsRuleIff.lean:48, :28` |
| 共用读集定下目标（在 `envOfSat` 里；「共用」即候选集对照到官方的存在见证，这是 §7.10 D 的对照，不是定理） | cslib 的 CNF 公式与 `CNF.eval`；\(\sigma_{\mathrm{SAT}}\) 的 `SatNat` | `settlesAt_official` | `OfficialMatch.lean:60` |
| 任务格数（在 `envOfSat` 里） | cslib 的 `encFintype`、`encBool` 编码长度之和的最小值 | `taskCells_official` | `OfficialMatch.lean:75` |
| 第一步与规则 1.3 的窗口（在 `envOfSat` 里） | 官方 `Env.TuringMachine` 的格数与步数 `Env.tM`；规则 1.3 | `firstSteps_official` | `OfficialMatch.lean:110` |
| 交下步的 \(k\) 与机器，定在 \(\forall x\) 之前 | \(\sigma_{\mathrm{SAT}}\) 的量词次序 \(\exists e\,\exists k\,\forall x\)；官方的 `FitsWith`、`Millennium.ClayPVersusNP` 里的（机器，\(k\)）；Cook 的规则 1.3 | `deliveryStep_k_fixed`、`deliveryStep_machine_k_fixed`、`deliveryStep_official_k` | `DeriveShared.lean:27`；`OfficialK.lean:87, :157` |
| 交下步的机器与 \(k\)（以及只依赖它们的数据）不随实例与输入长度变化 | `σ_SAT` 的量词次序；官方的 `FitsWith`；规则 1.1 的一台机器；Cook 的规则 1.3 | `deliveryStep_data_length_free` | `OfficialK.lean:212` |
| 按候选求和的编码长度 | cslib 的 `encFintype`、`encBool`、`encList` | `fixedWidth_pairs`、`encList_pairs_length`、`taskCells_fixedWidth`、`taskCells_encList` | `DeriveShared.lean:83, :124, :153, :178` |

**三个定义的官方对应定理，与它们的范围。** `SettlesAt`、`taskCells`、`firstSteps`（「最少的、共用的、定下目标的读集」；「共用」即候选集对照到官方的存在见证，这是 §7.10 D 的对照，不是定理）各有一条对应定理：`settlesAt_official`、`taskCells_official`、`firstSteps_official`（`OfficialMatch.lean:60, :75, :110`，§7.5）。它们的陈述里只出现 cslib 的 CNF 公式、cslib 的求值与编码长度、\(\sigma_{\mathrm{SAT}}\) 的谓词与官方 `Env` 机器的步数，不再出现我们自己的定义（`firstSteps_official` 的陈述对任意官方 `Env` 机器量化，`writerTM` 只在证明里作见证，不是判定机器；见 §7.5）；`settlesAt_official` 也不是展开定义就能得到的（反方向要为每个候选构造只有这一个解的 CNF 公式）。需要说明两点：（一）三条都只针对 3-SAT 的环境 `envOfSat`，不是对一般环境 \(\Gamma\) 的陈述；`ClayDerivesRuleM` 只用这一个环境，`chainO` 也只用它。（二）在 `envOfSat` 里，能定下目标的候选集只有全体 \(\{0,1\}^m\)，所以 `taskCells_official` 里的最小值实际上取在唯一一个允许的集合上。`chainO` 的证明用到这三个定义（`SettlesAt` 出现在 `fit_reads_proper_subset` 里）；其中 `SettlesAt` 作为 Lean 定义（`RulesM.lean:312`）本身不含机器与 \(k\)；它与 §7.10 D 里的对照的联系是 `shared_iff_settlesAt`、`deliveryStep_shared_iff_settlesAt`（按这个对照，只依赖在 \(\forall x\) 之前定下的值的候选集，与 `SettlesAt` 等价），再经 `settlesAt_official`、`deliveryStep_official_k` 逐项与官方定义匹配，所以主链用到的就是这同一个对照，没有另一个；这三条对应定理不改变 `chainO` 的陈述与证明；\(k\) 与 \(n\) 的往返定理（§7.7）不用它们。

**按候选求和与官方编码。** 第一步的格数按候选求和：每个候选记 \(m+1\) 格（候选本身按 cslib 的有限类型编码 `encFintype` 占 \(m\) 位，它的判定按 `encBool` 占 1 位），对所取的候选集求和。这个和与官方编码的关系如下。若把各对（候选，判定）的 cslib 编码按固定宽度直接首尾相接，所得编码是单射的，其长度恰好等于这个和；在能定下目标的候选集上取最小值，恰好是 `taskCells`，即 \((m+1)\cdot 2^m\)。若改用 cslib 自带的列表编码 `encList`（每个元素加分隔，并把每对的首分量加倍），长度是每对 \(4m+5\) 位，即 4 倍的和再加上对数；它在定下目标的候选集上的最小值是 \((4m+5)\cdot 2^m\)，介于 `taskCells` 与 \(5\cdot\)`taskCells` 之间。因此「恰好相等」只对定宽拼接成立；换用 cslib 列表编码只差一个不超过 5 的常数因子，不改变随 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式）时的量级：对任何不小于 \((m+1)\cdot 2^m\) 的计数（特别是 cslib 列表编码的最小长度），与窗口 \(n^k+k\) 的往返关系照样成立（§7.7）。最后要说明两点。其一，这个和是在一个共用的候选集上求的，所以它依赖「共用读集」这一对照，即候选集对照到官方的存在见证，这是 §7.10 D 的对照，不是定理；在交下步中，机器项和 \(k\) 项都已证明定在 \(\forall x\) 之前，并与官方的（机器，\(k\)）对应（§7.10）。其二，这个和与任何判定机器的步数 \(t_e\) 之间没有定理相连，这是有意的：把它写成「判定机器的步数不少于这个和」就成了机器下界，本文不给任何机器下界。

**「证明通过内核」与「没有人为定义」分开报告。** 前者是 §12 的内容。后者：\(k\) 与 \(n\) 的往返定理没有新定义，用到的 `varC`、cslib 的 `encCNF` 都有官方对应；`DeriveShared.lean`、`SelectionTask.lean`、`OfficialK.lean` 里新增的 18 条定理（§7.7、§7.10）也没有新定义。整个形式化是否没有人为定义，要以定义的选择是否都已写成定理为准；`SettlesAt`、`taskCells`、`firstSteps` 现在各有对应定理，但只针对 `envOfSat`（上一段）。在这个意义上，本文能说的是：除每个形式化都有的那一层（Lean 定义是否就是原文的意思，要由人对照原文确认；本文在这一层里明写两处对照：下面对「写法一」的说明，以及把候选集直接对照到官方的存在见证，§7.10 D）之外，定义里只有官方规则 1.1–1.3 和 \(\mathsf{PA}\)，各个分量由定理逐项与官方定义或标准对象匹配（`SettlesAt`、`taskCells`、`firstSteps` 的对应定理只针对 `envOfSat`）。本文不说比这更多。

第一项不是定理的，是「定义就是定义」：任何形式化都要先写定义，定义本身不是定理。这不是本形式化特有的缺口。

另有一项同样不是 Lean 定理，也不能是：「Clay 题目的意思就是写法一」，即计数是规则 1.1–1.3 对推导步的要求。它是对官方文字的理解，由本文按规则论证（§7.4）。它属于上面说的每个形式化都有的那一层（Lean 定义是否就是原文的意思，要由人对照原文确认），不是第二句读法。本文在这一层里明写的对照有两处：这一处（写法一）和 §7.10 D 里把候选集直接对照到官方存在见证的那一处；除此之外没有别的。Lean 能证明的是与它相邻的事实：写法二（「计数装得进 ⇔ \(P=NP\)」）本身就等于断言 \(P\neq NP\)（`reading2_iff_not_clay`），以及计数装不进这一点在 `ClayPVersusNP` 成立与不成立时都一样（`count_indep_answer_exs`、`count_indep_answer_target`，二者是 `ownKFit_none` 的直接推论）。

把「共用读集」（候选集）直接对照到官方存在见证的那个对照同样不是 Lean 定理，也不能是；它只写在 §7.10 的 D，规则 1.3 的原文与对应的 Lean 对象 `deliveryStep_official_k` 并排写在 §7.10 的 C。

两条脚注，主链都用不到，写在这里只是说明：

1. `candKey` 这个序只给最小判定集起一个确定的名字，没有任何计数依赖它（`keptCands_canonical`、`settleCard_eq`）。
2. cslib 单带图灵机上「\(C\) 步就够」的上界没有形式化：cslib 要求结束时读头回到输出的最左端，需要多一步的构造。主链用的是 Cook 的 `Env.TuringMachine`，那里由 `fitSteps_eq` 给出正好 \(C\) 步；cslib 上已证的是「至少 \(C\) 步」（`fitStepsCslib_ge`）。

前提只有 `hCon`。公理只有 `propext`、`Classical.choice`、`Quot.sound`；`sorry` 只出现在陈述文件 `Audit/Challenge.lean` 中。6 个内核全部接受（§12）。刻意不证的有两条：任何判定 SAT 的机器都必须完成这一拟合（那是机器下界）；`ClayDerivesRuleM` 与任意 \(\mathsf{PA}\) 可证性等价（那样结论就成了「\(\mathsf{PA}\) 推不出 \(\sigma_{\mathrm{SAT}}\)」，本文不主张）。

---
## 12. 独立核验，以及如何复核

我们采用与近期黎曼猜想 Lean 证明审查相同的机制，并希望读者自行复核。这一节分三部分：12.1 证明通过内核；12.2 如何复核；12.3 排中律（分开报告）。「没有人为定义」不在这一节报告，见 §11。

**12.1 证明通过内核。**

- **工具。** Lean `v4.37.0-rc1`（`lean-toolchain`）下的 `lake comparator --paranoid --json`，在沙箱中运行（报告中 `sandboxed: true`）。
- **配置。** challenge 模块 `Audit.Challenge` 写下全部陈述，证明都是 `sorry`；solution 模块 `Audit.Solution` 陈述逐字相同，证明调用 `PCNPStep2` 中的定理。允许的公理只有 `propext`、`Quot.sound`、`Classical.choice`（`comparator.json` 的 `permitted_axioms`）。
- **本提交（分支 `main` 的根提交 `6e59531`）。** 在这个提交的树上：`lake build` 构建全部 90 个 `Audit.*` 模块，以及 `PCNPBridge`、`Millennium`、`MillenniumBridge`、`PCNPStep2`、`PnpLean`，退出码 0；`lake comparator --paranoid --json`：judgement accepted，13 项全部 success：`resolve_dependencies`、`build_challenge`、`build_solution`、`export_challenge`、`export_solution`、`compare_statements`、`check_axioms`，以及 6 个内核：
  - Lean 默认内核、Lean paranoid 内核、nanoda：success；
  - lean4lean：checked 32347 declarations；
  - con-leche：accepted 32350 declarations（--verified）；
  - con-ron：accepted 32350 declarations（--verified）。

  定理名共 1365 个（`comparator.json` 的 `theorem_names`），与 `Challenge.lean`、`Solution.lean` 和运行报告里的名字一致。`permitted_axioms` 只有 `propext`、`Quot.sound`、`Classical.choice`，`check_axioms` success；`chainO`、`verumM`、`deliveryStep_data_length_free` 的 `#print axioms` 都只有这三个公理。构建中的 `sorry` 只在 `Audit/Challenge.lean` 中（`Defs.lean` 里只是注释文字）；`checks/` 与 `archive-detours/` 里的草稿不参与构建。
- **材料。** comparator 配置 `comparator.json`；运行报告、构建日志与公理检查的输出均已保存。

**12.2 如何复核。** 在 `6e59531` 的检出上运行 `lake comparator --paranoid`，查看 6 个内核的结果；对照 §13 的表与 §11 的对照表阅读 `Audit/Challenge.lean` 的陈述（主线条目在 `section NewRulesStatements` 至 `section SettlingSetMinimumD`，第 2901–3846 行；`ReadingOne.lean` 的 10 条在 `section ReadingOne`，第 3849–3882 行；`ComponentTheorems.lean` 至 `StepsRuleIff.lean` 的条目从 `section ComponentTheorems` 起，第 3884–4830 行，例如 `x_chainO` 在第 4789 行）；`#check @PCNPStep2.chainO` 可直接看到它唯一的前提。文件末尾依次是 `section OfficialMatch`（第 4832–4847 行；`x_settlesAt_official` 在第 4835 行，`x_shortcut_task_as_m_grows` 在第 4844 行）、`section DeriveShared`、`section SelectionTask`、`section OfficialK`（第 4849–4916 行；`x_deliveryStep_k_fixed` 在第 4852 行，`x_deliveryStep_official_k` 在第 4910 行，`x_deliveryStep_data_length_free` 在第 4913 行）。

**12.3 排中律（分开报告）。** 经典的 Clay 环境只是允许使用排中律，并不要求使用它。下面把我们自己脚本里被到达的显式经典步骤，与继承自库的公理分开写出；两者的数字取自对各定理依赖的检查，往返定理那一行另外重新运行过一次。

(a) **我们自己脚本中被到达的显式经典步骤。**

- `chainO`：8 处，都在既有的文件里：`RulesM.lean` 的 `leastSets`、`coverCard`、`leastSets_nonempty`、`coverCard_le`、`minCover_spec`（`Classical.propDecidable`）与 `lossD_eq_zero_iff` 的一个辅助证明（`Classical.propDecidable`），经 `OwnKFit`、`ownKFit_iff` 到达；以及 `deliveryStep_access`、`descent_ne_target`（`Classical.choice`、`Classical.propDecidable`）。`NeverEmptyEnds.lean` 本身 0 处（`Nat.not_lt` 用的是自然数序的可判定性，不是排中律）。
- `settling_task_empty`、`settling_full_of_never_empty`、`fit_reads_proper_subset`：0 处。`ownKFit_none_via_open`：6 处（上面 `RulesM.lean` 的那六处）。
- \(k\) 与 \(n\) 的往返定理 `count_official`、`window_exceeded`、`window_covers`、`race_official`、`race_official_and_rounds`：全部 0 处。
- `firstSteps_cannot_supply`：0 处；`stepsRuleM_envOfSat_iff`：6 处（同上）。
- `OfficialMatch.lean` 里新增的 `settlesAt_official`、`taskCells_official`、`firstSteps_official`、`shortcut_task_as_m_grows`：新证明脚本里没有显式的经典步骤（没有 `classical`、`by_cases`、`Classical.*`）。`shortcut_task_as_m_grows` 的证明项里出现一处 `Decidable.byContradiction`，它由 `omega` 在自然数不等式上生成，是可判定的情形，不是排中律的排除步骤。这一条只数新证明脚本本身；它们调用的既有定理是否经过上面列出的那些步骤，本文没有对这四条重新做依赖检查。被调用的既有引理与库带来的 `Classical.choice` 只作信息，见下面 (b)。
- `DeriveShared.lean`、`SelectionTask.lean`、`OfficialK.lean` 里新增的、除 `deliveryStep_data_length_free` 之外的 17 条：新证明脚本里显式的经典步骤只出现在 `deliveryStep_machine_k_fixed`（`OfficialK.lean:87`）一条里，共两处：一处 `classical`（`OfficialK.lean:93`），只为 `family_or_drop` 要求的可判定性实例（`DecidablePred`）；一处对一个 `Nonempty` 取 `Classical.choice`（`OfficialK.lean:149`），写法与已有的 `deliveryStep_access` 相同。其余新证明里没有显式的 `classical`、`by_cases`、`Classical.*`。另有几处 `Decidable.byContradiction` 出现在证明项里：`race_of_ge`、`race_official_encList`、`fixedWidth_pairs`、`taskCells_encList`，都由 `omega` 在自然数不等式上生成，是可判定的情形，不是排中律的排除步骤。这一条只数新证明脚本本身；它们调用的既有定理是否经过上面列出的那些步骤，本文没有对这 17 条重新做依赖检查。被调用的既有引理与库带来的 `Classical.choice` 只作信息，见下面 (b)。
- `OfficialK.lean` 末尾新增的 `deliveryStep_data_length_free`：证明脚本里没有显式的 `classical`、`by_cases`、`Classical.*`，证明项里（`#print` 核对）也没有 `Decidable.byContradiction`、`Classical.*`；它只调用 `deliveryStep_official_k`，经它继承 `deliveryStep_machine_k_fixed` 里上面列出的两处显式经典步骤，那是被调用的既有定理里的，只作信息。
- 这些步骤都不是「\(=\) 与 \(\neq\) 必有一方，\(\neq\) 被排除，所以 \(=\)」那样的排除法（§7.8）；我们的证明没有走那一步。

(b) **继承自 Mathlib 与 cslib 的（仅作信息）。** 上面各条定理的 `#print axioms` 都是 `[propext, Classical.choice, Quot.sound]`。这部分与我们的推导本身无关，我们不需要把每一处库里的排中律都清掉。

---

## 13. 各节与 Lean 定理对照

| 节 | 结论 | Lean 定理 | 实现位置 | comparator 条目 |
|---|---|---|---|---|
| §2 | σ_SAT 就是官方命题；否定是官方命题的否定 | `nat_models_σ_SAT_iff`、`nat_models_neg_σ_SAT_iff` | `SigmaSATModels.lean:40, :47` | `step1_official`（`Challenge.lean:57`）、`neg_sigma_SAT_models`（`:147`） |
| §2.2 | 形状与唯一分解；数据由分解读出 | `σ_SAT_shape`、`shape_unique`、`readT_poly`、`targetData_from_shape`、`exsData_from_shape` | `SettlingSetMinimum.lean:79, :81, :99, :111, :123` | `x_σ_SAT_shape` 等，`Challenge.lean:3774–3782` |
| §3.2 | 每个候选 \(m+1\) 格；编码宽度最小 | `candCells_eq`、`verdictCells_eq_one`、`candTotalCells_eq`、`encFintype_minmax`、`exists_long_code` | `RulesM.lean:600, :592, :608`；`SettlingSetMinimum.lean:181, :169` | `m_candCells_eq`（`:3192`）、`m_candTotalCells_eq`（`:3195`）、`x_encFintype_minmax`（`:3804`） |
| §3.3 | 闭包是标准闭包；任务格数取最小值 | `clo_iff_closure`、`firstSteps_min`、`taskCells_eq`、`settleCard_eq`、`keptCands_canonical` | `Adequacy.lean:23`；`SettlingSetMinimum.lean:27`；`RulesM.lean:666, :652`；`SettlingSetMinimum.lean:47` | `x_clo_iff_closure`（`:3676`）、`x_firstSteps_min`（`:3753`） |
| §3.3 | 读这些候选就判定了每个实例 | `kept_settles`、`kept_settles_cnf`、`satEnv_kept_settles` | `RulesM.lean:682`；`Wiring.lean:67, :88` | `x_kept_settles`（`:3527`）等 |
| §3.4 | 拟合计算的步数，不带运行前提 | `fitSteps_eq`、`loss_zero_iff_fitSteps`、`ownKFit_iff_env`、`cells_le_tM` | `RunPremiseRemoved.lean:99, :106, :120`；`CellsOnMachine.lean:58` | `x_fitSteps_eq`（`:3651`）等 |
| §3.6 | 两个子句是 Clay 1.3 的 \(\exists k\) | `clauses_official`、`exsData_onto`、`targetData_onto` | `Adequacy.lean:94`；`RulesM.lean:1140, :1136` | `x_clauses_official`（`:3706`） |
| §3.7 | 推导对象是 PA 的切消证明 | `clayDerivesRuleM_iff_cutFree`、`provable_cutFree` | `SettlingSetMinimum.lean:212, :218` | `:3816, :3819` |
| §4.1 | 3-SAT 只有投影 | `envOfSat_pol_iff`、`envOfSat_between`、`pol_threeSAT_proj` | `Wiring.lean:101, :106`；`Defs.lean:1736` | `x_envOfSat_pol_iff`（`:3608`） |
| §4.2 | 各类的最小判定集 | `kept_classes`、`settleCard_envOfSat`、`envOfSat_settles_unique`、`nae_expKept` | `CandidateObstacle.lean:135`；`SettlingSetMinimum.lean:38`；`Adequacy.lean:53`；`CompositeChain.lean:171` | `x_kept_classes`（`:3511`）、`x_settleCard_envOfSat`（`:3762`） |
| §5 | 损耗与第二次压缩 | `lossD_eq_zero_iff`、`lossD_envOfSat`、`round_entered_iff`、`loss_requires_second`、`loss_under_clay` | `RulesM.lean:893, :898, :909, :984`；`CompositeChain.lean:222` | `m_lossD_eq_zero_iff`（`:3088`）、`m_loss_under_clay`（`:3142`） |
| §6.1 | 算完是推出的定理 | `fitRuleM_iff`、`fitCountM_top` | `RulesM.lean:947, :929` | `m_fitRuleM_iff`（`:3106`）、`m_fitCountM_top`（`:3103`） |
| §6.2 | 小 \(n\) 直接装进去 | `small_datum_done`、`n_one_done` | `RulesM.lean:961, :973` | `:3109, :3112` |
| §6.3 | 固定 \(k\)，数据取遍每个自然数 | `exists_datum_past`、`fitRuleM_none`、`ownKFit_none`、`fitSteps_gt_envOfSat` | `RulesM.lean:143, :1045, :1131`；`RunPremiseRemoved.lean:128` | `m_exists_datum_past`（`:3010`）、`x_ownKFit_none`（`:3382`） |
| §6.4 | 没有最后一轮 | `roundCands_same`、`lossAt_same`、`rounds_same_of_among`、`no_last_round_target` | `RulesM.lean:638, :904, :990`；`CompositeChain.lean:329` | `x_roundCands_same`（`:3297`）、`m_no_last_round_target`（`:3145`） |
| §7.1 | 两端都不可推导，\(\top\) 推得出（主链） | `chainO`、`verumM`、`chainT` | `NeverEmptyEnds.lean:79`；`RulesM.lean:1171`；`NeverEmptyBridge.lean:60` | `x_chainO`（`Challenge.lean:4789`）、`m_verumM`（`:3151`）、`x_chainT`（`:4769`） |
| §7.2 | 主链的推理路径 | `settling_task_empty`、`settling_full_of_never_empty`、`fit_reads_proper_subset`、`ownKFit_none_via_open`、`nextRound_same_open`、`compTaskI_open`、`compTaskI_iff_target` | `NeverEmptyEnds.lean:29, :37, :44, :68`；`NoLastRound.lean:24`；`RequiredTask.lean:106, :100` | `x_settling_task_empty`（`:4777`）、`x_settling_full_of_never_empty`（`:4780`）、`x_fit_reads_proper_subset`（`:4783`）、`x_ownKFit_none_via_open`（`:4786`）、`x_nextRound_same_open`（`:4737`）、`x_compTaskI_open`（`:4465`） |
| §7.2 | 较早的路线（保留）：两端都不可推导 | `chainM` | `RulesM.lean:1161` | `m_chainM`（`:3148`）、`chain`（`:81`） |
| §7.5 | 与官方对象的对应 | `candTotalCells_official`、`candCells_official`、`clayStepsRuleM_official`、`clauses_official`、`clayDerives_sat_official`、`clayDerives_negSat_official`、`official_window_none` | `CandidateCells.lean:28, :22`；`ComponentTheorems.lean:277`；`Adequacy.lean:94`；`ComponentTheorems.lean:303, :313, :324` | `x_candTotalCells_official`（`:3546`）、`x_candCells_official`（`:3543`）、`x_clayStepsRuleM_official`（`:3962`）、`x_clauses_official`（`:3706`）、`x_clayDerives_sat_official`（`:3965`）、`x_clayDerives_negSat_official`（`:3968`）、`x_official_window_none`（`:3971`） |
| §7.5 | \(\exists\) 步的公式由官方分量构成 | `accessForm_official`、`negTargetBody_official`、`deliveryStep_official`、`targetStep_official`、`components_official` | `ComponentTheorems.lean:354, :383, :400, :425, :443` | `x_accessForm_official`（`:3977`）、`x_negTargetBody_official`（`:3983`）、`x_deliveryStep_official`（`:3986`）、`x_targetStep_official`（`:3989`）、`x_components_official`（`:3992`） |
| §7.5 | 环境供不出来的任务；`ClayStepsRuleM` 在 `envOfSat` 下的写法 | `firstSteps_cannot_supply`、`stepsRuleM_envOfSat_iff` | `StepsRuleIff.lean:48, :28` | `x_firstSteps_cannot_supply`（`:4800`）、`x_stepsRuleM_envOfSat_iff`（`:4797`） |
| §7.5、§11 | `SettlesAt`、`taskCells`、`firstSteps` 在 `envOfSat` 里的官方对应 | `settlesAt_official`、`taskCells_official`、`firstSteps_official` | `OfficialMatch.lean:60, :75, :110` | `x_settlesAt_official`（`Challenge.lean:4835`）、`x_taskCells_official`（`:4838`）、`x_firstSteps_official`（`:4841`） |
| §7.6、§7.7 | 规则 1.3 的计数；\(k\) 与 \(n\) 的往返（侧面印证，0 次排中律） | `count_official`、`window_exceeded`、`window_covers`、`race_official`、`race_official_and_rounds` | `StepsRuleIff.lean:126, :132, :154, :160, :176` | `x_count_official`（`:4815`）、`x_window_exceeded`（`:4818`）、`x_window_covers`（`:4821`）、`x_race_official`（`:4824`）、`x_race_official_and_rounds`（`:4827`） |
| §7.8 | 两端不对称与排中律 | 没有单独的定理：`chainO` 只用 `hCon`；`race_official` 用 0 次排中律 | （见 §7.2、§7.7、§12.3） | — |
| §7.9 | 设任意机器或判定器拟合 3-SAT（前提）：每一轮的任务相同、不空，并落在读集里；`chainK` 与 \(m\) 增长合成一条 | `chainK`、`chainJ`、`shortcut_task_as_m_grows` | `SearchMachine.lean:309`；`SearchFromDecision.lean:444`；`OfficialMatch.lean:139` | `x_chainK`（`Challenge.lean:4682`）、`x_chainJ`（`:4593`）、`x_shortcut_task_as_m_grows`（`Challenge.lean:4844`） |
| §7.10 | 交下步里 \(k\) 与机器定在 \(\forall x\) 之前；这一对对上官方的（机器，\(k\)）；按 §7.10 D 的对照，只依赖这些数据的候选集 \(\Leftrightarrow\) `SettlesAt` | `deliveryStep_k_fixed`、`deliveryStep_machine_k_fixed`、`deliveryStep_official_k`、`shared_iff_settlesAt`、`deliveryStep_shared_iff_settlesAt` | `DeriveShared.lean:27`；`OfficialK.lean:87, :157`；`DeriveShared.lean:48, :64` | `x_deliveryStep_k_fixed`（`Challenge.lean:4852`）、`x_shared_iff_settlesAt`（`:4855`）、`x_deliveryStep_shared_iff_settlesAt`（`:4858`）、`x_deliveryStep_machine_k_fixed`（`:4907`）、`x_deliveryStep_official_k`（`:4910`） |
| §7.10 | 交下步的机器与 \(k\)（以及只依赖它们的数据）不随实例与输入长度变化 | `deliveryStep_data_length_free` | `OfficialK.lean:212` | `x_deliveryStep_data_length_free`（`Challenge.lean:4913`） |
| §7.10 | 定下每个实例的逐实例选择含目标的解；读 = 共用部分 + 任务部分 | `settlesInst_envOfSat_iff`、`selection_is_task`、`selection_task_rounds`、`selection_decomp`、`deliveryStep_read_decomp` | `SelectionTask.lean:28, :42, :60, :73, :97` | `x_settlesInst_envOfSat_iff`（`Challenge.lean:4878`）、`x_selection_is_task`（`:4881`）、`x_selection_task_rounds`（`:4884`）、`x_selection_decomp`（`:4887`）、`x_deliveryStep_read_decomp`（`:4890`） |
| §7.7、§11 | 按候选求和的编码长度；官方列表编码下的往返（纯算术） | `fixedWidth_pairs`、`encList_pairs_length`、`taskCells_fixedWidth`、`taskCells_encList`、`race_of_ge`、`race_of_sandwich`、`race_official_encList` | `DeriveShared.lean:83, :124, :153, :178`；`OfficialK.lean:28, :47, :59` | `x_fixedWidth_pairs`（`Challenge.lean:4861`）、`x_encList_pairs_length`（`:4864`）、`x_taskCells_fixedWidth`（`:4867`）、`x_taskCells_encList`（`:4870`）、`x_race_of_ge`（`:4898`）、`x_race_of_sandwich`（`:4901`）、`x_race_official_encList`（`:4904`） |

| §8 | 到达 ⇒ 完成 | `reach_target_done`、`shapeTaskDone_iff`、`clay_reach_done` | `SettlingSetMinimum.lean:149, :140, :155` | `:3792, :3789, :3795` |
| §9 | ⊤ 推得出；固定 \(k\) 下装得进与装不进的环境 | `verumM`、`ownK_contrast`、`valid_ownK` | `RulesM.lean:1171`；`CompositeChain.lean:298`；`CandidateObstacle.lean:145` | `m_verumM`（`:3151`）、`x_ownK_contrast`（`:3391`）、`x_valid_ownK`（`:3514`） |
| §6.5 | 输入长度有上界时装得进；\(m\) 增长（\(n\) 至多是 \(m\) 的多项式）时装不进；\(n\) 单独变大不够 | `ownKFit_envOfSat_of_bounded`、`bounded_family_exists`、`ownKFit_envOfSat_none_of_growing`、`exsData_growing`、`unitCNF_poly`、`n_unbounded_not_enough` | `ReadingOne.lean:59, :122, :72, :111, :97, :136` | `x_ownKFit_envOfSat_of_bounded`（`Challenge.lean:3864`）、`x_ownKFit_envOfSat_none_of_growing`（`:3867`）、`x_unitCNF_poly`（`:3870`）、`x_exsData_growing`（`:3873`）、`x_bounded_family_exists`（`:3876`）、`x_n_unbounded_not_enough`（`:3879`） |
| §7.4 | 写法二本身就等于断言一端；计数装不进这一点与答案无关 | `reading2_settles`、`reading2_iff_not_clay`、`count_indep_answer_exs`、`count_indep_answer_target` | `ReadingOne.lean:42, :48, :23, :30` | `x_reading2_settles`（`Challenge.lean:3858`）、`x_reading2_iff_not_clay`（`:3861`）、`x_count_indep_answer_exs`（`:3852`）、`x_count_indep_answer_target`（`:3855`） |
| §10 问 7 | 共用读集下 3-SAT 的任务格数 | `settlesAt_envOfSat_iff`、`firstSteps_envOfSat` | `LossTheorem.lean:91`；`RulesM.lean:808` | — |

表中的位置与 comparator 条目的行号，都按 `6e59531` 写。

---

## 14. 讨论

**主线。** 官方的 P 与 NP 命题就是 \(\sigma_{\mathrm{SAT}}\)，它的形状分解唯一，推导步所带的数据就从这个分解读出（§2）。按规则 1.1，每个候选是 \(m+1\) 格，任务格数是判定集上的最小值；按规则 1.2，拟合它的过程本身也是计算，在 Cook 的官方图灵机上写出 \(C\) 格恰好要 \(C\) 步；按规则 1.3，两类受约束的步都在机器带着一个固定的 \(k\) 上与 \(n^k+k\) 比较（§3）。由 \(\sigma_{\mathrm{SAT}}\) 读出的环境只有投影，最小判定集唯一，就是全体（§4）。别的环境由自己的结构把损耗装进上限，3-SAT 没有这样的结构，损耗交给第二次压缩（§5）。\(n\) 小时第一步直接装进去；输入长度有上界时，\(k\) 定一次就装进去；\(k\) 只定一次而不同变量的个数 \(m\) 增长时（\(n\) 至多是 \(m\) 的多项式），在每个固定的 \(k\) 下都有数据使损耗不为零，而每一轮读到的是同一个任务，所以没有最后一轮（§6）。两端都不可推导，\(\top\) 推得出（§7、§9）；主链 `chainO` 经由「必须完成的任务一直不空」推出，最后一步用的是第 0 轮的非空任务（§7.2）。方向只有一个：到达终点就是完成任务，写下不等于到达（§8）。

**我们认为值得讨论的地方。** 结果的意义取决于 `ClayDerivesRuleM` 是否忠实地写出了 Clay 规则 1.1–1.3。我们的看法是它忠实：除每个形式化都有的那一层（本文在这一层里明写两处对照：「写法一」，以及候选集对照到官方的存在见证，§7.10 D）之外，定义里只有官方规则与 \(\mathsf{PA}\)，每个分量都有定理逐项与官方定义或标准对象匹配（§11）；算完、需要第二次压缩、没有最后一轮都是推出来的定理（§5、§6）；环境不是另行指定的，而是由官方句子读出的（§4.1）；任务的数据由 \(\sigma_{\mathrm{SAT}}\) 的唯一分解读出（§2.2）；损耗在官方命题成立的前提下照样存在，不依赖 P 与 NP 的答案（§5.3）；链条不对机器做任何假设，不要求捷径使用任何结构（§3.4、§4.1）；白盒 \(n\)、Schaefer 六类、2-SAT 与完整的 0/1-valid 类都能放进上限，装不进的只有 3-SAT 与 NAE（§6.2、§9）；就 3-SAT 而言，两端到不了发生在不同变量的个数 \(m\) 增长的时候（\(n\) 至多是 \(m\) 的多项式），\(n\) 单独变大不够（§6.5）。这一判断无法由 comparator 代替，因此我们把 §11 的对照表交给读者逐项检查，也欢迎指出其中任何一处不忠实。

**需要说明的几点。**

1. 交下步（窗口那一步）与否定目标步，都在机器带着一个固定的 \(k\) 上评估（§3.6）。
2. 子句只问「存在一个固定的 \(k\)」，步骤里写出的 \(k\) 项本身不进入子句（§3.6）。
3. NAE 的下界是 \(2^{m-1}-1\)，原因是实例不带辅助变量；固定 \(k\) 下装不进只用到 `ExpKept`（§4.2）。
4. 计数只数要读的候选，环境运算作用的过程不另计格（§9.2）。
5. 两条脚注：`candKey` 的序不影响任何计数；cslib 上的上界没有形式化，主链不用（§11）。
6. 迁移定理中交下步的子句是空真满足的（§9.4）。
7. 代码：本文所据的 Lean 代码是分支 `main` 的根提交 `6e59531`（仓库 `pnp_lean`，https://github.com/eaden0438-coder/pnp_lean）。
8. 计数说的是写法一，不是写法二；「Clay 题目的意思就是写法一」不是 Lean 定理，由本文按规则 1.1–1.3 论证（§7.4）。
9. 3-SAT 的循环与两端到不了，发生在不同变量的个数 \(m\) 增长的时候（\(n\) 至多是 \(m\) 的多项式）；\(n\) 单独变大不够（`n_unbounded_not_enough`，§6.5）。NAE 没有单列的按 \(m\) 分情况的定理。
10. 主链是 `chainO`；较早的 `chainM` 仍然保留，陈述相同，`chainO` 不经过它（§7.2）。`fit_reads_proper_subset` 是归谬引理，它的前提在 `envOfSat` 里不可能成立，不是在说这样的读集存在。
11. `SettlesAt`、`taskCells`、`firstSteps` 这三个定义各有对应定理（`settlesAt_official`、`taskCells_official`、`firstSteps_official`），但只针对 3-SAT 的环境 `envOfSat`，不是对一般环境的陈述；在 `envOfSat` 里能定下目标的候选集只有全体 \(\{0,1\}^m\)，所以 `taskCells_official` 里的最小值取在唯一一个允许的集合上（§7.5、§11）。`SettlesAt` 的定义不含机器与 \(k\)；它与候选集对官方存在见证的那个对照的联系是 `deliveryStep_shared_iff_settlesAt`（§7.10 D）。
12. \(k\) 与 \(n\) 的往返是侧面印证，主链不依靠它；它只排除 \(\neq\) 端，\(=\) 端不能被完全排除，因为 \(k\) 固定时可能有未知的捷径过来压缩（§7.7、§7.8）。
13. 排中律的排除法会直接给出 \(P=NP\)；本文不采用，我们的证明不走这一步。我们自己脚本里被到达的显式经典步骤，与继承自库的公理分开报告（§12.3）。
14. 「证明通过内核」与「没有人为定义」分开报告；后者要以定义的选择是否都已写成定理为准（§11）。
15. `chainK` 与「\(m\) 增长」已由 `shortcut_task_as_m_grows` 合在一条定理里（它以 `FitsWith SatNat e k` 为前提，不断言这样的 `e` 存在，不断言任何一端，也不给任何机器下界）；`chainJ` 没有写成这样的组装定理。没有定理把 `chainK` 与 `chainO` 相连，这是有意的（§7.9）。
16. `race_official` 是侧面印证，`chainO` 不使用它；它里面的计数是写出每个候选及其判定所需的格数（§7.7）。
17. 交下步里的 \(k\) 项与机器项都定在 \(\forall x\) 之前，并与官方的（机器，\(k\)）对上；按 §7.10 D 的对照（候选集对官方存在见证的对照，不是定理），只依赖这些数据的候选集与 `SettlesAt` 等价（定理见本条末；在 3-SAT 里是全体）；定下每个实例的逐实例选择，在每个可满足的实例上都含一个解，所以随实例变化的那一部分落在目标自己的任务里（§7.10）。这些定理不涉及机器的步数，不断言任何一端；`chainO` 的陈述与证明没有改动，它用到的 `SettlesAt` 的定义不含机器与 \(k\)，它与这同一个对照的联系是 `shared_iff_settlesAt`、`deliveryStep_shared_iff_settlesAt`（§7.10 A、D）。
18. 本文在每个形式化都有的那一层里明写两处对照：「写法一」（§7.4、§11），以及把候选集直接对照到官方在「对所有输入」之前固定的存在见证（机器，\(k\)）（只写在 §7.10 的 D）；全文其他各处提到候选集或共用读集时，都只指向那里。它们不是 Lean 定理，官方文字里没有叫候选集的对象，本文不声称它们被证明；规则 1.3 的原文与对应的 Lean 对象并排写在 §7.10 的 C，D 里的三步依据供读者逐步核对。主链用到的 `SettlesAt` 的定义不含机器与 \(k\)，它与这个对照的联系是 `shared_iff_settlesAt`、`deliveryStep_shared_iff_settlesAt`（按这个对照，只依赖在 \(\forall x\) 之前定下的值的候选集与 `SettlesAt` 等价）。
19. 按候选求和的编码长度：定宽拼接时精确等于 `taskCells`；cslib 的列表编码的最小值是 \((4m+5)\cdot 2^m\)，介于 `taskCells` 与它的 5 倍之间，随 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式）时的量级不变，`race_official` 在这个计数下原样成立（§7.7、§11）。

本文能否作为对这一问题的回答，由数学界对这份推理与这份 Lean 代码的评判决定。

---

## 15. 独立章节：数的范围、有限符号与两端

本章是独立的一章。它不从主线的 Lean 定理出发，而从数本身出发：自然数没有最大的一个，一个巨大的自然数仍然是自然数；一个规律在已经算到的范围内一直成立，不等于它在尚未算到的地方也成立；一个有限的符号可以写下一个无限的对象，但写下不等于把计算做完。从这三点出发，本章用九个视角看同一件事，即官方问题的两端在严格 Clay 规则之下为什么都不可推导。本章的推理在数字中成立，每一步都可以在自然数里直接核对。

本章与主定理的关系只有一句：本章不用作主定理的前提，主定理（§7，`chainO`）的陈述与证明不因本章而改变；反过来，本章的推理也不依赖主线的 Lean 定理，两者各自成立，指向同一个结论。

### 15.0 本章围绕的问题

**「不可推导」说的是什么。** 本文说两端都不可推导，是一条已证明的正面定理（§7.1）：在 \(\mathsf{PA}\) 一致的前提下，不存在一条按规则 1.1–1.3 写下、结论是 \(P=NP\) 的推导，也不存在一条结论是 \(P\neq NP\) 的推导，而 \(\top\) 可以推出。「不可推导」不是说哪一端为假，也不是说「暂时还没找到推导」，而是说这样的推导不存在，这一点已经证明。

**核心问题：有没有捷径。** 在 3-SAT 的环境里，目标要求的计算是 \((m+1)\cdot 2^m\) 格（§3.3、§7.5）。当不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式）时，在每一个固定的 \(k\) 下，都有数据使这份计算超出 \(n^k+k\)（`exists_datum_past`、`ownKFit_envOfSat_none_of_growing`，§6.3、§6.5）。这是关于任务格数的算术事实，不是对任何机器的断言。于是，整个问题落在一个问题上：

> **有没有一条捷径，能把不断增长的 \(m\) 也装进多项式时间？**

本章不对这个问题回答「有」或「没有」。本章要说明的是：在严格 Clay 规则之下，「有」与「没有」这两个回答都不可推导；九个视角从不同方向说明了为什么是这样。

**这个 \(m\) 不是穷举列出来的。** 读者容易把 \((m+1)\cdot 2^m\) 读成「某个算法把 \(2^m\) 个赋值逐一列出来」。不是这样。主定理的推理是这样走的（§7.2）：先设某一端有一条按规则写下的推导；那么这条推导里受规则约束的那个 \(\exists\) 步，就必须满足 `OwnKFit`，即存在一个只定一次的 \(k\)，使目标所需的计数在每个数据上都不超过 \(n^k+k\)。也就是说，先要求 \(m\) 装进多项式时间，然后看目标在这个要求之下交下什么。交下的就是必须完成的任务 `compTaskI`：它就是目标自己的任务（`compTaskI_iff_target`），来自目标，与枚举无关，也不是对任何机器的下界（§7.2）。损耗由目标要求的 1 bit 计算在环境中要读的格数决定，不由某条捷径的做法决定（§5.1）；它对任何路线都相同，包括什么压缩也不做的路线（§10 问 5）；没有任何一条定义要求机器枚举 \(2^m\) 个赋值（§10 问 7）。

所以，本文的构造不是穷举，而是直接面对这份 \(m\)：任何想把 \(m\) 装进多项式时间的路线，捷径也在内，面对的都是目标交下的同一份任务。环境的结构与捷径在完成这份任务时是合作的：环境能用自己的运算把候选合起来的部分，环境自己装进上限；3-SAT 的环境只有投影（§4.1），它供不出来的部分（`firstSteps_cannot_supply`，§7.5）就留在必须完成的任务里。这一部分本文曾称为「第二次压缩」，它也可以不读作二次压缩，本质上就是必须完成的任务。它的合法性来自规则 1.1–1.3 本身：损耗不为零时进入下一轮，每一轮仍一步一格，计在同一个上限之内（§5.3）。我们不需要知道捷径是什么，也不对捷径作任何要求。

下面各节从数的角度看这同一个问题。

### 15.1 夸加在数学中的体现

克里普克在讨论维特根斯坦的规则问题时提出过这样一个例子 [9]：设一个人过去做过的加法，涉及的数都小于 57，结果都与通常的加法一致。定义一种「夸加」（quus）：两个数都小于 57 时，结果与加法相同；否则结果是 5。仅凭过去有限多次的结果，无法区分这个人一直遵循的是加法还是夸加。要点在于：**有限多个已经算出的结果，不能单独决定一条规则在尚未算到的地方给出什么。**

这不只是哲学上的设想。数学中有实际发生过的例子，而且它们正发生在非常大的数上。

- **素数计数与斯奎斯数。** 记 \(\pi(x)\) 为不超过 \(x\) 的素数个数，\(\mathrm{li}(x)\) 为对数积分。在至今逐一计算过的全部范围内，都有 \(\pi(x)<\mathrm{li}(x)\)。然而 Littlewood 在 1914 年证明，\(\pi(x)-\mathrm{li}(x)\) 的符号会改变无穷多次 [10]。他的证明没有给出任何一个具体的变号点，也没有给出变号点大小的上界。此后 Skewes 在假设黎曼猜想的条件下给出了第一个变号点的一个显式上界（1933）[11]，又在不依赖黎曼猜想的条件下给出了另一个更大的显式上界（1955）[12]；这些上界都是极大的数。直到今天，仍然没有人找到一个具体的 \(x\) 使 \(\pi(x)>\mathrm{li}(x)\)。也就是说：在能算到的地方，规律一直成立；在算不到的地方，规律已被证明会改变。
- **Pólya 猜想。** Pólya 在 1919 年讨论过这样一个命题 [13]：对每个 \(n\ge 2\)，在不超过 \(n\) 的正整数中，有奇数个素因子（按重数计）的，不少于有偶数个素因子的。这个命题在很大的范围内都成立。1958 年 Haselgrove 证明它有反例 [14]，但他的证明同样没有给出一个具体的反例，只估计反例出现在 \(1.845\times 10^{361}\) 附近。具体的反例是后来才算出来的：Lehman 在 1960 年给出 \(n=906{,}180{,}359\) [15]，Tanaka 在 1980 年给出最小的反例 \(n=906{,}150{,}257\) [16]。所以，对比这更小的每一个 \(n\)，命题都成立；在 \(906{,}150{,}257\) 处，它失效了。
- **Rice 定理。** Rice 证明了 [17]：对程序所计算的函数而言，任何非平凡的性质都是不可判定的。也就是说，没有一个一般的方法，能从程序在已经运行过的输入上的表现，决定它在所有输入上的行为。

这三个例子都是数的事实，不是比喻。它们合起来说明一件事：**「对每一个 \(n<N\) 都成立」，不能推出「对每一个 \(n\) 都成立」，不论 \(N\) 有多大；而且，失效的地方可以被证明存在，却仍然在一切能算到的范围之外。**

放到「有没有捷径」上，这件事有两个方向，两个方向都成立：

1. 设有一条捷径，在已经算到的、即使很大的每一个 \(m\) 上，都把计算装进了 \(n^k+k\)。这不能推出它在每一个 \(m\) 上都装得进。就像 \(\pi(x)<\mathrm{li}(x)\) 与 Pólya 的命题那样，它可能在一个尚未算到的更大的 \(m\) 处失效。
2. 反过来，设在已经算到的每一个 \(m\) 上，都还没有见到这样的捷径。这同样不能推出捷径不存在。一条在更大的地方才显出效果的结构，不在已经算到的范围里。

第一个方向说的是 \(=\) 端不能由「已经算到的都成立」来得出；第二个方向说的是 \(\neq\) 端不能由「已经算到的都没有」来得出。两个方向在数字中同时成立。

### 15.2 超大极限 \(n\ge N\) 的合法性

设 \(N\) 是一个极大的自然数，大到超出一切能够逐一算到的范围。这样的 \(N\) 仍然是自然数，可以把它理解为一个无限远的点：它不是无限本身，而是自然数中一个远到看不见的位置。于是，\(n\ge N\) 在 \(n\in\mathbb{N}\) 中完全合法：它说的就是某些自然数，只不过这些自然数非常大。超大的阈值 \(N\) 属于 \(\mathbb{N}\)，大于 \(N\) 的 \(n\) 也属于 \(\mathbb{N}\)。

**这一点不能去掉。** 上一节的反例，正是在这样的大数处出现的：Littlewood 的变号点、Haselgrove 证明存在的那个反例，在被证明存在的时候，都在一切已经算到的范围之外。如果说 \(n\ge N\) 不算在 \(n\in\mathbb{N}\) 之内，那么这些反例也就不算数了。所以，想绕开巨大的 \(N\)，就等于推翻已经证明了的大数反例。官方命题要求对所有输入成立，这里的「所有」包括每一个自然数，也就包括 \(n\ge N\) 的那些 \(n\)。绕开巨大的 \(N\)，就是绕开这个问题本身范围的一部分。

**\(k\ge N\)：\(k\) 的合法接口。** \(k\) 也一样。按规则 1.3，多项式时间里的 \(k\) 是一个自然数，对每台机器只定一次。\(k\) 的取值范围同样没有上限，所以 \(k\ge N\) 也是 \(k\) 的合法取值。它给了 \(k\) 一个合法的接口：\(k\) 取到这样大的值时，\(n^k+k\) 随之变得极大，多项式时间也变得接近于无限；而这样的 \(k\) 仍然属于 \(\mathbb{N}\)，仍然是一个只定一次的固定的数，规则承认它。所以，不能以「这个 \(k\) 大得不现实」为理由，把带着这样一个 \(k\) 的捷径从问题里拿掉。这一点关系到 \(=\) 端：\(k\) 固定时，仍可能有未知的捷径过来压缩，所以 \(k\) 与 \(n\) 的往返只排除 \(\neq\) 端，不排除 \(=\) 端（§7.7、§7.8）。

**\(n=k+1\) 也会进入 \(n\ge N\)。** 另一方面，对一台带着固定 \(k\) 的机器，\(n\) 可以一直取 \(k+1\) 以及更大的值。当 \(k\ge N\) 时，这样的 \(n\) 同样在 \(n\ge N\) 之中；而规则要求这台机器在这些 \(n\) 上同样成立。所以，即使 \(k\) 取得再大，它所要覆盖的输入也一直延伸到 \(k\) 之后，延伸到一切能算到的范围之外。这一点关系到「有没有捷径」的另一面：一条捷径在 \(n\le k\) 时成立，并不说明它在 \(n=k+1\) 以及更远处成立。

两个方向都在自然数之内，哪一个都不能从问题的范围里拿掉。

**规模指的是 \(m\)。** 这里的 \(n\ge N\)，要按本文一贯的说法理解：对 3-SAT，起作用的不是输入长度 \(n\) 单独变大，而是不同变量的个数 \(m\) 增长（\(n\) 至多是 \(m\) 的多项式）（§6.5）。把同一个子句重复许多次，\(n\) 可以大于 \(N\)，但 \(m\le 1\)，一个很小的 \(k\) 就装得进（`n_unbounded_not_enough`）。所以本节说的无限远的点，确切地说是 \(m\ge N\)、并且 \(n\) 至多是 \(m\) 的多项式的那些数据；在这些数据上，\(n\ge m\ge N\)，\(n\) 也落在 \(n\ge N\) 之中。

**1 bit 的读出。** 这道题的结果要以 1 bit 读出来：对每个输入，在 \(n^k+k\) 步之内给出与可满足性一致的那 1 bit。在能够算到的范围内，这个 1 bit 可以逐个读出、逐个核对。而当 \(m\ge N\) 超出能够观测的读取范围时，要确认那个结果最终是否成功读出，就不能靠已经读出的那些 bit，只能靠一条按规则写下、对所有输入都成立的推导。主定理说的正是：这样的推导，对两端都不存在。

**由此看一个视角。** 一种捷径结构，要在 \(m\ge N\) 的无限远处成立，同时在 \(m\) 小时也同样成立，并且这一点要在数学中被证实。从本节的角度看，在数学中能证明绝对不存在的，是一条按规则 1.1–1.3 写下、证实了这种捷径结构的推导：这正是 \(=\) 端不可推导。这并不等于证明了这样的捷径不存在；「捷径不存在」是 \(\neq\) 端，它同样不可推导。这里否定的不是捷径本身有没有，而是「有」或「没有」能否由推导得出。

### 15.3 哥德尔不完备

哥德尔在 1931 年证明 [18]：任何一致、可以有效列出公理、并且包含足够算术的形式系统，都有它既不能证明、也不能否证的句子。这样的句子，可以是关于所有自然数的陈述，而它的每一个具体实例都可以逐一核对。这与 15.1 的结论相通：每一个已经核对过的实例都成立，并不自动给出对所有实例的证明。

对许多数学问题，人们是先得出答案，然后才可以再问：这个答案所在的系统，能不能证明它的某些陈述。在这种情形里，不完备性是在得出答案之后才介入的；它不影响答案本身是怎么得出的。

P 与 NP 不同。它的两个答案，都是对所有输入、所有自然数说话的：\(=\) 端说「存在一台机器与一个 \(k\)，使对所有输入都成立」，\(\neq\) 端说「对每一台机器与每一个 \(k\)，都有输入使它不成立」。要得出其中任何一个，就要在得出答案的那一刻正面回答「有没有一条我们不知道的捷径」：\(=\) 端要回答「这条捷径在一切更远的 \(m\) 上都成立」，\(\neq\) 端要回答「一切更远的 \(m\) 上都不存在我们不知道的结构」。这两种回答，都正好是在「每个实例可核对」与「对所有实例成立」之间作出决定。所以，这个问题的两个答案，在得出答案时就正好落在这一不完备性的阻拦上。「是否存在一条任何人都不知道的神奇捷径」这一问法本身，用的就是这个逻辑。别的问题可以先得出答案，再谈不完备性；本题不能。

因此，如果有人说已经给出了其中一端的解答，就可以接着问。对 \(=\) 端：怎么证明这条捷径在一切尚未算到的 \(m\ge N\) 上都成立？对 \(\neq\) 端：怎么证明不存在一个我们不知道的结构，能够做到 \(=\) 端所要求的事？这两个问题，正对应 15.2 的两个方向。

需要写清楚的是：本节不说 \(\mathsf{PA}\) 不能证明 \(\sigma_{\mathrm{SAT}}\) 或它的否定，也不是关于 \(\mathsf{PA}\) 本身能证明什么的陈述（§7.3）。本节说的是答案的形状：两端都是对所有自然数的断言，都要越过「已核对」与「对所有成立」之间的那一步。在严格 Clay 规则之下，这一步由规则 1.1–1.3 来计：每一步都计数，\(k\) 只定一次，结果以 1 bit 读出。主定理 `chainO` 给出的，正是在这些规则之下两端都不可推导。

### 15.4 巴塞尔问题：把无限放进一个有限的符号

巴塞尔问题求的是无穷级数

$$
\sum_{n=1}^{\infty}\frac{1}{n^2}=1+\frac{1}{4}+\frac{1}{9}+\frac{1}{16}+\cdots
$$

的和。这个问题由 Mengoli 提出，许多当时最好的数学家都没有解决。欧拉在 1734 年得到答案，并于 1735 年 12 月 5 日在圣彼得堡科学院宣读，论文后来发表 [19]：

$$
\sum_{n=1}^{\infty}\frac{1}{n^2}=\frac{\pi^2}{6}.
$$

**无限被放进了 \(\pi\)。** 左边有无穷多项，任何有限步的相加都加不完；右边只有一个有限的符号。无限的求和被放进了 \(\pi\)，再用 \(\pi^2/6\) 写出来。原来算不尽的任务，交给了 \(\pi\)：\(\pi\) 本身的十进制展开同样写不尽，但 \(\pi\) 作为一个符号是有限的。在分析里，这样做是合法的：等式说的是两边的值相同，它不要求把左边的每一项都加出来。值得注意的是，即使在分析里，这个符号等式也要由证明来兑现：欧拉当年的论证用到了正弦函数的无穷乘积展开，这一步在当时并没有得到证明，被普遍接受的证明是后来才给出的。写下 \(\pi^2/6\)，并不等于它已经被证实；它的合法性来自证明。

**本文推演里算不尽的任务。** 在本文的推演里，也有一个算不尽的任务。3-SAT 的环境只有投影；目标要求的计算中，环境自己装不进上限的那一部分，交给下一轮，即第二次压缩（§5）。如 15.0 所说，这一部分本质上就是必须完成的任务。在这个意义上，算不尽的任务交给了目标公式中的第二次压缩，正如巴塞尔级数中算不尽的和交给了 \(\pi\)。每一轮读到的是同一个任务（`roundCands_same`、`lossAt_same`），所以没有最后一轮（§6.4）。

**区别在于规则承认什么。** 分析里的等式可以用一个符号写下一个值；Clay 规则 1.1–1.3 要求的是计算本身：机器一步一格，计算单位是 1 bit（1.1）；每一步都计数，不得省略任何一步（1.2）；步数与 \(n^k+k\) 比较，\(k\) 只定一次（1.3）；结果要作为 1 bit 读出。所以，压缩的完成不能由一个像 \(\pi\) 那样的符号来宣布，因为规则不承认这样的宣布。写下 \(\pi^2/6\) 是一个经过证明的等式；写下「压缩已经完成」，则要由规则之下的计算来兑现，每一步都计在 \(n^k+k\) 之内，并以 1 bit 读出。规则里没有一个对象叫作「无限的过程已经完成」。

这与本文的方向定理一致：到达终点就是完成任务（`reach_target_done`，§8），写下不等于到达。一个符号可以命名一个无限的对象；在规则 1.1–1.3 之下，命名不是完成。 与 §7.4 所说的相符：在不计步数的情况下，把一个没有上界的计算当作已经由静态的推导了结，等于引入一个静态的 \(\pi\)，仿佛任意大的 \(n\) 都能在瞬间完成；而规则 1.1–1.2 不允许用命名代替完成。

**以下各节的概览。** 接下来的 15.5–15.9 从四点出发，继续从数的角度看同一个问题。第一，大数的点：斯奎斯数处的翻转、Pólya 猜想的反例，以及 Robertson–Seymour 的银河系算法，都是已被证明的定理；它们说明，从已经算到的范围外推到全体自然数，是不成立的，「名义上的有限」也不等于「能检验的有限」（15.5）。第二，没有上限的 \(k\)：多项式规模的电路允许每一个固定的 \(k\)，所以在任何 \(n^c\) 之后，\(k=c+1\) 仍然合法；把界推到 \(10n\)、\(100n\)、\(n^{100}\)，只要 \(k+1\) 还在，就都不是终点（15.6）。第三，读取的视界：在超过例如一亿个宇宙寿命的地方，那个 1 bit 无法核对，所以对远处的 \(N\) 不能给出「不会反转」的保证（15.7）。第四，拉姆齐理论、范德瓦尔登定理与格雷厄姆数：越过一个无法观测的阈值之后，秩序必然出现，所以「小尺度上的无序一直保持无序」这样的外推不能完成（15.8）。普遍归纳在本题的尺度上等于暗中使用了排中律，被这四点推回（15.9）。

### 15.5 从已经算到的范围外推到全体自然数：大数反例与银河系算法

15.1 列出的大数例子，斯奎斯数处的翻转与 Pólya 猜想的反例，都是已被证明的定理。本节不重复这些例子，而是说明它们在这里起什么作用：它们是合法的，正因为合法，才不能被绕开。

**我们不否定大数，反而支持大数。** 这些大数反例本身是数学界承认的定理：Littlewood 证明了 \(\pi(x)-\mathrm{li}(x)\) 变号无穷多次，Haselgrove 证明了 Pólya 的命题有反例。正因为这些反例合法，发生在一切能算到的范围之外的 \(N\) 处的事，就必须算在问题之内；这样的 \(N\) 正是 15.2 所说的、不能从问题范围里拿掉的地方。如果说这样的大数不算数，就等于反过来否定这些已被证明的定理。所以，支持大数的合法性，正是承认大数处的事必须算在问题之内。

**「名义上的有限」不等于「能检验的有限」。** 把 \(N\) 当作一个静态的有限集合来处理，是理想大于现实。一个超大的 \(N\) 当然也可以属于某个有限的集合，\(N\) 本身仍然是一个自然数；问题在于：这个集合能检验吗？「有限」只说明元素的个数是某个自然数，并不说明这些元素能被逐一算到、逐一核对。对能算到的有限范围成立的推理，不能因为远处的 \(N\) 也叫「有限」，就原样搬到那里。

**银河系算法。** 除了数论中的大数反例，算法理论中也有同类的事实。「银河系算法」（galactic algorithm）一词来自 Lipton 与 Regan [20]，指渐近表现很好、却因为常数或指数极大而在实际可以处理的数据上从不被使用的算法。一个典型的例子来自 Robertson 与 Seymour 的图子式理论：对每一个固定的图 \(H\)，都有多项式时间（三次方时间）的算法，判定一个图是否以 \(H\) 为子式 [21]；但这类算法中隐含的常数随 \(H\) 增长得极快，大到在任何实际可以处理的规模上都无法运行、无法观测。这个算法是多项式时间的，这一点已被证明；它在可以观测的规模上却看不见。

**放到「有没有捷径」上。** 银河系算法说明：一个多项式时间的做法可以存在，同时在能观测的范围内看不见。所以，一条装进 \(n^k+k\) 的捷径，即使存在，也可能是这样一条在能算到的范围内看不见的做法。由此，「在已经算到的范围内从未见到捷径」，不能外推为「在全体 \(\mathbb{N}\) 上都没有捷径」。这关系到 \(\neq\) 端：要得出 \(\neq\) 端，就要排除一切未知的捷径；而已经算到的范围里没有见到，排除不了一条隐藏的、只在更大处才显出效果的捷径。这一点与 15.1 的第二个方向一致。

### 15.6 没有上限的 \(k\)：布尔电路没有终点的通关点

**自然数没有最大数。** 自然数没有最大的一个，每一个自然数之后都还有下一个。多项式时间的上限 \(n^k+k\) 中，\(k\) 也是自然数，同样没有上限。

**布尔电路的界。** 多项式规模的电路类 \(\mathsf{P/poly}\) 允许每一个固定的指数 \(k\)：对任何固定的 \(c\)，\(n^c\) 规模的电路都属于 \(\mathsf{P/poly}\)，而 \(k=c+1\) 仍然是合法的指数。所以，把关于布尔电路的界推进到 \(10n\)、\(100n\)、\(n^{100}\)，不论推到哪里，都还不是终点：在它之后总还有 \(k+1\)，还有更大的指数。在这个意义上，自然数没有最大数，就等价于布尔电路没有终点的通关点。

**\(k\) 也有自己的目标。** 讨论中常常默认 \(k\) 小于 \(n\)。但 \(k\) 的取值范围没有上限，每一个自然数，对 \(k\) 来说都是合法的目标；15.2 已经说明，\(k\ge N\) 是 \(k\) 的合法取值，不能以「大得不现实」为理由拿掉。所以，只在 \(k\) 较小的地方讨论，并没有覆盖 \(k\) 的全部合法取值。

**就算布尔电路完全打通了。** 即使假设关于布尔电路的问题完全解决了，15.0 的问题仍然在：「怎么证明没有一种我们不知道的神奇捷径存在？」这句话是否依然成立？只要 \(k\) 没有上限，任何已经得到的界之后都还有更大的 \(k\)，这一问就不会因为某个有限的界而消失。

### 15.7 看不见的 1 bit：读取的视界

这道题的结果要以 1 bit 读出来（15.2）。理论上，就算在超极限的 \(N\) 处，这个 1 bit 可以靠捷径在 \(n^k+k\) 步之内读完，这段时间本身也可能长到超过一亿个宇宙的寿命，因而永远看不见。一个看不见的读取，无法逐一核对。

进一步说，就算在通常大小的 \(N\) 里，这个 1 bit 都能读完、都能核对，又怎么证明在超过一亿个宇宙寿命的 \(N\) 处不会发生反转、不会失效？看不见那里，就不能靠观测来证明那里不会反转。15.1 的斯奎斯数与 Pólya 猜想说明，这样的反转在数学中确实发生过，而且发生在能算到的范围之外。所以，对远处的 \(N\)，不能给出「不会反转」的保证；要确认那里，只能靠一条按规则写下、对所有输入都成立的推导。

### 15.8 拉姆齐理论：越过看不见的阈值之后必然出现的秩序

拉姆齐在 1930 年证明 [22]：把一个足够大的完全图的每条边染成红色或蓝色，其中必然出现一个各边同色的完全子图。记 \(R(s,s)\) 为使这件事对大小为 \(s\) 的同色子图必然发生的最小顶点数。已知 \(R(3,3)=6\)，\(R(4,4)=18\)；\(R(5,5)\) 的确切值至今未知，已知的范围是 \(43\le R(5,5)\le 46\)。同一类现象还有：范德瓦尔登定理说，把足够长的一段自然数染成有限多种颜色，其中必然出现同色的等差数列，而相应的范德瓦尔登数增长极快；格雷厄姆数则来自拉姆齐理论中关于高维立方体的一个问题，是一个大到无法写出十进制展开的上界。这些都是已被证明的定理。

这些定理说明的是：**在足够大的尺度上，有秩序的结构必然出现，完全的无序不可能；而这个尺度的阈值，可以大到无法观测。** 小的尺度上看起来杂乱无章，并不说明大的尺度上仍然如此。

**放到「有没有捷径」上。** 要得出 \(\neq\) 端，需要说明不存在未知的捷径。如果依据是「在小的尺度上看起来没有结构、没有捷径，所以一直如此」，那么这个外推就不能完成：拉姆齐理论表明，在一个无法观测的大阈值之后，秩序可能必然涌现，而小尺度上的观察看不到这一点。这是 \(\neq\) 端无法完成的又一处理由，与 15.1 的第二个方向、15.5 的银河系算法一致。

### 15.9 普遍归纳在本题的尺度上

普遍归纳，是从已经观察到的每一个情形都成立，推到所有情形都成立。在许多场合，这样做是合理的。但在本题的尺度上，它不成立。

在大数反例面前使用排中律，甚至可以得出大数反例不存在：既然在已经算到的范围内没有见到反例，而「要么有、要么没有」，就断定没有。15.1 的例子表明，这样的断定是错的。这正说明，在大数面前这样使用排中律是不严谨的。普遍归纳在本题中起的作用与此相同：它把「已经算到的范围内如此」当作「全体如此」，等于暗中使用了排中律。

前面几节从不同方向说明了这一点：

1. 大数反例与银河系算法（15.5）：已经算到的范围里一直成立，或一直没有见到，都不能外推到全体 \(\mathbb{N}\)。
2. 没有上限的 \(k\)（15.6）：任何有限的界之后都还有更大的 \(k\)，归纳没有可以停下来的终点。
3. 读取的视界（15.7）：远处 \(N\) 处的 1 bit 看不见，无法核对，归纳所依赖的观察在那里做不到。
4. 拉姆齐理论（15.8）：越过无法观测的阈值之后，秩序可能必然出现，小尺度的观察不能代表大尺度。

所以，在本题的尺度上使用普遍归纳，就是使用了隐性的排中律，是不严谨的。

### 15.10 九个视角合在一起

九个视角从不同方向看同一件事，也就是 15.0 的核心问题：有没有一条捷径，能把不断增长的 \(m\)（\(n\) 至多是 \(m\) 的多项式）也装进多项式时间。

1. **夸加在数学中的体现**说明：在已经算到的范围内成立，不能代替在尚未算到的地方也成立；在已经算到的范围内没有，也不能代替在尚未算到的地方也没有。素数计数与 Pólya 的命题，是在数字中实际发生过的例子。
2. **超大极限**说明：尚未算到的地方 \(n\ge N\)（对 3-SAT，是 \(m\ge N\)，\(n\) 至多是 \(m\) 的多项式）仍然属于 \(\mathbb{N}\)，不能从问题的范围里拿掉；\(k\ge N\) 同样是 \(k\) 的合法取值，而 \(n=k+1\) 也会进入 \(n\ge N\)。两个方向都留在问题之内。
3. **哥德尔不完备**说明：本题的两个答案，在得出答案时就落在「已核对」与「对所有成立」之间的阻拦上；「有没有一条我们不知道的捷径」这一问法本身就带着这个逻辑。
4. **巴塞尔问题**说明：无限的对象可以用有限的符号写下，但在规则 1.1–1.3 之下，压缩的完成不能由符号宣布，要由计算本身兑现，并以 1 bit 读出。
5. **大数反例与银河系算法**说明：斯奎斯数处的翻转、Pólya 猜想的反例都是已被证明的定理，正因为大数合法，它们不能被绕开；「名义上的有限」不等于「能检验的有限」；多项式时间的做法可以存在，同时在能算到的范围内看不见，所以「已经算到的范围内没有见到捷径」不能外推到全体 \(\mathbb{N}\)。这关系到 \(\neq\) 端。
6. **没有上限的 \(k\)**说明：自然数没有最大数，布尔电路没有终点的通关点；多项式规模的电路允许每一个固定的指数，任何有限的界之后都还有更大的 \(k\)。
7. **读取的视界**说明：远处 \(N\) 处的 1 bit 可能永远看不见；看不见那里，就不能证明那里不会反转。
8. **拉姆齐理论**说明：在足够大的尺度上秩序必然出现，而这个阈值可以无法观测，所以「小尺度上看起来没有结构，所以一直如此」的外推不能完成。这关系到 \(\neq\) 端。
9. **普遍归纳**说明：在本题的尺度上，普遍归纳等于暗中使用了排中律，被上面几点推回。

合起来看：规则要求对所有输入成立，而输入的范围是没有上限的自然数；目标交下的任务不是穷举出来的，而是在要求 \(m\) 装进多项式时间的那一刻由目标本身给出的，任何路线，捷径也在内，面对的都是这同一份任务；一条捷径在每一个已经算到的地方成立，不能排除后面还有更大的地方使它失效；后面有没有一条更强的捷径，也不能由已经算到的地方来否定。这里否定的不是捷径本身有没有，而是「有」与「没有」能否由推导得出。

这正是主定理所证明的。在 `hCon` 下，`chainO` 给出：按规则 1.1–1.3 写下、结论是 \(P=NP\) 的推导不存在，结论是 \(P\neq NP\) 的推导也不存在，而 \(\top\) 可以推出（§7）。两端都不可推导是一条已证明的正面定理，不是说某一端为假，也不是说推导暂时还没找到；我们是发现两端真的到不了。\(k\) 与 \(n\) 的往返只排除 \(\neq\) 端，不排除 \(=\) 端（§7.8），这里没有把它当作两端的依据，也没有给出任何机器的下界。

本章是独立的一章，它的推理在数字中成立：大数反例是数的事实，\(n\ge N\) 与 \(k\ge N\) 是自然数中的合法取值，不完备性是已证明的定理，巴塞尔等式是已证明的等式，银河系算法、拉姆齐定理与范德瓦尔登定理也都是已证明的定理。它从数的角度说明，为什么两端都不可推导是这个问题自然的结果。它不用作主定理的前提，也不改变主定理的陈述与证明。

---

## 参考文献

1. S. Cook, *The P versus NP Problem*, Clay Mathematics Institute, Official Problem Description. https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf
2. Clay Mathematics Institute, *Millennium Prize Description and Rules*, 26 September 2018. https://www.claymath.org/wp-content/uploads/2022/03/millennium_prize_rules_0.pdf
3. T. J. Schaefer, The complexity of satisfiability problems, *Proceedings of the 10th Annual ACM Symposium on Theory of Computing* (1978), 216–226.
4. P. Jeavons, On the algebraic structure of combinatorial problems, *Theoretical Computer Science* 200 (1998), 185–204.
5. J. Hartmanis and R. E. Stearns, On the computational complexity of algorithms, *Transactions of the American Mathematical Society* 117 (1965), 285–306.
6. LeanMillenniumPrizeProblems（lean-dojo），提交 `603053dc267cf3efe422f438eb78098c0ececd6f`，`Problems/PVersusNP/Millennium.lean`。
7. Foundation（Lean 4 形式逻辑库）；cslib 与 cslib-frontier；Mathlib。版本见仓库的 `lake-manifest.json`。
8. leanprover/comparator（`lake comparator`）。
9. S. A. Kripke, *Wittgenstein on Rules and Private Language: An Elementary Exposition*, Harvard University Press, 1982.
10. J. E. Littlewood, Sur la distribution des nombres premiers, *Comptes Rendus de l'Académie des Sciences* 158 (1914), 1869–1872.
11. S. Skewes, On the difference \(\pi(x)-\mathrm{li}(x)\), *Journal of the London Mathematical Society* 8 (1933), 277–283.
12. S. Skewes, On the difference \(\pi(x)-\mathrm{li}(x)\) (II), *Proceedings of the London Mathematical Society* (3) 5 (1955), 48–70.
13. G. Pólya, Verschiedene Bemerkungen zur Zahlentheorie, *Jahresbericht der Deutschen Mathematiker-Vereinigung* 28 (1919), 31–40.
14. C. B. Haselgrove, A disproof of a conjecture of Pólya, *Mathematika* 5 (1958), 141–145.
15. R. S. Lehman, On Liouville's function, *Mathematics of Computation* 14 (1960), 311–320.
16. M. Tanaka, A numerical investigation on cumulative sum of the Liouville function, *Tokyo Journal of Mathematics* 3 (1980), 187–189.
17. H. G. Rice, Classes of recursively enumerable sets and their decision problems, *Transactions of the American Mathematical Society* 74 (1953), 358–366.
18. K. Gödel, Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I, *Monatshefte für Mathematik und Physik* 38 (1931), 173–198.
19. L. Euler, De summis serierum reciprocarum, *Commentarii academiae scientiarum Petropolitanae* 7 (1740), 123–134（Eneström 编号 E41；1735 年 12 月 5 日在圣彼得堡科学院宣读）。
20. R. J. Lipton, Galactic Algorithms, *Gödel's Lost Letter and P=NP*, 2010 年 10 月 23 日。https://rjlipton.com/2010/10/23/galactic-algorithms/ （文中说明，「银河系算法」这一名称出自 Ken Regan。）
21. N. Robertson and P. D. Seymour, Graph Minors. XIII. The disjoint paths problem, *Journal of Combinatorial Theory, Series B* 63 (1995), 65–110.
22. F. P. Ramsey, On a problem of formal logic, *Proceedings of the London Mathematical Society* (2) 30 (1930), 264–286.

---

## 附录 A　较早的发展（不在主线上）

本附录记录现已不在主线上的内容，供对照。它们不是本文结论的一部分。

**A.1 旧的一套规则。** 较早的一套规则用的是 `FitRule`、`ClayStepsRule`、`ClayDerivesRule`，计算量由 `readCount`（读取所写实例的格数）固定，按轮的长度 `roundLen`、开口条件 `FitOpen`/`RoundOpen`、计数 `fitCount`，第二次压缩任务 `SecondCompressionTaskR`，以及 `TaskHanded`、`retention97` 等。主线上只留一套规则：这些定义以及依赖它们的全部声明，都从源文件中移出，原文存放在 `archive-detours/`（见其中的 `README.md`）。它们不参与任何构建。comparator 中原名 `chain`、`verum`、`nonconst_clayDerivesRule` 的条目保留了名字，陈述已改写为 `ClayDerivesRuleM`（`Challenge.lean:81, :84, :105`）。

**A.2 新规则内部的几次改动。** 按时间顺序：

- 每个候选 \(m+1\) 格，由规则 1.1 推出（此前是每个候选 1 格）。
- 剩下的候选由环境自己的合并运算决定（`Reach`），取代按类划分的 `CandFolded`（归档于 `archive-detours/`）。
- 否定目标步在机器带着一个固定的 \(k\) 上评估（`OwnKFit`）；旧的按 \(k\) 项每个取值评估的写法归档于 `archive-detours/`。
- 证明了一个障碍：若只读候选集本身、不用闭包，完整 0/1-valid 只需 1 个候选，而 Horn、对偶 Horn、仿射、2-SAT 都需要全体（`settles_obstacle`，`CandidateObstacle.lean:84`，不在主链）。随后改用多态闭包判定（旧写法归档于 `archive-detours/`）。
- 曾以「运行写出了第一步的格」为前提连接 Env 图灵机；后来去掉了这一前提（归档于 `archive-detours/`）。
- `keptCands` 不再用 `Classical.choose`，任务格数改为对判定集取最小值（旧定义的差异见 `archive-detours/`）；说明文字中「写下 ⇒ 算完」的旧说法改正，原文归档于 `archive-detours/`。
- 新增 `Audit/ReadingOne.lean`：写法一不是写法二、计数与答案无关、同一个环境里按 \(m\) 分情况，共 10 条新定理，没有改动任何已有定义（§6.5、§7.4）。
- 结构层、无机器的要求、每一轮同一个计数（`chainM_rounds`、`chainM_loop`）、官方对象上的 `ClayStepsRuleM`，以及 \(\exists\) 步带 \(\sigma_{\mathrm{SAT}}\) 的官方分量（`accessForm_official` 等）。没有新增或改动定义，`chainM` 不变。
- 围绕「损耗」与「必须完成的任务」写了若干条不同的链（`chainL`、`chainC`、`chainF`、`chainG`、`chainH`、`chainI`、`chainJ`，分别在 `TaskLoop.lean` 至 `SearchFromDecision.lean` 里），它们不在本文主线上，保留在仓库里并通过 comparator；本文只用到其中引入的共用读集与「必须完成的任务」（`compTaskI`，`RequiredTask.lean`）等对象，以及 §7.9 引用的 `chainJ`（连同 `SearchMachine.lean` 里的 `chainK`）。其中一次只改措辞：把「第二次压缩」读作「必须完成的任务」。
- 搜索写成官方的一台机器；读集读法作为官方 1 bit 目标的定理（`readSet_forced`、`chainR`）；`pp_closed`、`rel_eq_conj_clauses` 等改成构造性证明（陈述不变）。
- 没有最后一轮作为定理（`nextRound_same_open`、`rounds_unbounded`、`no_round_empty`）；`approach_never_ends`。同时证明了：从规则 1.2 推出「完成目标的推导 ⇒ 某一轮任务为空」这条对应，等价于 \(\neg(\mathbb{N}\models\sigma_{\mathrm{SAT}})\)（`roundEmpty_correspondence_iff`、`roundEmpty_correspondence_iff_target`，`NoLastRound.lean:61, :74`），也就是断言一端，所以按规则不证、停止。
- `chainT`（两端的结论、必须完成的任务的事实与 `verumM` 写在一起）。
- `chainO`，每一端经由「必须完成的任务一直不空」推出（§7.2）。
- `stepsRuleM_envOfSat_iff`、`firstSteps_cannot_supply`；\(k\) 与 \(n\) 的往返（先用 `firstSteps` 写，后改成只用官方对象的版本）；`RulesM.lean`、`NoLastRound.lean` 的注释更正（陈述全部不变）（§7.5、§7.7）。
- 新增 `Audit/OfficialMatch.lean`，4 条定理：`settlesAt_official`、`taskCells_official`、`firstSteps_official`（三个定义各自的官方对应，只针对 `envOfSat`）与 `shortcut_task_as_m_grows`（`chainK` 与 \(m\) 增长合成一条）。没有新增或改动任何定义，不断言任何一端，`chainO` 不变（§7.5、§7.9、§11）。
- 新增 `Audit/DeriveShared.lean`（7 条）、`Audit/SelectionTask.lean`（5 条）、`Audit/OfficialK.lean`（5 条），共 17 条定理：交下步里 \(k\) 与机器定在 \(\forall x\) 之前并对上官方的（机器，\(k\)）；逐实例的选择含目标的解，读 = 共用部分 + 任务部分；按候选求和的编码长度；官方列表编码下的往返。没有新增或改动任何定义，不断言任何一端，`chainO` 不变（§7.7、§7.10、§11）。
- 在 `Audit/OfficialK.lean` 末尾新增 1 条定理 `deliveryStep_data_length_free`：交下步的（机器，\(k\)）对除实例变量之外的每一组赋值是同一对，这一步的公式在每个实例上就是窗口 \(\lvert x\rvert^k+k\) 的测试，任何只由这一对决定的数据在所有实例、所有长度上取同一个值。没有新增或改动任何定义，不断言任何一端，`chainO` 不变（§7.10）。

**A.3 时间层级对角句子与 \(\mathsf{PA}\) 内部的推导。** 较早的写法详细写了非退化的时间层级对角句子 `ρDiagTH`（`PinnedTH.lean:127`）、它的否定在 \(\mathsf{PA}\) 内部的纯语法推导（`PA_diagSent_TH`，`PADiagSent.lean:37`；`PA_not_σOf_TH`，`PAOff.lean:130`），以及标记系统的证明变换 `Tm_proves`（`Hacc.lean:456`）。这些在当前提交中仍然通过检查，结论 `diagTH_transfer_uncond` 改在新规则下陈述（§9.4）。
