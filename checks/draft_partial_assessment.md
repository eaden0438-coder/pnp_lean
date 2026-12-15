# 评估：部分赋值入口（修复 1cbfdd4 对 2-SAT 的过度阻挡）

文件：`checks/draft_partial.lean`，由 draft_counted.lean 复制，新增四个 section：Partial、Entry、Chain、Horn。
- 编译：`timeout 700 lake env lean`，0 error。
- 无 sorry。所有新定理的公理只用到 propext / Classical.choice / Quot.sound，有几条不依赖任何公理。
- 未使用模型、可靠性或完全性；没有对机器量化；没有 ¬InP；没有下界。
- 已提交的文件、φ_Clay、acceptsWithin、build、34c1dc8 都没有改动。

提交：301860d（part1）、2f02e5f（part2）、part3 和本 md 见 git log。

## 1. 2-SAT 一般情形：已证（任意实例、任意 n）
- `extend_maj`：路径相容族上，局部相容的片段可以扩展到新变量。新变量的值取三个子片段扩展值的多数，这就是多数粘合（maj3_glue）。
- `glue_full`：逐个变量用多数粘合，得到全赋值。
- `twoSAT_general`（二元约束版本）：有解 ⟺ (2,3)-相容族非空。`twoSAT_glued_solution`：有解时，多数粘合得到的就是一个解。
- `bp_majority`（Baker–Pixley，布尔、多数、**任意元数**）：多数封闭的关系，若包含某元组的全部 2-投影，就包含该元组。
- 用约束语言 Con Γ n 表述（任意元数）：
  - `Frag`：局部读取，每条约束只在自己的 scope 上读；
  - `Fam23`：(2,3)-相容族，即 Frag 的最大路径相容子族；
  - `EntryP Γ I := {t | ClosedS Γ opMaj ∧ t ∈ Glued I}`，粘合只由环境多态授权。
- `entryP_correct`：入口交付的都是解。`entryP_eq_sol`：多数封闭的环境下，入口 = 解集。`entry_glues_solution`：有解时，由多数粘合构造出一个解。

## 2. 投影不能粘合 / 自由粘合会粘出 3-SAT 错解：已证
- `proj_glues_nothing`：投影轮只交回某个输入。
- `sat_glue_is_proj`：SAT 环境的每个多态都只能按投影粘合。
- `entryP_empty_of_proj` 和 `entryP_sat_presents`：在只有投影的环境里（SAT 本身，以及 satFormula 的任意呈现），入口为空。这是定理，不是规定。
- `free_glue_wrong`：对 x₀∨x₁∨x₂，在任意 n ≥ 3，全假赋值在每一对变量上都与 (2,3)-族相容，但不是解。所以去掉多态授权的自由粘合不正确；授权是目标正确性要求的。

## 3. SAT 链：已证，只用 hCon
- `sat_side_chain_partial`：对任意逐实例正确的 O，σ_SAT 与 ∼σ_SAT 都不可由 ClayDerivesE 导出。取 G := 解集，S := ∅，n ≥ 3。
- 证法：`start_sat` 证出 SAT 环境的入口为空，于是归约到 已有的 `sat_side_chain_counted`。

## 4. 非平凡：已证
- `twoSAT_partial_delivers`：任意 2-SAT 实例、任意 n、从 ∅ 出发、在 free-n 步（SecondCompressionTask 成立）上，入口在第 0 轮就闭合目标。1cbfdd4 的过度阻挡已去掉。
- `ones_partial_delivers`：全 1 环境同上（`onesLangS_maj`）。
- `maj_partial_delivers`：对任意多数封闭的环境都成立。
- `whitebox_partial_delivers`：单个白盒 n 经计数循环交付。
- `clayDerivesE_verum`：⊤ 可导出。

## 5. Horn（AND）：部分完成
- 已证：
  - `entryH_correct`：GAC 域取最小值后做 AND 粘合，得到解（任意元数）；
  - `entryH_glues_solution`：有解时，入口非空；
  - `entryH_empty_of_proj`：SAT 环境无 AND 多态。
- 未接入链：AND 粘合只交付最小解，不交付全部解。目标 G := 解集时残差可能非空。要接入，需要把 Horn 的目标改成"交付一个解"，或者证明 Horn 用别的粘合也能交付全部解。本轮没有做。

## 6. 克莱规则编码与目标正确性之外仍然成立的条款（规定，不是推出）
**原文：“入口可以使用局部读取加多态粘合（不计数）；其余依赖 x 的工作计入计数。”**

- `entryP_reads_instance` 证明入口确实依赖 x：两个 n = 1 的 2-SAT 实例得到的入口不同。所以"这部分不计数"不能由 已有的 x-依赖分类推出，它正是新增的规定。
- 这条规定在形式上就是 `ClayDerivesE O Γ I G S := ClayDerivesO O Γ G (S ∪ EntryP Γ I)` 这个定义。
-已有的条款 (b)（countedPart 只经计数轮）仍然是规定，原样保留。
- 提示：现实中 (2,3)-相容性的计算本身是多项式时间的读取工作。如果按 1.1–1.3 也计数，2-SAT 会回到计数循环，在 free n 上再次被阻挡。"不计数"的授权完全来自这条条款。
- 范围说明：授权在定义中只写了多数一种多态（Horn 的 AND 单独写，未合并）。"任意环境多态都可授权粘合"的一般定义没有形式化；对 SAT 环境，这由 sat_glue_is_proj 和 proj_glues_nothing 覆盖。
