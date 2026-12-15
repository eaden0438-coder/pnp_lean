# 评估：大环境视角写入链

文件：`checks/draft_whole.lean`，由 draft_partial.lean 复制，新增 section Whole。
- 编译：0 error，0 sorry。
- 公理：只用到 propext / Classical.choice / Quot.sound，部分定理不依赖任何公理。
- 未使用模型、可靠性或完全性；没有 ¬InP；没有机器量化；没有下界。
- 已提交的文件、φ_Clay、acceptsWithin、build、34c1dc8 都没有改动。

## 新定理（全部是定理，没有新的定义性规定）
- `carved`、`galois_carve`：每个小环境都是从大环境 allRelS 切出来的一块。关系越多，多态越少。
- `allRelS_onlyProjections`：大环境只有投影。
- `threeSAT_ppUniversal`：每个布尔关系（任意元数）都可以由 3-SAT 的关系加等号 pp-定义（Galois + 只有投影）。所以 3-SAT 就是大环境本身。
- `presents_whole`：satFormula 的任意呈现都能 pp-达到大环境中的每个关系。
- `whole_env_no_local_glue`：对 satFormula 的任意呈现，以下同时成立：
  - pp-全称；
  - 只有投影；
  - 任何多态粘合都只交回某个输入；
  - 多数入口 EntryP 和 AND 入口 EntryH 都为空。
- `local_k_not_enough`：对每个固定宽度 k，SAT 环境 cnfLangS 中存在一个实例和一个全赋值：它在任意 ≤ k 个变量上的限制都能扩展成解，但它本身不是解。实例是 k+1 宽的正子句，赋值是全假。(2,3) 宽度、只用 3-子句的版本是 已有的 `free_glue_wrong`。
- `carved_block_delivers`：在多数封闭的块里，入口 = 解集（保留已有的结果）。
- `shortcut_dichotomy`：对任意环境、任意实例，二者必居其一：
  - 环境带有非投影多态（切块带来的结构，捷径可以借用）；
  - 环境只有投影，两个不计数入口都为空。
- `step1_is_step2_goal`（新链接）：在 SAT 环境中，对任意逐实例正确的 O、任意实例、任意开放目标：交付该步 ⟺ 该步数据不交出第二次压缩任务，并且交给的 t 落入 n^k+k，也就是规则循环中的 算完。完成第一步就是第二步的目标。
- `step1_goal_free_n`：在 free n，SecondCompressionTask 成立（命题 A），交付即满足它。
- `carved_delivers_with_task`：对照。2-SAT 块在第二次压缩任务成立时也能交付，因为它借用了结构。
- `clayDerivesE_sat_eq`：在 SAT 环境中，已有的部分入口导出概念与已有的计数导出概念完全一致。
- `sat_side_chain_whole`：链。

## 剩余条款
- 在 SAT 侧已经不再需要。`clayDerivesE_sat_eq` 是定理，因为入口为空。这条条款现在只用于结构化切块（2-SAT、全 1）的非平凡交付。它在那里仍然是规定：`entryP_reads_instance` 证明入口依赖 x。
- SAT 链仍然依赖已有的条款 (b)，原文：“O 中依赖实例的部分（countedPart，随 I 改变的输出）是读取 x 的计算：按 1.1–1.3 它只能经计数轮（lastMeetAt，规则循环）交付，不经交付入口。”它体现在 DeliveredO 的定义中，没有被推出。

## 未形式化
- 3-SAT 不具有有界宽度（Feder–Vardi；Barto–Kozik 的有界宽度刻画）：对每个 k，k-相容性算法都不能判定只用 3-子句的 3-SAT。这里只证明了 cnfLangS（含任意宽度子句）上"k-局部相容的全赋值不一定是解"，以及 3-子句的 (2,3) 见证。
