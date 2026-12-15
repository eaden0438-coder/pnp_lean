# 评估：直接读取 = 投影访问；读取/解的桥；按任务与 n 键控的循环（含 补充）

文件：`checks/draft_read_proj.lean`（draft_projection.lean + section ReadProj），提交 e18681c。
- 编译：0 error，0 sorry。
- 公理：只用到 propext / Classical.choice / Quot.sound；read_is_projection 不依赖任何公理。

## (1) 读取即投影（定理）
- `read_is_projection`：一次计数的 1-bit 读取，就是坐标投影 π_a。
- `dtree_complete`：由 1-bit 读取构成的过程（决策树）可以实现实例比特上的任何函数。

## (2) 桥：不成立，给出反例（定理）
- `read_bridge_counterexample`：
  - 实例编码为比特：每个比特表示一个赋值是否被排除，`solI_instB` 证明这个编码正确。
  - 求解器 solB 的每个输出坐标都是一棵读取决策树。
  - 只要实例有解，solB 就写出一个解。
  - 但在 SAT 环境中，从空集出发，任何多态组合都得不到任何东西。
- 原因：投影读取作用在实例坐标上，在那里可以达到一切函数；Pol 约束的是对解坐标的 x-盲组合。两者不重合。

## (3) "压缩过程到达最后一轮"作为交付条件（定理）
- `RoundC`：再一轮交回的是同样的工作量（1.1：时间压缩不减少 1-bit 步数）。`roundC_work` 证明各轮工作量不变。
- `lastRoundC_iff`：到达最后一轮 ⟺ 计数代价落入 n^k+k。`lastRoundC_whitebox`：在白盒 n 上就是该点的代价落入界内，即规则文本本身。
- `twoSAT_lastRound`：2-SAT 在第 0 轮结束，k = 170。
- `lastRound_is_process_statement`：在 free n 的 cnfLangS 上，"每个正确过程都到不了最后一轮"⟺ ∀ 过程 ¬fits，即 ¬InP 形状。没有使用它。

## (4) 按任务与 n 键控的循环
- `SC2 Γ xa kb := OnlyProjectionsS Γ ∧ SecondCompressionTask xa kb`：环境没有切块结构，并且 n 无界。
- 相关定理：
  - `sc2_threeSAT_free`：3-SAT 在 free n 上 SC2 为真。
  - `sc2_threeSAT_whitebox`：3-SAT 在白盒 n（包括 n = 1）上 SC2 为假。
  - `sc2_twoSAT`、`sc2_ones`：2-SAT、全 1 在任意 n 上 SC2 都为假（因为有多数多态）。
- `MeetRoundT` / `LastT`：只有当任务是二次压缩时才有再一轮。`lastT_iff`：LastT ⟺ ¬SC2 ∧ t0 落入界内。
- 非空、不阻挡白盒：
  - `threeSAT_whitebox_deliveredT`：3-SAT 在单个白盒 n 上可以交付。
  - `deliveredT_whitebox_iff`：在白盒 n 上，DeliveredT ⟺ 正确 ∧ 代价落入界内（规则文本）。
- `twoSAT_deliveredT`：2-SAT 在 free n 上交付（k = 170）。
- `threeSAT_free_noLast`：3-SAT 在 free n 上循环没有最后一轮。
- `sat_side_chain_task`：在按任务键控的全计数编码 ClayDerivesTK 下，σ_SAT 与 ∼σ_SAT 都不可导出，只用 hCon。
- `taskLoop_vs_ruleText`（诚实检查，诊断）：
  - 在 free n 的 cnfLangS 上，DeliveredT 挡住每一个过程，包括代价落入界内的正确过程。
  - "DeliveredT 在 free n 上与规则文本交付 DeliveredC 重合" ⟺ ∀ 过程 ¬fits。

## 结论
- `sat_side_chain_task` 是定理，但它依赖 SC2 的键控方式。键控用的是 OnlyProjectionsS（环境），而不是过程自己的代价。
- "x-读取过程在 cnfLangS 上的任务就是二次压缩"不能单由 step1_is_step2_goal 推出：那条定理是在旧编码中、经条款 (b) 证出的。在全计数下，对应的是 counted_target_is_task，它给出"交付 ⟺ 正确 ∧ 代价落入界内"。
- 因此键控仍然承载 停下的那句话，原文：“在只有投影的环境（cnfLangS / satFormula 的任一呈现）中，逐实例正确的计数过程 P 的计数步就是进入规则循环的步：P 只能经规则循环的最后一轮（lastMeetAt）交付，即使其计数代价落在 n^k+k 内也不算交付。”
- 不加这句时剩下的命题，原文：“对 cnfLangS 上每个逐实例正确的计数过程 P 和每个限定规模的实例族，在 free n 的步数据上，P 的计数代价不落入 n^k+k。”这是 ¬InP 形状。

## 非平凡性
- 2-SAT、全 1：k = 170。
- 3-SAT 白盒 n（包括 n = 1）：可以交付。
- ⊤ 可导出：clayDerivesTK_verum。
- NAE：NAE 有取反这个非投影多态，所以 SC2 对 NAE 为假，按任务键控的循环挡不住 NAE；Step B 的过程也不覆盖它（nae_check）。按 OnlyProjectionsS 键控会放过 NAE，这一点如实报告。
