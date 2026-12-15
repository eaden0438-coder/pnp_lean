# 评估：投影接口

文件：`checks/draft_projection.lean`（draft_task_loop.lean + section Projection）。
- 编译：0 error，0 sorry。
- 公理：只用到 propext / Classical.choice / Quot.sound。

## (1) 吞并与 Galois 对（全部是定理）
- `swallow_spec`：每个 w 元布尔关系 R，都恰好是一个 3-CNF 关系对辅助变量做 ∃-投影的结果。
  - 构造：每个被排除的元组 u 配 w+1 个辅助变量 s(u,j)，含义是"前 j 个坐标已经离开 u"。
  - 子句：¬s(u,0)、s(u,w)，以及 ¬s(u,j+1) ∨ s(u,j) ∨ (x_j ≠ u_j)。
- `swallow_width`：每个子句宽度 ≤ 3。
- `swallow_counts`：子句数 ≤ 2^w·(w+2)，辅助变量数 = 2^w·(w+1)。
- `galois_pair`：对任意语言 L，多态只有投影 ⟺ 每个关系都可由 L 加等号 pp-定义（∧ 与 ∃-投影）。反方向用的是"全输入列关系"。
- `threeSAT_galois_pair`：3-SAT 的情形。"多态只有投影"和"用投影吞并一切"是同一个事实的两面。

## (2) 目标侧的 W（定理）
- `TaskW xa kb W`：W 由外部给定的压缩任务（不再存在量化 W）。`taskW_task`：TaskW ⇒ SecondCompressionTask。
- `projected_space`：第一步的目标 ∃σ 把 n 个变量的整个赋值空间投影掉，其大小为 2^n。
- `projW xa f := 2^{inputLen(xa f)}`：被投影掉的赋值空间的大小。它由目标的 ∃ 结构决定，与任何过程无关。
- `projW_task`：在 free n 上，TaskW 用这个目标侧的 W 成立。n 的无界范围来自命题 A，比较用的是 `exp_dom`（2^m 终将超过 r⁻¹(m^k+k)），这是关于空间大小的算术事实，不是关于计算时间的断言。
- 结论：W 不再自由，而是由目标导出。但它是空间大小，不是计算量。

## (3) 终点：没有变化
- `projW_does_not_bind`：2-SAT 的 free-n 数据与 3-SAT 相同，所以目标侧 W 也相同、TaskW 同样成立，而 2-SAT 的计数过程照样交付（k = 170）。这个 W 不约束任何过程的计数工作量。
- `wiring_projW`（诊断，不断言任何一边）：加入目标侧 W 之后，"任务挡住每个计数交付"仍然等价于"没有正确的计数过程落入 n^k+k"。

剩余命题原文（与 相同）：“对 cnfLangS 上每个逐实例正确的计数过程 P 和每个限定规模的实例族，在 free n 的步数据上，P 的计数代价不落入 n^k+k（¬meets）。”

这是 ∀ 过程 ¬fits，属于 ¬InP 形状。本轮没有尝试，也没有新增规定。

## 非平凡性（沿用）
- 2-SAT、全 1：k = 170。
- 白盒 n：whitebox_deliveredC。
- ⊤ 可导出：clayDerivesC_verum。
- NAE：Step B 不覆盖（nae_check）。
