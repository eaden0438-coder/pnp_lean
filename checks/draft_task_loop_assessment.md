# 评估：全计数下把第二次压缩任务接入规则循环

文件：`checks/draft_task_loop.lean`（draft_counted_all.lean + section TaskLoop）。
- 编译：0 error，0 sorry。
- 公理：只用到 propext / Classical.choice / Quot.sound。

## 新定理
- `counted_target_is_task`（cnfLangS）、`counted_target_is_task_presents`（satFormula 的任意呈现）。在 free n 上，对任意计数过程 P、任意实例族，以下三点同时成立：
  - 两个入口都为空（定理）；
  - 目标交出第二次压缩（命题 A）；
  - 交付 ⟺ P 正确，且 P 的整个任务落入 n^k+k，即完成第一步 = 第二步目标。这一项是定义展开，前两项是定理。
- `loop_free_n`：free n 上规则循环没有最后一轮（只用命题 A，不涉及 P、不涉及代价）。
- `loop_closes_whitebox`：非空性。同一个循环在封闭白盒数据上有最后一轮，不是 be5ab56 那种"构造子总存在"。
- `secondCompressionTask_iff_unbounded`：诚实检查。现编码中 W 是存在量化的，所以 SecondCompressionTask ⟺ 沿步数据输入长度无界（k 相同）。没有最后一轮完全来自目标的 n 无界；编码里的 W 不绑定任何计算量。
- `loop_does_not_block_counted`：free n 上循环没有最后一轮，同时 2-SAT 的计数过程交付（k = 170）。所以"没有最后一轮 ⇒ 未交付"在全计数编码下是假的。
- `wiring_is_process_statement`：诊断，不断言任何一边。在 cnfLangS 的 free n 上，"循环没有最后一轮挡住每个计数交付"与"没有正确的计数过程落入 n^k+k"逻辑上是同一个命题。

## 停在这里（原文）
“在只有投影的环境（cnfLangS / satFormula 的任一呈现）中，逐实例正确的计数过程 P 的计数步就是进入规则循环的步：P 只能经规则循环的最后一轮（lastMeetAt）交付，即使其计数代价落在 n^k+k 内也不算交付。”

理由：
- 不加这句：全计数规则文本下，交付 = 正确 + 计数代价落入界内。这时要证 ¬ClayDerivesC σ_SAT，按 wiring_is_process_statement，就是 ∀ 过程 ¬fits，属于 ¬InP 形状。
- 加这句：它覆盖了规则文本本身的交付条件，而且只对无结构环境起作用，是一条新的定义性禁令。
- 无条件地接入（所有环境都这样）：按 loop_does_not_block_counted，2-SAT 会被过度阻挡。
- 另外，按 secondCompressionTask_iff_unbounded，现编码中的 W 是自由的。要让 W 成为"非零损耗下 n 的计算量"，W 就必须是某个过程的计算量，这又回到 P 的代价。

## SAT 链
- 全计数编码 ClayDerivesC 下：没有证出。
-已有的旧编码 `sat_side_chain_whole`（只用 hCon，依赖条款 (b) 与语言盲循环）仍然成立。

## 非平凡性（沿用）
- 2-SAT、全 1：k = 170。
- 白盒 n：whitebox_deliveredC。
- ⊤ 可导出：clayDerivesC_verum。
- NAE：Step B 不覆盖（nae_check）。
- Horn、XOR：本轮没有写计数过程。
