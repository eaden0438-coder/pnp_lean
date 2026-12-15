# 归档：带运行前提 hW 的桥（不是删除）

以下内容在 3cc7f2f 时位于 Audit/CellsOnMachine.lean，带有运行前提 hW（"运行写出了第一步的各格"）：
- `loss_zero_of_run`
- `no_run_fits_envOfSat`

对应的 Challenge/Solution 条目是 x_loss_zero_of_run 和 x_no_run_fits_envOfSat。

它们由 Audit/RunPremiseRemoved.lean 中不带前提的定理取代：
- `fitSteps_eq`
- `loss_zero_iff_fitSteps`
- `fitSteps_exceeds_envOfSat`

按规则 1.2，拟合过程本身就是一个计算。fitSteps 是写出这些格的计算在官方 Env 模型上的步数，定理证明它恰好等于格数。

