# 归档：被替换的定义（不是删除）

以下是 6049b00 时 Audit/RulesM.lean 中的原定义，完整差异见 RulesM.diff：
- `minCover Γ S := Classical.choose (Nat.find_spec (exists_cover Γ S))`
- `firstSteps Γ x := roundCells Γ x 0`
- `ExpKept Γ := ∀ m, 2 ^ m ≤ 2 * (keptCands Γ m).card + 2`

- `minCover`：在所有最小覆盖集中，按固定的 colex 序取第一个，不用 Classical.choose。
- `firstSteps := taskCells`：对所有判定集 R 取最小值，即 min over settling R of Σ candTotalCells。
- `ExpKept`：改用 `settleCard`（最小判定集的大小）。

旧的定义展示条目是 pa_firstSteps_def 和 pa_ExpKept_def，其原文见 pa_entries_old.txt。
