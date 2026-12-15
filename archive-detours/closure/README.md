# 存档（阶段 1：闭包判定概念）

- `keptCands_of_allKept`、`roundCands_of_allKept`、`firstSteps_of_allKept`、`completion_requires_merge`：这四条在旧的生成概念下成立，在新的闭包判定概念下不再成立。理由：没有合并运算并不推出所有候选都保留；保留与否还取决于哪些候选是某个实例的唯一解。已由 `keptCands_of_points`、`keptCands_envOfSat`、`firstSteps_of_univ`、`firstSteps_envOfSat` 取代。
- `Challenge_Solution.entries.txt`：从 comparator 清单移除的 5 条条目原文。
- `removed_and_changed.diff`：RulesM、Diag 的改动全文。
