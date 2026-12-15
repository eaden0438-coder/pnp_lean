# 存档：全有或全无的 `CandFolded`（不在构建里）

 要求：剩下几个候选，必须由环境自己的运算实际做了什么来决定，不能由定义的措辞决定。

- 旧的 `CandFolded`（只要环境里有一个合并运算，就把每个候选都算作折回）连同依赖它的声明一起移出了主线：
  `candFolded_of_merges`、`allKept_iff`、`candKept_of_among`、`envOfSat_cand_kept`、`keptCands_merge`、
  `roundCands_merge`、`firstSteps_merge`、`merged_space_fits`、`lossAt_merge`、`lossD_merge`、`fitRuleM_merge`、
  旧版 `target_fitRule`，以及无条件的 `transfer_free` 和 `transfer_unpresented`。
- `removed_and_changed.diff` 是相对 554a525 的完整改动，被删掉的原文都在里面。
- `Challenge_Solution.entries.txt` 是从 comparator 清单里移除的 14 条条目的原文。
