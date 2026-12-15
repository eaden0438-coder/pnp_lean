# 评估：Schaefer 六元钥匙 / Horn / XOR 计数交付

文件：checks/draft_schaefer.lean（由 draft_read_proj.lean 复制而来）
提交：7c9021a（第 1 部分 Schaefer + NAE），b43c8db（第 2 部分 Horn），第 3 部分 XOR（见 git log）
编译：`timeout 700 lake env lean` 通过，0 error，0 sorryAx；新定理的公理只有 propext / Classical.choice / Quot.sound。

## 1 NAE 修正（Schaefer 六元钥匙）
- SC2S Γ xa kb := NoSchaefer Γ ∧ SecondCompressionTask xa kb，其中 NoSchaefer 指 Γ 不在 const0、const1、AND、OR、majority、minority 任何一个下封闭。
- noSchaefer_cnf / noSchaefer_presents / noSchaefer_nae：3-SAT、satFormula 的每种表示、NAE 都不在这六个下封闭。
- sc2S_free：在自由 n 处成立；sc2S_whitebox：在白盒 n 处对所有 Γ 都不成立。
- twoSAT/horn/dualHorn/xor/ones/zeros_noSC2S：这六个环境在每个 n 处 SC2S 都为假。
- nae_blocked_free、threeSAT_blocked_free：在自由 n 处被挡住；whitebox_deliveredS：白盒仍然交付（包括 NAE、3-SAT n=1）。
- sat_side_chain_schaefer（只用 hCon，适用于任意 NoSchaefer Γ）以及 _cnf 版本：两端都推不出；clayDerivesSch_verum：⊤ 可推（非平凡）。

## 2 Horn 计数交付（判定目标）
- 用 GAC 不动点 gacStar（iterG，2n 轮）。horn_decision：在 AND 封闭的环境里，有解 ⇔ 每条约束都有满足元组，并且每个变量都有一个 GAC 值（把 GAC 支撑用 AND 粘起来，得到最小解）。
- 代价 ≤ 644·N³，k = 644 固定（hornProc_meets）。horn_deliveredC / horn_deliveredSch 在自由 n 处交付。
- 目标选判定（Clay 的 1 bit 答案）：AND 粘合只给出最小解；Clay 的问题是判定问题，CCorrect 就是 ans = true ↔ 有解。
- dual-Horn：未做（需要把整套 OR 对偶的 GAC 证明重写一遍，不算便宜）。dualHorn_noSC2S 已有。

## 3 XOR 计数交付（GF(2) 高斯消元）
- gElim：以第一条非空方程最小的变量为主元，对其余方程做对称差。gElim_spec：结果为 true ⇔ 方程组有解（按长度归纳）。
- oddSet/con_sat_iff：约束翻译成 GF(2) 方程，重复出现的变量相消。
- 代价 = Σ(w+1)(n+1) + m²(n+1) + 2 ≤ 12·N³，k = 12 固定（xorProc_meets）；xor_deliveredC / xor_deliveredSch 在自由 n 处交付，目标为判定。

## 4 保留
2-SAT / all-ones 的 k=170（twoSAT_deliveredS, ones_deliveredS）、3-SAT 白盒 n=1 交付、verum，全部仍在。

## 注
代价模型按基本检查（集合成员、元组枚举、对称差的逐位操作）计数，不是图灵机模拟；这是后续条目，本轮未开始。
taskLoop_vs_ruleText 仍只是诊断项，不是阻碍。
