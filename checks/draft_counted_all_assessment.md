# 评估：全部计数（无不计数入口）

文件：`checks/draft_counted_all.lean`（draft_whole.lean + section AllCounted）。
- 编译：0 error，0 sorry。
- 公理：只用到 propext / Classical.choice / Quot.sound。

## Step A：已完成（定义层面）
- `DeliveredC P inst xa kb := CCorrect P ∧ meets xa kb (cost)`：交付只有一个出口，即过程 P 的回答。它的全部步数都计入 n^k+k，不再有 S ∪ EntryP 槽，也没有 x-盲入口。
- `ClayStepsC` / `ClayDerivesC`：在每个交付步上，对按输入长度限定的实例族，存在一个正确的计数过程完成交付。
- `deliveredC_all_counted`：交付时，每个 f 上的回答都在计数界内产生。
- 结果： 条款 (b) 不再是附加规定，它就是这个交付关系本身（1.1–1.3 的规则文本：每格一步，步步计数，k 每台机器固定）。 的入口条款也随之消失。

## Step B：已证（只是算法上界）
- `prune` / `iterP`：路径相容性写成显式迭代。
  - `iterP_fixed`：4n² 轮后到达不动点。
  - `iterP_eq_fam23`：不动点恰好就是 (2,3)-族。
- `pcProc_correct`：在任意多数封闭的块中判定正确（Baker–Pixley 加多数粘合，沿用）。
- `pcProc_cost_le`：cost ≤ 170·N⁵（n、m ≤ N）。
- `pcProc_meets`：cost ≤ inputLen(x)^170 + 170，k = 170 固定。
- `twoSAT_deliveredC`、`ones_deliveredC`：在任意步数据上（包括 free n）都能交付。
- `free_n_twoSAT_counted`：free n 上，语言盲的 SecondCompressionTask 成立，而 2-SAT 的计数过程照样交付。
- `twoSAT_no_workCompression`：以过程自身计数工作量为指标的压缩任务对 2-SAT 不成立。
- 计数模型说明：cost 是按 pcProc 结构声明的初等检查次数（读取 + 4n² 轮 × 每轮 4n²(4n+2) 次检查 + 2）。只有轮数界由定理证明；没有做到图灵机级别的模拟。

## Step C：未闭合
已证：
- `blind_step_adds_nothing`：x-盲的计数步在 satFormula 的任意呈现中什么都不增加。
- `pol_glue_from_empty`：SAT 环境中，从空的部分结果出发做多态粘合，什么都得不到。
- `xreading_step_not_pol`：反例。一个读取 x 的正确步从 ∅ 产生了一个全赋值，而任何多态粘合都产生不了它。所以命题“每个计数步只能用多态粘合”对读取 x 的步是假的。

缺的命题（原文）：“对 cnfLangS（或 satFormula 的任一呈现）上每个逐实例正确的计数过程 P，在 free n 的步数据上，P 自身的计数工作量满足 WorkCompression（对任意 r>0、任意 N，存在输入长度 ≥ N 的实例使 n^k+k < r·cost_P）。”

这就是“∀ 过程 ¬fits”，即 ¬InP 的形状，是被禁止的。所以停在这里。不能把它改写成逐步的多态命题：上面的反例说明那个改写不成立。

## SAT 链
- 全计数编码 ClayDerivesC 下：未证。要证 ¬ClayDerivesC σ_SAT，正好需要上面那条缺的命题。
- 旧编码的 `sat_side_chain_whole` 仍然成立（只用 hCon），但它用的是语言盲的循环（SecondCompressionTask，W 自由）。`free_n_twoSAT_counted` 说明：这个循环条件不是过程自身的工作量。全计数编码下如果仍用它来闭合，2-SAT 也会被同一个条件挡住。

## 非平凡性
- 2-SAT：任意规模的实例族、任意步数据，k = 170。
- 全 1：同上。
- 白盒 n：`whitebox_deliveredC`，穷举过程在单个封闭实例上可以选到合适的 k。
- ⊤ 可导出：`clayDerivesC_verum`。
- `nae_check`：NAE 在取反下封闭（非投影多态），但不是多数封闭，所以 Step B 不覆盖它。"只有投影"这一判据也覆盖不了 NAE。
- Horn、XOR：本轮没有写计数过程。
