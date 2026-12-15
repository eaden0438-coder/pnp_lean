# 定义审计：sat_side_chain_schaefer(_cnf) 实际依赖的全部定义

方法：在 draft_schaefer.lean 的副本上用元程序，从 `PCNPStep2.sat_side_chain_schaefer_cnf` 出发，遍历所有常量的类型和值（包括定理证明体），收集本项目中的 def / abbrev / inductive / structure。Foundation/Mathlib 的库定义（𝗣𝗔、LK、Entailment.Consistent 等）不算在内。结果：本文件 61 个、项目模块 50 个（含 Env.* 图灵机及结构投影），自动生成的辅助常量不计。
诊断文件：checks/draft_def_audit.lean = 草稿 + section Audit。0 sorry，公理只有 propext / Classical.choice / Quot.sound。
- zeroCost_deliveredC：DeliveredC 在每个环境、每组步数据上都可满足（声明代价 0、答案取判定谓词本身）。
- deliveredSch_unfold：DeliveredSch ⇔ DeliveredC ∧ ¬(NoSchaefer Γ ∧ 固定 k 下 n 无界) ∧ t0 落入界内。
- cnf_block_is_keying：3-SAT 自由 n 上，DeliveredC 成立（零代价过程），同时每个 P 的 DeliveredSch 都不成立。

## (R) Clay 规则 / 官方目标的编码
1. φ_Clay 组（PCNPStep2.SigmaSAT，已提交基础）：σ_SAT, σ_SAT_matrix, satFormula, satGraph, satChar, acceptsWithinFormula, acceptsWithinGraph, acceptsChar, polyBoundGraph, polyBoundChar。官方目标 ∃e∃k∀x∃t(t = |x|^k+k ∧ (accepts ↔ SAT))。
2. acceptsWithinCheck（UniversalPrimrec）+ Env.*（TuringMachine, Config, Dir, step, run, init, applyDelta, IsHalting 等，PCNP.Environment）：官方机器模型，对应 1.1、1.2。
3. polyBound、inputLen：1.3 的 n^k+k；1.7 的显式长度。
4. SAT 编码组（MachineCodes/DecoderPrimrec/SatPrimrec）：isEncCNF, decCNF, decodeCNFWord/Clause/Literal, evalCNFBits, assignmentBits, satCheck, satCheckBits, satNatCheck, actEquiv, descEquiv, keyEquiv, signTypeEquivFin。官方 SAT 语言的编码。
5. accessMatrix、accessForm：σ_SAT_matrix 的成分分解，`σ_SAT_matrix_access` 由 rfl 得到，不加条件。
6. negTargetBody：目标体的句法否定（∀t ∼matrix，x = #0）。
7. exsData、targetData、stepU、meets：从步的项读出 (n, k, t)。k 取自赋值尾部，按 1.3 先 ∃k 后 ∀n、按机器固定；meets = 代价 ≤ n^k+k（1.3）。
8. 推导簿记：StepOf（Delivery 模块）、AncEqK、StopEqA、StopEqK、AncNeX、StopNeX、unshiftDeriv。用于定位推导的步（2.2.1 步 3 中“推导的每一步”）。在 ClayStepsSch 中 StepOf 只出现在全称前提位置，只缩小受审的步，不增加条件。
9. CCorrect：ans = true ↔ 有解。这就是官方 1 bit 判定答案。

## (T) 含义由定理支撑的谓词
1. CutFreeForm：hauptsatzForm（Foundation hauptsatz）给出每个证明的无切形式。
2. 目标的约束编码：LangS, Lang, ofLang, Con, SolI, clauseRel, cnfLangS, threeSATLang, InstFam。与官方 SAT 的一致性：satNat_iff_SATΓ（SatNat x ↔ SATΓ cnfLangS x）。
3. 多态词汇：Closed, ClosedS, ClosedL, ClosedP, op0/op1/opAnd/opOr/opMaj/opMin, OnlyProjections, OnlyProjectionsS, PPDefinable, Atom, ppRel, relZero/relOne/relAnd/relOr, unitV。都是标准数学定义，只在定理里用（pol_threeSAT_proj → onlyProjections_cnf → noSchaefer_of_only）。OnlyProjectionsS 不再是钥匙，只是定理链中的一个环节。
4. NoSchaefer：由 noSchaefer_cnf、noSchaefer_presents、noSchaefer_nae 证明成立；对 2-SAT/Horn/dual-Horn/XOR/全1/全0 由 *_noSC2S 证明不成立。
5. SecondCompressionTask：实际内容 = 固定 k 下 n 无界（secondCompressionTask_iff_unbounded，W 是存在的，不绑定任何计算量）。在推导步数据上由 secondCompressionTask_exs、secondCompressionTask_target（命题 A (iii)）证明；白盒 n 上由 not_secondCompressionTask_closed 证明不成立。注意：名字里的“压缩任务”在 Lean 文本中没有内容，内容只是 n 无界。
6. SC2S = NoSchaefer ∧ SecondCompressionTask：作为谓词，两个合取项都有定理支撑（sc2S_free / sc2S_whitebox）。

## (S) 既不是规则编码也不是定理的规定
1. MeetRoundSch（第 7024 行起），构造子 `again`：
   `MeetRoundSch Γ xa kb t0 i W → meets xa kb W → SC2S Γ xa kb → (∀ f, j f < stepU xa kb f) → MeetRoundSch Γ xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)`
   规定：SC2S 一成立就存在下一轮，与过程 P 及其代价无关。规则 1.1–1.3 没有“环境无 Schaefer 结构且 n 无界 ⇒ 还要再来一轮”这一条。哪一步也没有把它证明为定理：SC2S 是定理，但“SC2S ⇒ 下一轮”是这个构造子规定的。
2. LastSch：`∃ i W, MeetRoundSch Γ xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundSch Γ xa kb t0 (i + 1) W'`。由 lastSch_iff，它 ⇔ ¬SC2S ∧ meets t0，即增加了条件 ¬SC2S。
3. DeliveredSch：`DeliveredC P inst xa kb ∧ LastSch Γ xa kb t0`。由 deliveredSch_unfold，它 = 规则文本交付 ∧ ¬(NoSchaefer Γ ∧ n 无界) ∧ t0 落入界内。这就是 停下的那句话的变体：把“只有投影”换成“没有 Schaefer 六元”，内容变成“无结构环境在自由 n 上只能经最后一轮交付，即使计数代价落入 n^k+k 也不算”。cnf_block_is_keying 证明：3-SAT 自由 n 上的阻挡完全来自这个合取项。
4. ClayStepsSch：对每个交付步（accessForm 步）和每个否定目标步（negTargetBody 步）要求 `∃ P inst, DeliveredSch …`。链在这里使用 (S)3：sat_side_chain_schaefer 的两端都经 `((lastSch_iff …).1 hL).1 ⟨hΓ, secondCompressionTask_exs/target …⟩` 得到矛盾，用到的正是 ¬SC2S 这一合取项，DeliveredC 部分从未用到。
5. ClayDerivesSch：外壳 `∃ p, ∃ q : CutFreeForm p, ClayStepsSch Γ q.val` 是 2.2.1 步 3–4 的框架（R），但内容继承 (S)4。
6. CProc.cost / DeliveredC 的计数代价：cost 是过程自己声明的数，不与任何执行（1.1 每格一步、1.2）绑定。zeroCost_deliveredC：零代价过程在每个环境、每组数据上都满足 DeliveredC。另外 inst 在 ClayStepsSch 中是存在量化的，不与步的 x 绑定，也不要求 Sized。方向：这是把规则削弱成空条件，不是阻挡来源。对应以后的 TM 模拟条目。

## 旧草稿的遗留
EntryP、条款 (b)、MeetRound/lastMeetAt(循环）、MeetRoundT/LastT（OnlyProjections 钥匙）都不在依赖闭包中（元程序遍历已确认）。OnlyProjectionsS 只作为定理链 noSchaefer_of_only 的前提出现。

## 计数（按组）
(R) 9 组，(T) 6 组，(S) 6 项。
(S) 非空，按要求停在这里，没有改写任何定义。
