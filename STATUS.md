# STATUS（PCNPStep2，2026-12-02 Asia/Shanghai）

构建：`lake build PCNPStep2` 与 `lake build` 通过；保留文件里没有 sorry；
下表每条定理 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`
（`checks/axioms-kept-archive-detours.log`）。
原稿：`/workspace/artifacts/pnp_derivation/paper_P_C_NP.md`。
绕出去的构造已移到 `archive-detours/`（不参与构建），见那里的 README。

## 按原稿顺序

| 原稿位置 | Lean 名 | 文件 | 证明了什么（白话） | 状态 |
|---|---|---|---|---|
| 题目本身（1.1–1.3、1.5） | `SAT_mem_P_iff_ClayPVersusNP` | ClaySentence.lean | SAT 在 P 里 ⇔ Clay 官方 P=NP 陈述成立 | 已证 |
| 题目本身 | `P_C_NP_Core_iff_Independent`、`P_C_NP_Core_iff_bridges` | Statements.lean | P_C_NP_Core 逐字就是“ZFC 证不出 φ_Clay，也证不出 ∼φ_Clay” | 已证（Iff.rfl） |
| 2.2.1 第一（L192） | `step221_first` | Steps221.lean | 交出的 M（判定 SAT）上，Delivered M k，且对一切 w，t_M(w) ≤ U | 已证（复述 1.3） |
| 2.2.1 第二（L194） | `step221_second` | Steps221.lean | 不另立对象：交出的 M 上 Delivered 就是层 (1) 的 RunsInPolynomialTime；两层不并成一句（这句是写法纪律，Lean 里只体现为不写压缩/任务） | 已证（复述） |
| 2.2.1 第三（L196） | `step221_third` | Steps221.lean | 做成它的过程就是 M 自己的 run：没停机时下一格局是一步 step；停机后不动 | 已证 |
| 2.2.1 第四（L198） | `step221_fourth` | Steps221.lean | 每个 w：第一次停机的步数 m 就是 t_M(w)，t_M(w) ≤ T_M(\|w\|)，m ≤ U | 已证 |
| 2.2.1 第五（L200） | `step221_fifth` | Steps221.lean | n 出现在 U = n^k+k 里，对一切 n：T_M(n) ≤ n^k+k | 已证（复述） |
| 2.2.1 第六（L202） | `step221_sixth` | Steps221.lean | 没有最大自然数（N < N+1）；任给 N 有更长的 SAT 实例，M 在其上仍 t_M ≤ U | 已证 |
| 2.2.1 第七（L204–214） | `step221_seventh` | Steps221.lean | k 取定不随 n（∃k 在 ∀n 前）；每个 n 上 U 有限；一步一个 step；每个 w 在 ≤ U 步内停机（压缩不是另加对象） | 已证（复述） |
| 2.2.1 第八（L216） | `step221_eighth` | Steps221.lean | 原稿此处未展开；推导：每个 n 上 U 有限（趋近于，不是已经）；任给 N 有更长实例，M 用同一个 k 在 ≤ U 步内停机 | 已证（原稿不完整） |
| 碰撞（L220–234） | `collision_221` | Steps221.lean | 同一台 M、同一个 k 上：数学本身一边（没有最大长度）与克莱规则一边（step、格局序列、T_M ≤ n^k+k）碰到一起：每个 w 在 t_M(w) ≤ U 步内停机 | 已证（复述） |
| 2.2.1 八步 + 碰撞（L184–234），同一台 M | `steps221_one_M` | Steps221.lean | 只从交出那一步取一次 M、k，八步与碰撞段的全部事实都在这同一台 M、同一个 k 上 | 已证（拼装；第八步原稿不完整，推导取自） |
| 引理 2–3（L520–526） | `encCNF_length_unbounded` | ClayBound.lean | SAT 实例的编码长度没有最大的：任给 N，有更长的实例 | 已证；只到“长度无界”，不含“n 与无限无法区分” |
| 命题 A（L536–544），1.2/1.3 | `propA_run` | ClayBound.lean | 若 M 满足 T_M(n) ≤ n^k+k，则 M 在每个输入上的格局序列在 ≤ n^k+k 步内停机 | 已证；这是数学一半（1.3），不表达“压缩趋近于无限压缩” |
| 2.2.2（L236–250） | `sec222_process` | Steps222.lean | 过程就是 M 从 init 出发的 run，每步一个 step，t_M(w) ≤ U | 已证（复述） |
| 2.2.3（L252–262） | `sec223_relation` | Steps222.lean | M 固定；n 在 U = n^k+k 的右端里 | 已证（复述） |
| 2.2.4（L264–286） | `sec224_max_digit` | Steps222.lean | 没有最大自然数；每个 N 上 U 有限、长度 N 的输入 ≤ U 步停机；任给 N 有更长实例；k 不随 n（第七、第八为写法纪律，不另成命题） | 已证 |
| 2.3（L289–299） | `sec23_each_amount` | Steps222.lean | 运行里从任一步到终点的那一段步数 c 在，c ≤ U | 已证 |
| 2.3.1（L301–311） | `sec231_k_not_locked` | Steps222.lean | 不锁 k：k ≤ k' ⇒ Delivered M k' | 已证 |
| 2.3.2 第一到第四步（L321–327） | `sec232_steps1to4` | Steps222.lean | t_M ≤ U；一步一格；运行里任一段 [a,b] 的步数 ≤ U | 已证 |
| 2.3.2 第五步（L329） | `sec232_step5` | Steps222.lean | 对每一个已经写下的 i（L603），运行里的第 i 段≥ 1 格且 ≤ U；“没有最后一次”属命题 F | 已证（只到已写下的 i） |
| 2.3.3（L333–335） | `sec233_same_tail` | Steps222.lean | 2.3 的段 ≤ U；每个 N 上 U 有限；长度无最大 | 已证（复述） |
| 2.4（L339–367） | `sec24_order` | Steps24R.lean | 先有 n（run 0 = init，状态 q0），之后每步一个 step，读取 R、C₁、C₂ 各为运行里的一段 ≤ U；计算环节停在命题 F 停点 | 已证（复述） |
| 推理 1（L375–377） | `reasoning1_in_E` | Steps24R.lean | 交出它的是同一个 𝗭𝗙𝗖 里的证明，它满足同一套数学里的 Clay 陈述 | 已证（复述） |
| 推理 2（L379–405） | `reasoning2_n_appears` | Steps24R.lean | n 在 n^k+k 里对一切 n；没有最大自然数；每个 n 上 U 有限；任给 N 有更长实例仍 ≤ U 停机 | 已证（复述） |
| 推理 3（L407–427） | `reasoning3_no_adapt` | Steps24R.lean | 一步一个 step；没有最大自然数；U 每个 n 上有限；每个输入 ≤ U 停机 | 已证（复述） |
| 推理 4（L429–439） | `reasoning4_le_U` | Steps24R.lean | ≤ U 写成 n^k+k；不锁 k：k ≤ k' ⇒ T_M(n) ≤ n^{k'}+k'（“两个 n 抵消”无单独命题） | 已证（复述） |
| 推理 5（L441–457）、L487–508 | `reasoning5_not_instant` | Steps24R.lean | 不是已经瞬间：交出的 M 开始状态不是停机状态，每个输入 0 < t_M(w) ≤ U；“没有最后一次”停在命题 F 停点 | 已证（忠实） |
| 推理 6（L471–479） | `reasoning6_two_rules` | Steps24R.lean | R₁ = step，ℛ(R₁) = t_M ≤ U 且任一段 ≤ U，在 M 上各自成立；循环本身停在已记录停点 | 已证（复述，不含循环） |
| 命题 A（L536–538；引理 1–5 L516–534） | `propA_on_delivered` | Steps222.lean | 交出的 M：T_M(n) ≤ n^k+k，U 有限，任给 N 有更长实例且 ≤ U 停机（第八步推导取自） | 已证（复述） |
| 命题 A′（L550–552） | — | — | 任何未知捷径也含这一条 | 未单独写：在 Lean 里交出的就是这一台 M，A′ 的“任何”由各条对交出那一步的全称体现 |
| 命题 C、D（L560–580） | `propC_reading` | Steps222.lean | 读是运行里从开始的一段，步数 ≤ U | 已证（复述，较弱：不含 L(n) ≤ an+b） |
| 命题 E（L582–584） | `propE_execute` | Steps222.lean | 执行一格一步（step），运行里任一段 ≤ U | 已证（复述） |
| 命题 F（L590–611） | — | checks/propF_segments.lean.txt、checks/propFG_delivery.lean.txt | 段形式：每段 ≥ 1 格、在这次运行之内、≤ U、没有最后一次 | **Lean 停点**：目标逐字见该文件；该段形式对任何 M 都可被否证（有限 t_M 放不下无穷多段），与 同一处；记录里下一环落在交出那一步（命题 G L617–623、8.2 L823） |
| 命题 G（L617–623）与 F/G 在交出那一步的联结（8.2 L823） | — | checks/propFG_delivery.lean.txt | 两层不合并；不把 t_i 当成最后的 T_M；Delivered 与“没有最后一次”在交出那一步相撞 | **Lean 停点**：写在证明那一侧目标是 `⊢ False`（即 Bounce_8_2 实例，F/G 没有可用对象）；写在 tM/U 上目标是 `⊢ ∀ (w: List Bool), ¬tM M w ≤ U k w.length`，与 h1 相反、被 L623/L829 排除；同；记录里的结论是 选定的 `stuck_at_delivery` |
| 命题 H（L625–637）、命题 I（L639–663）、区域 A–C（L707–739）、命题 K（L741–743） | — | — | 层 (2) 的莫比乌斯环、两种规则的循环 | 停在已记录的命题 F/G 停点，即 `stuck_at_delivery`；命题 I 的两条规则在 M 上见 `reasoning6_two_rules`，区域 A、B 见 `propC_reading`、`propE_execute` |
| 五环（L665–691） | `five_rings_on_delivered` | Steps24R.lean | 第一环（压缩）、第二环（step、步数 = t_M）、第三环的数学一半（≤ U 停机）、第四环的两条规则 | 已证（只到落在 M 上的部分）；第三环“没有最后一次”、第四环循环、第五环停在 F/G 停点 |
| 命题 B（L749） | — | — | 含这一条的捷径导向与本公式一致 | 未写：导向的结果是层 (2) 的循环，停在 F/G 停点 |
| 8.1（L817–819） | `delivery_8_2` | DeliveryProof.lean | ZFC 里任何不含切的 φ_Clay 证明，都含一步 exs，交出 φ_Clay 开头“存在一台机器”的项 t | 已证 |
| 8.1（L817–819） | `delivery_8_3` | DeliveryProof.lean | ZFC 里任何不含切的 ∼φ_Clay 证明，都含一步 all，对任意机器作“没有这样的 k”的判定 | 已证 |
| 8.1 | `exists_cutFree_proof` | BounceAttempt.lean | ZFC ⊢ σ 时有不含切的证明（Foundation hauptsatz） | 已证 |
| 8.2（L821–823） | `delivery_is_shortcut` | Forcing.lean | ZFC ⊢ φ_Clay ⇒ Clay P=NP 陈述成立（交出 = 交出神奇捷径） | 已证 |
| 8.2 | `delivered_of_clay`、`satDeciderOfClay` | ClayBound.lean | Clay P=NP 陈述成立 ⇒ 有 Cook 意义的图灵机 M 与 k，M 判定 SAT（对一切 CNF φ，接受 encCNF φ ⇔ φ 可满足），且 T_M(n) ≤ n^k+k | 已证 |
| 8.2（L823，L623/L829） | `delivery_two_halves` | HybridStop.lean | 只由交出那一步：得到判定 SAT 的 M、k，Delivered M k；数学一半：每个 w 上 ≤ U 步停机；引擎一半落不到 run 上：可满足实例上 run 停机 | 已证；接到 Bounce_8_2 的下一步目标是 `⊢ False`（逐字见文件末注释） |
| 8.2 | `bounce_8_2_iff_bridge` | BounceAttempt.lean | Bounce_8_2（交出那一步不出现）⇔ ¬(ZFC ⊢ φ_Clay) | 已证 |
| 8.2 | `bounce_8_2_of_not_clay` | BounceAttempt.lean | 若 Clay P=NP 陈述不成立，则 Bounce_8_2 | 已证（条件式） |
| 8.3（L825–829） | `delivery_ne_is_judgement` | Forcing.lean | ZFC ⊢ ∼φ_Clay ⇒ Clay P=NP 陈述不成立 | 已证 |
| 8.3 | `bounce_8_3_iff_bridge` | BounceAttempt.lean | Bounce_8_3 ⇔ ¬(ZFC ⊢ ∼φ_Clay) | 已证 |
| 8.3 | `bounce_8_3_of_clay` | BounceAttempt.lean | 若 Clay P=NP 陈述成立，则 Bounce_8_3 | 已证（条件式） |
| 8.1（L817–819）、8.2（L821–823）、8.3（L825–829） | `stuck_at_delivery` | StuckAtDelivery.lean | 每个 ZFC 证明都被逼到交出那一步，并写出那一步交出的是什么（= 端：不含切的 q、exs 交出 t、两半；≠ 端：不含切的 q、all 判定、条件式 ZFC ⊢ ∼φ_Clay → ¬Clay） | 已证；公理 `[propext, Classical.choice, Quot.sound]`；通往 P_C_NP_Core 的已证一步 |
| 总核心 | `bridge_8_2_or_8_3`、`bounce_8_2_or_8_3` | Forcing.lean / BounceAttempt.lean | 两端至少有一端到不了（由 ZFC 的可靠性） | 已证 |
| 总核心 | `core_iff`、`core_iff_bounces` | Forcing.lean / BounceAttempt.lean | P_C_NP_Core ⇔ Bounce_8_2 ∧ Bounce_8_3 ⇔（成立 ⇒ 桥 8.2）∧（不成立 ⇒ 桥 8.3） | 已证 |

## 唯一没有闭合的一句

`Bounce_8_2 ∧ Bounce_8_3`（即 `P_C_NP_Core`：ZFC ⊬ φ_Clay 且 ZFC ⊬ ∼φ_Clay）是 Lean 的目标（最强结论，循环结论的入口），正在形式化：当前 Prop F 的分段写法是形式化写错，不是逻辑缺口。

原因（一行）：Lean 里证明 ¬(ZFC ⊢ X) 的现成路线是给出一个 X 不成立的 ZFC 模型（可靠性），而对“=”那一端，这读出来就是“不存在这样的机器”——正是 L829 排除的写法。

## 两个汇总版本

- 完整版：`pcnp_lean_complete`（Complete.lean）。按原稿顺序列出核对过的各条，每个合取项注明原稿行，同一台交出的 M、同一个 k；后一半是 `stuck_at_delivery`（8.1–8.3，命题 F/G 与各循环项停在这里）。
- 完全精简版：`pcnp_lean_simplified`（Simplified.lean）。只留真正推出东西的几步：八步的核心是第三、第四、第六、第八步（第八步原稿 L216 未展开，推导取自）；另加 2.3.1（不锁 k）、推理 5（不是已经瞬间，0 < t_M ≤ U）和 `stuck_at_delivery`。
- 两条 `#print axioms` 都是 `[propext, Classical.choice, Quot.sound]`。目标是最强结论 P_C_NP_Core，这两条是通往它的已证部分。

## (18:2x Asia/Shanghai): library lemma added (in build, 3 standard axioms, no sorry)
PCNPStep2/CutFreeConsistency.lean: `consistent_of_bounce_8_2`, `consistent_of_bounce_8_3`, `delivery_step_of_inconsistent`.
Bounce_8_2 / Bounce_8_3 / P_C_NP_Core: still not closed. Any closing proof of either Bounce, from the cut-free derivation's structure alone, also proves Entailment.Consistent 𝗭𝗙𝗖 inside Lean.
If 𝗭𝗙𝗖 is inconsistent, there is a cut-free φ_Clay proof that really contains the exs delivery step.

## (18:5x Asia/Shanghai): mutual lock under route A (in build, 3 standard axioms, no sorry)
PCNPStep2/MutualLock.lean: `not_both_ends_Con`, `bounce_8_3_of_eq_end_Con`, `bounce_8_2_of_ne_end_Con`.
Under Consistent 𝗭𝗙𝗖: if the = end is derived then Bounce_8_3 holds, and if the ≠ end is derived then Bounce_8_2 holds.
Bounce_8_2_Con / Bounce_8_3_Con / P_C_NP_Core_Con are still open. The remaining cases are recorded verbatim in checks/route_A_close_v1.out.

## (about 19:15 Asia/Shanghai): route-A hygiene and step-t lemmas (build-level)
- Delivery now takes route A's premise explicitly: `not_drop_conclusion (hCon)`, `delivery_8_2 (hCon)`, `delivery_8_3 (hCon)`, `bounce_8_2_iff_bridge (hCon)`, `bounce_8_3_iff_bridge (hCon)`, `core_iff_bounces (hCon)`, `bounce_8_2_iff_clay_imp (hCon)`, `bounce_8_3_iff_not_clay_imp (hCon)`, `single_fact_iff_core (hCon)`, `forced_8_2/8_3 (hCon)`, `stuck_at_delivery (hCon)`, `pcnp_lean_complete (hCon)`, `pcnp_lean_simplified (hCon)`.
  New: `bounce_8_2_of_bridge`, `bounce_8_3_of_bridge` (no premise). The delivery chain no longer uses Foundation's `zfc_consistent` / `consistent_of_model`.
- Retracted from the build: CutFreeConsistency.lean, moved to attic/CutFreeConsistency_retracted.lean. Its three lemmas went through delivery_8_2, which used the model instance `zfc_consistent`. The inconsistent-ZFC branch was therefore closed only through that instance, so the lemmas did not show what they claimed.
- New in the build: PCNPStep2/StepT.lean, holding `formula_step_t_is_target`, `step_t_work_same_requirement`, `step_t_half_loaded`, `step_t_k_fixed_residual`, `step_t_not_written_out`, `endpoint_8_2_is_step_t`, `endpoint_8_3_is_step_t` and `written_out_t_internal` (from the checks).
- Bounce_8_2_Con / Bounce_8_3_Con / P_C_NP_Core_Con are still open (checks/ne_end_v1.out).
- Universe is still used elsewhere in PCNPStep2: PhiClay/ClaySentence/UniverseIso faithfulness, Forcing's delivery_is_shortcut (soundness), and through it Steps221/222/24R/five_rings and formula_step_t_is_goal. Not changed here.

## (about 19:20 Asia/Shanghai): model audit; the lemmas are back, model-free
- CutFreeConsistency.lean is back in the build with the same statements, re-proved without zfc_consistent/Universe (direct cut-free construction): `delivery_step_of_inconsistent`, `judgement_step_of_inconsistent`, `consistent_of_bounce_8_2`, `consistent_of_bounce_8_3`.
- StuckSyntactic.lean (new, clean): `forced_8_2_syn`, `forced_8_3_syn`, `formula_step_t_is_goal_syn`.
- Audit: checks/model_audit.md, taint checks/taint_v1.out. All soundness use goes through Forcing.delivery_is_shortcut / delivery_ne_is_judgement. Bounce_8_2_Con / 8_3_Con / Core_Con are still open.

## (about 19:35 Asia/Shanghai): ≠ end, assembled from the model-free lemmas only; still open
checks/ne_end_v2.lean / .out (not in build). With the cut-free ∼φ_Clay proof p and its all-step s in context, I put every model-free lemma into the goal:
forced_8_3_syn, endpoint_8_3_is_step_t, propA_compression (= formula_step_t_is_goal_syn part 2), step_t_not_written_out, written_out_t_internal,
bounce_8_2_of_ne_end_Con, not_both_ends_Con, and consistent_of_bounce_8_2. The goal is still `⊢ False` (verbatim in the .out).
What the stop needs: a lemma whose conclusion is about the all-step s (an occurrence in p.derivation) and whose only premise about 𝗭𝗙𝗖 is hCon.
judgement_step_of_inconsistent shows that, without hCon, such an s does occur. So hCon has to be the premise that excludes it.
The existing lemmas are syntactic shape identities (the judged premise is ∼(our target)), ℕ-value facts about step t, or conditionals that take one end as derived.
None of them has a conclusion about which steps can occur in a derivation.
Clause map: 没有违反，只是循环; 超出 U 写成已经走出来的一步.
In Lean, their content is the value-level step-t lemmas (StepT.lean, TaskFact.lean). The occurrence-level form of “超出 U 从来不是已完成的一步” is the open link. Bounce_8_2_Con and P_C_NP_Core_Con wait on it.

## (about 19:50 Asia/Shanghai): occurrence-level form of never a completed step; still open
Sources: paper Prop G/H (L617–637) and 8.3 (L825–829).
New in the build (CutFreeConsistency.lean, 3 axioms, model-free): `isCutFree_of_stepOf`: a completed step of a cut-free derivation is itself cut-free (induction on StepOf).
Draft (checks/exceed_U.lean / .out, not in build): `exceed_U_not_completed (hCon) : ∀ p hp Γ s, ¬ StepOf (all s) p.derivation`.
Premises put in: endpoint_8_3_is_step_t (the judged premise is ∼(our formula), and its matrix is step t = U with 3-SAT in the same t),
step_t_not_written_out (Prop H: 把“一旦超出”写死为仍要求不超过 U, t = U with positive residual under a fixed k),
and isCutFree_of_stepOf (the occurrence s.all is a cut-free step of p). Verbatim stop: `hCon, p, hp, Γ, s, hs, hJ, hMat, hTgt, hH, hsub : s.all.IsCutFree ⊢ False`.
Where our formalization has not connected yet: separate “仍要做成” (a requirement) from an already-given completed T_M.
In LK, every premise that occurs above s in p.derivation is already derived. No library object marks the sub-derivation of ∼∃k∀x∃t σ (the “超出 U” part) as “仍要做成”.
So the step from "its content is the requirement t ≤ U" (values) to "it cannot occur as a completed step" (occurrence) has no Lean object yet.
Bounce_8_2_Con and P_C_NP_Core_Con still wait on this link.

## (about 20:00 Asia/Shanghai): occurrence lemma with the Clay rules themselves as premise; still open
Draft checks/exceed_U_clay.lean / .out (not in build): `exceed_U_not_completed_clay`.
Its premises are the Clay clauses already inside φ_Clay / acceptsWithin (clause map). No new definitions; φ_Clay and acceptsWithin unchanged.
  h13 (1.3, U fixed): polyBoundGraph_spec; h12 (1.2, process not skipped): acceptsWithin_encode (accepting within t = the universal run for exactly t steps); h11 (1.1, one step per configuration): stmtF_task_holds (iii); plus hCon.
An `example` in the same file discharges h13/h12/h11 from the existing proved lemmas, so the only assumption is hCon.
Conclusion: ¬ StepOf (all s) p.derivation for every cut-free ∼φ_Clay proof p. Verbatim stop: `h13, h12, h11, hCon, p, hp, Γ, s, hs, hJ, hMat, hTgt, hH, hsub ⊢ False`.
Where our formalization has not connected yet: h13/h12/h11 and hH speak about ℕ values (Evalb, universal, run).
The conclusion speaks about which LK steps occur in a 𝗭𝗙𝗖 derivation. The library has no model-free lemma that turns a clause fact on values into a restriction on which steps occur.
The only existing derivation→value bridge is soundness, which the constraints exclude. That object, “仍要做成” at derivation level, is the link still to be written.

## (about 20:10 Asia/Shanghai): “仍要做成” read off existing syntax; Bounce_8_3_Con still open
New in the build (StepT.lean): `setTerm_is_fvar` (every term of ℒₛₑₜ is a free variable &n, because ℒₛₑₜ has no function symbols,; no axioms)
and `exs_witness_is_variable` (any exs step's delivered term is a variable &n; 3 axioms). Both model-free.
Derivation-level reading: no step above s ever carries a written-out number for k, x or t. The inner ∃t witness is always a variable, and its clause content is fixed only by σ_SAT_matrix (h13/h12/h11 via formula_step_t_is_target).
Draft checks/requirement.lean / .out (not in build): `requirement_not_completed`. Verbatim stop: `h13, h12, h11, hCon, p, hp, Γ, s, hs, hJ, hMat, hTgt, hH, hsub, hVar ⊢ False`.
Routes tried:
(1) Subformula property. The vendored Foundation has no subformula-property lemma for LK.
The end sequent of p also contains ∼A (the ZFC axioms used). So formulas above s range over instances of subformulas of ZFC axioms, not only those of ∼φ_Clay, and the shape of ∼φ_Clay alone does not limit them.
(2) Witness terms. They are read off as variables &n (proved). Their clause content is then the formula σ_SAT_matrix at a variable. Linking that formula to the values in h13/h12/h11 goes through Evalb, i.e. an evaluation, and the only derivation→value bridge in the library is soundness (excluded).
Still to formalize: a model-free lemma that turns the clause content at the variable witness into a restriction on which LK steps occur.

## (about 20:20 Asia/Shanghai): reductio on the ≠ judgement step; still open
Reading: 类似于反推.
New in the build (StepT.lean, 3 axioms, model-free): `target_reads (e)`. Under the Clay clauses (σ_SAT_matrix_spec), the inner part ∃k∀x∃t σ_SAT_matrix at machine code e is exactly ∃k ∀x (acceptsWithin e x (polyBound x k) ↔ SatNat x).
Draft checks/reductio_ne.lean / .out (not in build): `Bounce_8_3_Con_reductio`. The reductio hypothesis is hs : StepOf s.all p.derivation.
The proved target theorems are instantiated directly, not as hypotheses: formula_step_t_is_target (hTarget), delivered_content and propA_compression (formula_step_t_is_goal_syn parts 1–2), step_t_not_written_out, together with endpoint_8_3_is_step_t (hJ, hMat), target_reads (hRead) and isCutFree_of_stepOf.
Verbatim stop: `hCon, p, hp, Γ, s, hψ, hs, hJ, hMat, hTgt, hRead, hsub, hTarget, hGoal2, hGoal1, hNW ⊢ False`.
Where our formalization has not connected yet:
(1) In Lean, the proved target theorems are characterizations. formula_step_t_is_target is an iff for every (t,x,k,e); propA_compression is about compressing amounts into U.
What s judges, read through hRead, is ¬∃k∀x (acceptsWithin e x (polyBound x k) ↔ SatNat x) at its machine. None of the proved target theorems has the form ∃k∀x (acceptsWithin e x (polyBound x k) ↔ SatNat x), so nothing in the context is the direct negation partner.
(2) Reading "s is a completed step of p" as "its premise holds under the clauses" is a step from derivation to values, which the library has only through soundness (excluded).

## (about 20:30 Asia/Shanghai): nested reductio; still open
Draft checks/reductio_nested.lean / .out (not in build): `Bounce_8_3_Con_nested`.
(1) Outer frame: h13/h12/h11 + hCon. (2) Nested sub-assumption hSub : StepOf s.all p.derivation, inside the frame. (3) Proved target instantiated directly: formula_step_t_is_target, delivered_content, propA_compression, plus endpoint_8_3_is_step_t (hJ, hMat) and target_reads.
Verbatim stop: `h13, h12, h11, hCon, p, hp, Γ, s, hψ, hSub, hJ, hMat, hTarget, hGoal1, hGoal2, hRead ⊢ False`.
Exact mismatch between the proved target and what s judges:
- hTarget : ∀ t x k e : ℕ, Evalb σ_SAT_matrix (t,x,k,e) ↔ (t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)). It is a Prop about ℕ, an iff, and it holds for every e. Its negation partner would be a term of type ¬(Evalb σ_SAT_matrix (t,x,k,e) ↔ …) for some t, x, k, e.
- What s judges is the formula Rewriting.free (emb ∼(isNat(#0) ⋏ toSet (∃¹∀¹∃¹ σ_SAT_matrix))) : Proposition ℒₛₑₜ. It is syntax inside the type of s, with the set-theory variable &0 in the machine position. hSub provides no ℕ value e and no Prop.
- Even after reading it under the clauses (target_reads), what s judges at e is ¬∃k∀x (acceptsWithin e x (polyBound x k) ↔ SatNat x). That is not ¬(hTarget instance): hTarget's instances say nothing about whether ∃k∀x(…) holds at e, so the two propositions are not each other's negation.
So the term that would close it is a proved Prop of the form ∃k∀x (acceptsWithin e x (polyBound x k) ↔ SatNat x) for the judged machine, together with a model-free way to turn hSub into a Prop about that e. Neither exists in the build.

## (about 20:40 Asia/Shanghai): “目标成立” stated at the level of the judged formula; nested reductio still open
How the records define “目标成立” (read in full):
-; .
- paper Prop H (L629–637): the formula writes the requirement "≤ U" in once exceeded; what is written in is the requirement, not an already-delivered final T_M.
So “目标成立” = the requirement "≤ U", written into the formula by the rules, always stands. It is a requirement, not ∃k for a given machine.
New in the build (StepT.lean, 3 axioms, model-free): `target_requirement_holds (k x)`: the clock clause PolyBound(t,x,k) of the judged formula holds at t = U for every k, x (the requirement stands).
Also new: `judged_negation_lands (e)`: under the Clay clauses, the negation that s judges is equivalent to ∀k ∃x ¬(acceptsWithin e x (polyBound x k) ↔ SatNat x).
Nested draft checks/reductio_nested.lean (hReq, hLand added). Verbatim stop: `h13, h12, h11, hCon, p, hp, Γ, s, hψ, hSub, hJ, hMat, hTarget, hGoal1, hGoal2, hRead, hReq, hLand ⊢ False`.
Exact mismatch: the requirement object (hReq) concerns the clock clause of σ_SAT_matrix. What s judges, read under the clauses (hLand), concerns the acceptance clause acceptsWithin ↔ SatNat, at some x for every k.
The requirement holding (∃t, t = U ∧ PolyBound) is compatible with that, so hReq is not the negation partner of what s judges.
The negation partner of hLand at e would be ∃k ∀x (acceptsWithin e x (polyBound x k) ↔ SatNat x), the "∃k for this e" form that is excluded here as a P=NP endpoint claim. Separately, hSub still yields no ℕ e.

## (about 20:50 Asia/Shanghai): joining the clock clause and the acceptance clause through 1.2; still open
New in the build (StepT.lean, 3 axioms, model-free): `judged_negation_unfolded (d w k)`. Through h12 = acceptsWithin_encode, ¬(acceptsWithin e x U ↔ SatNat x) at e = encode d, x = encode w is
¬(universal (d, w.map eBit, U) = accept ↔ SatNat x), where U = polyBound (encode w) k.
Nested draft (checks/reductio_nested.lean, hUnf added). Verbatim stop: `h13, h12, h11, hCon, p, hp, Γ, s, hψ, hSub, hJ, hMat, hTarget, hGoal1, hGoal2, hRead, hReq, hLand, hUnf ⊢ False`.
Exactly where it fails to meet the requirement: after unfolding, the judged negation is still about the run of exactly U steps. The step-count argument of `universal` is polyBound x k, the same U that hReq says the clock clause takes. So the clock/requirement conjunct is intact on both sides and is not negated.
The negation sits only in the iff between that U-step run's output and SatNat x, in one of two directions: the run outputs accept while ¬SatNat x, or the run does not output accept while SatNat x.
hReq (and propA_compression = Prop A′/B part, about compressing amounts into U) says nothing about that output, so no term in the context is the negation partner.

## (about 21:00 Asia/Shanghai): nested reductio split into steps 1–4; step 2 open
Draft checks/step2_violation.lean / .out (not in build).
- `Bounce_8_3_Con_of_step2 (hCon)`: steps 1, 3 and 4 assembled. Sub-assumption hSub; step 2 gives ∃ k x, ¬∃t (t = U ∧ PolyBound); `target_requirement_holds` contradicts it; discharge. It compiles with no sorry of its own and depends only on step 2.
- `completed_ne_requires_violation` (step 2).
  Verbatim stop: `hCon, p, hp, Γ, s, hSub, hJ, hMat, hTgt, hUnf, hLand ⊢ ∃ k x, ¬∃ t, t = polyBound x k ∧ (Evalb ![t, x, k]) polyBoundGraph`.
Where step 2 has not connected yet:
(a) Syntactically, the judged formula of s is ∼(isNat(&0) ⋏ ∃k∀x∃t (PolyBound(t,x,k) ⋏ (AcceptsWithin(&0,x,t) 🡘 Sat(x)))) (judged_content, hMat), i.e. ∼(the rules' target formula). Proved.
(b) Of that target formula's clauses, the build shows the clock clause holds (target_requirement_holds). After unfolding through 1.2, judged_negation_unfolded shows the run inside the acceptance clause is exactly U steps.
The acceptance conjunct (U-step run output ↔ Sat) under ∃k∀x is not among the clauses shown to hold. A negation of the whole conjunction can therefore be completed while the clock conjunct stays intact, so ∼(target) does not by itself force a clock violation.
(c) The step 2 goal is a statement about values and hSub is an occurrence in a derivation. Linking them is still the derivation→value step that has no model-free object.

## -steer (about 21:10 Asia/Shanghai): step 2 as "the ≠ judgement negates its own precondition"; still open

Draft `completed_ne_negates_own_precondition` (checks/step2_violation.lean, checks only). It is proved inside that the judged formula is literally ∼T, where T is the rules' target formula (hContain, by simp).
T's content is in the context via formula_step_t_is_target, target_requirement_holds and judged_negation_unfolded. Verbatim stop: `hCon, p, hp, Γ, s, hSub, hContain, hTarget, hReq, hUnf ⊢ False`.
Where our formalization has not connected yet: in LK, the precondition that ∼T carries is T as a posed formula (T occurs inside ∼T, which hContain shows). Completing s leaves T posed: T is still a subformula of the judged formula.
The proved target content (hTarget an iff for every value, hReq the clock clause) does not include the acceptance conjunct of T under ∃k∀x, which is the part ∼T negates (hUnf).
So "negating its own precondition" has no Lean term yet: the posed T is not removed by ∼T, and the proved content of T is not what ∼T negates.

## (about 21:20 Asia/Shanghai): search for a proved statement of T's acceptance conjunct; none at the level ∼T negates
Statements side by side: checks/acceptance_side.lean / .out.
Sources: stmtF_task (commit 280c985); Prop A L536–538, A′ L550–552, B L749–751.
Closest proved statement: `stmtF_task_holds (k)` part (i), the same as `propA_compression (k)` part (ii): ∀ k, ∀ x W, ∃ r > 0, r·W ≤ polyBound x k ("every n fits under U").
How it differs from T's acceptance conjunct ∃k ∀x (acceptsWithin e x (polyBound x k) ↔ SatNat x), with e the free machine:
- Object: it is about an arbitrary amount W ∈ ℕ and a ratio r ∈ ℚ. It does not mention acceptsWithin, the universal run, or SatNat/SAT.
- Quantifiers: ∀k ∀x ∀W ∃r, with nothing depending on a machine, against ∃k ∀x with the machine e fixed outside.
- Truth: it holds for every k and has no SAT content, so it is not the negation partner of judged_negation_lands (∀k ∃x ¬(acceptsWithin e x U ↔ SatNat x)).
Other candidates: `target_requirement_holds` (clock clause only); `delivered_content` (syntax of the formula, no value content); `propA_compression` (iii) (amounts exceeding U/r); `stmtF_task_holds` (iii) (one step per configuration, any M).
The only build lemmas that relate acceptsWithin to SatNat are SATMemPIff's `exists_acceptsWithin_polyBound_of_mem_P` / `SAT_mem_P_iff_exists_acceptsWithin_polyBound`. They have the form ∃e ∃k (layer 1, a witness machine), which is excluded.
So step 2 (`completed_ne_negates_own_precondition`) stays open with the same verbatim stop: `hCon, p, hp, Γ, s, hSub, hContain, hTarget, hReq, hUnf ⊢ False`.

## (about 21:30 Asia/Shanghai): step 2, requirement reading only; still open
Draft `completed_ne_negates_own_precondition_req` (checks/step2_requirement.lean / .out, checks only). The context contains:
- hContain: the judged formula is literally ∼T.
- hPosed: T as posed, from delivered_content.
- “目标成立” as the requirement: hFits = stmtF_task_holds (i), hPropA = propA_compression, hReq = target_requirement_holds (the clock).
Verbatim stop: `hCon, p, hp, Γ, s, hSub, hContain, hPosed, hFits, hPropA, hReq ⊢ False`.
Where the posed-requirement reading still does not meet ∼T in Lean:
(1) Different kinds of object. hFits/hPropA/hReq are Props about ℕ and ℚ (amounts W, ratios r, the clock value U). ∼T is a formula (Semiproposition ℒₛₑₜ) sitting in the type of s.
No Lean term relates "s judges ∼T" to the falsity of a Prop about values; that relation is the derivation→value step, which only soundness provides.
(2) Even at the level of the posed formula, the requirement is not a part that ∼T negates. T = isNat(e) ⋏ ∃k∀x∃t (PolyBound(t,x,k) ⋏ (AcceptsWithin(e,x,t) 🡘 Sat(x))).
"Every n fits under U" (∀k∀x∀W∃r, r·W ≤ U) is not a subformula of T: T contains no amount W and no ratio r.
The clock part sits inside the conjunction, and ∼T ≡ ∼isNat(e) ⋎ ∀k∃x∀t (∼PolyBound ⋎ ∼(AcceptsWithin 🡘 Sat)). The second disjunct can hold through ∼(AcceptsWithin 🡘 Sat) while PolyBound holds at t = U, so completing ∼T is not completing ∼(requirement).

## (about 21:45 Asia/Shanghai): ≠-end chain built link by link 
New in the build: PCNPStep2/NeEndChain.lean. Each theorem has 3 axioms, no model, no new definitions.
- Link 1, `link1_frame`: under hCon, the two ends are not both derived.
- Link 2, `link2_target_from_rules`: T's literal content is only the rule clauses, and its matrix is step t = U.
- Link 3, `link3_target_is_rules_target`: φ_Clay is literally ∃e T(e), the formula the P=NP-side delivery introduces.
- Link 4, `link4_judged_is_negT`: any all-step introducing ∼φ_Clay judges literally ∼T, with T inside.
- Link 6, `link6_target_holds`: every n fits under U, the clock holds at t = U, and the matrix is the step-t target.
Draft checks/ne_chain.lean / .out (checks only):
- Link 5, `link5_nested`. Verbatim stop: `h13, h12, h11, hCon, p, hp, Γ, ψ, s, hψ, hSub, l1, l2, l3, l4, l6 ⊢ False`.
- Link 7, `link7_Bounce_8_3_Con`: closes given link 5, with no sorry of its own.
- = end, `eq_end_from_ne (hCon) (h83)`. Verbatim stop: `hCon, h83, hNoRef : ¬𝗭𝗙𝗖 ⊢ ∼φ_Clay, hHere : 𝗭𝗙𝗖 ⊢ φ_Clay ⊢ False`.
- Core, `P_C_NP_Core_Con_assembled`: closes given link 5 and the = end, with no sorry of its own.
What link 5 does not yet carry in Lean: links 1–4 and 6 are in the context. The step "s completed (hSub) ⇒ T negated ⇒ 'T cannot be met' is not reached ⇒ contradiction with the proved target (l6)" needs a Lean relation between an occurrence of ∼T in p.derivation (hSub, l4) and the proved statements in l6, which are about values.
No such relation exists without soundness. Inside the derivation, completing ∼T does not remove T as posed (T stays inside ∼T, l4).
The = end: with the ≠ end, Bounce_8_3 gives ¬𝗭𝗙𝗖 ⊢ ∼φ_Clay (hNoRef). Under hCon that is compatible with hHere : 𝗭𝗙𝗖 ⊢ φ_Clay, so the = end needs its own link (the derivation form of "t 写不完").

## (about 21:55 Asia/Shanghai): link 5 split along sentence; still open
Draft checks/link5.lean / .out (checks only).
- `link5_from_b`: link 5 follows at once from piece (b), since p is itself a proof of ∼φ_Clay. No sorry of its own.
- Piece (b), `ne_conclusion_not_obtained`: completing s ⇒ the ≠ conclusion (𝗭𝗙𝗖 ⊢ ∼φ_Clay) is not obtained.
  In context: hNegT (link 4, "T is negated"), hPosed (link 3), hRules (link 2), hHolds (link 6, "target holds"). Verbatim stop: `hCon, p, hp, Γ, ψ, s, hψ, hSub, hNegT, hPosed, hRules, hHolds, hNe : 𝗭𝗙𝗖 ⊢ ∼φ_Clay ⊢ False`.
The sub-phrase the encoding still does not carry is "if the completed judgement is ∼T, that precondition is denied, so the ≠ conclusion is not obtained".
- In the library, the precondition of the ≠ conclusion is T as posed: T is a subformula of ∼T (hNegT), and ∼φ_Clay = ∀e ∼T(e) (hPosed). Completing s keeps T posed inside ∼T, and the LK all-rule concludes ∀¹ψ = ∼φ_Clay from it. No library object expresses "∼T denies its own precondition".
- So "T negated" (hNegT, about a formula) and "target holds" (hHolds, Props about numbers) both sit in the context with no Lean relation between them. That relation is the missing piece, and the only existing one is soundness.

## (about 22:05 Asia/Shanghai): link 5 as the direct composition of links 4, 3, 2, 6; still open
The 5b split and the "T still posed inside ∼T" reading are dropped.
Draft checks/link5_direct.lean / .out (checks only): `link5_direct`. Verbatim stop: `hCon, p, hp, Γ, ψ, s, hψ, hSub, l4, l3, l2, l6, l1 ⊢ False`.
Which link fails to compose, and why: link 6 against links 3/4.
- Links 3 and 4 are equalities of formulas: φ_Clay ≡ ∃e T(e), and the judged formula is ∼T. "The target itself" in link 3 is the formula T, whose holding is ∃e T(e).
- Link 6 proves the requirement statements about numbers: every n fits under U (∀k∀x∀W∃r), the clock holds at t = U, and the matrix iff for every (t,x,k,e). None of them is "T(e) holds" or "∃e T(e) holds". That statement is the ∃e∃k form (a P=NP endpoint), which is excluded.
- So "the completed step negates exactly the proved target" needs one of two things: link 6 to state T itself, which is excluded; or a Lean relation from "∼T is a completed step" (hSub with l4) to the Props of link 6, which is the derivation-to-value step and exists only through soundness.
- Links 2 and 3 compose with link 4 (all three are formula identities). Link 1 (hCon) adds nothing about T.

## (about 22:15 Asia/Shanghai): link 6 at formula level; link 5 from; still open
New in the build (NeEndChain.lean, 3 axioms, model-free): `link6_target_stands`. “目标成立” = T stands as the frame's own target formula: T's literal content is only the Clay clauses, σ_SAT_matrix = PolyBound ⋏ (AcceptsWithin 🡘 Sat), and φ_Clay = ∃¹ T.
This is not an evaluation and not ∃e T(e). The number-level `link6_target_holds` stays as it was.
Draft checks/link5_frame.lean / .out (checks only): `link5_frame`. Verbatim stop: `hCon, p, hp, Γ, ψ, s, hψ, hSub, l4, l6, l1, hEnv ⊢ False`.
The piece of "the all step needs the frame whose target is T" the encoding does not yet carry: in Lean, the all step's environment is only what p.derivation depends on. That is the sequent (⦃∼φ_Clay⦄ + ∼p.axioms) with p.axioms ⊆ 𝗭𝗙𝗖 (hEnv), plus the LK rules.
The frame's target T is neither one of those axioms nor a premise of the derivation. So in Lean the all step does not depend on "T standing as target" (l6), and negating T (l4) removes nothing the step depends on.
To carry it, the dependence of every 𝗭𝗙𝗖 derivation on "the frame whose target is T" would need a Lean form. The candidates are adding T or its standing to the axioms (which changes the frame) or a rule-preserved property of derivations (excluded).

## (about 22:25 Asia/Shanghai): link 5 with the Clay environment as the rule-frame whose target is T; still open
Draft checks/link5_routeA.lean / .out (checks only): `link5_routeA`.
- hFrame = link1_frame hCon ∧ link6_target_stands: the frame, rules legal plus T standing as the frame's own target.
- hClaim : 𝗭𝗙𝗖 ⊢ ∼φ_Clay: s is claimed as a completed step of a proof under that frame (Route A).
- hNeg = link4_judged_is_negT: this same T is negated.
Verbatim stop: `hCon, p, hp, Γ, ψ, s, hψ, hSub, hFrame, hClaim, hNeg ⊢ False`.
The piece of "the step is claimed under the frame whose target is T" not yet carried is "the frame whose target is T is not an environment the step can stand in once T is negated".
In Lean the frame consists of hCon, a statement about 𝗭𝗙𝗖 not deriving a contradiction, and link6_target_stands, a set of formula identities that hold by computation.
The judged formula being ∼T (hNeg) falsifies neither. hCon is untouched by one occurrence of ∼φ_Clay (with hCon, l1 only excludes 𝗭𝗙𝗖 ⊢ φ_Clay alongside it). An identity about the formula T cannot be negated by another formula appearing.
So no term links "T negated" to "frame absent" without either a new predicate "step s stands in frame F" (a new definition, excluded), or reading the frame's target T as holding (∃e T(e), excluded; or via evaluation, soundness).

## Update (20:07 Asia/Shanghai): three layers separated 
Files: `PCNPStep2/RuleTheorems.lean` (layer 1), `PCNPStep2/CompleteLayered.lean` (`layer1_rules`, `layer2_eq_assumption`, `layer3_ne_assumption`, `pcnp_lean_layered`). `pcnp_lean_complete` kept unchanged; no conjunct dropped. Build green. All axioms [propext, Classical.choice, Quot.sound]. Taint (`checks/taint_v2.out`): every layer-1 theorem and `layer1_rules` are model-free (soundness/Universe = false). `layer2_eq_assumption` / `layer3_ne_assumption` inherit soundness taint from `pcnp_lean_complete` (the `(𝗭𝗙𝗖 ⊢ φ_Clay) ∧ ClayPVersusNP` conjunct) and from `stuck_at_delivery` (the `𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ClayPVersusNP` conjunct), same as before.

| Layer | Hypothesis | Lean name | Claim (Chinese gloss) | Source |
|---|---|---|---|---|
| 1 | none | `rule_no_largest_n` | 没有最大的自然数 | L202, L272, L415–419 |
| 1 | none | `rule_instances_unbounded` | 任给 N，有更长的 SAT 实例 | L220–234, L520–526 |
| 1 | none | `rule_U_finite` | 每个 k、每个 n 上 U 有限 | L204–214, L407 |
| 1 | none | `rule_one_step_per_cell` | 任何机器：没停机时下一格局就是一步 step | 1.1/1.2, L196, L673 |
| 1 | none | `rule_halting_persists` | 任何机器：停机后格局不再动 | L196 |
| 1 | none | `rule_run_start` | 任何机器：先有 n，开始格局，状态 q0 | L236–250, L339 |
| 1 | none | `rule_delivered_mono` | 不锁 k：k ≤ k′ 时 Delivered M k ⇒ Delivered M k′（任何机器） | L301–311, L437 |
| 1 | none | `rule_every_n_fits` (= `stmtF_task_holds`) | 对每个 k，每个 n 压得进 U；一步一格 | |
| 1 | none | `rule_propA` (= `propA_compression`) | 命题 A/A′/B 数值形式，对一切 k | L536, L550, L749 |
| 1 | hCon (frame) | `rule_frame` (= `link1_frame`) | 规则合法时两端不能同时被推出 | |
| 1 | none | `rule_target_from_rules` (= `link2_target_from_rules`) | 目标 T 只由规则子句组成，矩阵就是这一步 t = U | — |
| 1 | none | `rule_target_is_rules_target` (= `link3_target_is_rules_target`) | φ_Clay 逐字是 ∃e T(e) | |
| 1 | none | `rule_target_holds` (= `link6_target_holds`) | 每个 n 压得进 U、时钟在 t = U、矩阵就是这一步 t | |
| 1 | none | `rule_target_stands` (= `link6_target_stands`) | T 作为框架自己的目标公式立着 | |
| 1 | none | `rule_step_t_not_written_out` (= `step_t_not_written_out`) | 这一步 t = U；剩下的 1 bit 工作不为 0；k 定死时没有写完的数装下所有 n | |
| 1 | hCon | `layer1_rules` | 以上合在一起（也含 `formula_step_t_is_target`、`target_requirement_holds`） | — |
| 2 | p : 𝗭𝗙𝗖.Proof φ_Clay, cut-free, exs step | `layer2_eq_assumption` | 交出的同一台 M、同一个 k 上的 19 项（判定 SAT、Delivered、t_M ≤ U、run 停机、2.3、2.3.1、2.3.2、推理 1、推理 5、命题 C/D） | Complete.lean lines |
| 2 | p | `(stuck_at_delivery hCon).1` | = 端：8.1–8.2 交出步与它的两半 | L817–823 |
| 3 | ≠ sub-assumption (ψ, hψ) | `layer3_ne_assumption`.1 (= `link4_judged_is_negT`) | 判定步 s 判定的就是 ∼T | |
| 3 | p : 𝗭𝗙𝗖.Proof ∼φ_Clay | `layer3_ne_assumption`.2 | ≠ 端：8.3 判定步 | L825–829 |

Moved out of the `∀ p` block into layer 1 (stated for every machine / every k): no largest n; ∀N ∃φ longer encCNF; U k n < ⊤; one step per cell; halting persists; start configuration. Also stated in layer 1: k-monotonicity of Delivered (for any M), stmtF_task_holds, propA_compression, links 1/2/3/6, step_t_not_written_out.

| 5 (layered) | | `link5_layered` | checks/link5_layered.lean | **OPEN**. Hypotheses only `hCon, p, hp, Γ, ψ, s, hψ, hSub`; layer-1 theorems invoked inside (`L1, hT2, hT3, hT6, hNW, hNoEq`, plus `h4`, `hsCF: s.all.IsCutFree`). Stop: `⊢ False`. Every layer-1 fact is a formula identity or an ℕ fact. The one derivability fact is `hNoEq: ¬𝗭𝗙𝗖 ⊢ φ_Clay`. None of them is a statement about derivations of `∼T` or `T(u)` that `h4` / `hSub` could contradict. |

## Update (20:34 Asia/Shanghai): environment = Clay environment 
Encoding: math base rules on ℕ = Foundation `𝗣𝗔` (= `𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ (fun _ ↦ True)`, no new def). Clay 1.1–1.3 are not added as axioms. They sit inside the problem's own formula: `σ_SAT_matrix = polyBoundGraph /[#0,#1,#2] ⋏ ((acceptsWithinFormula /[#3,#1,#0]) 🡘 (satFormula /[#1]))` (1.1/1.2 = acceptsWithin, i.e. the fixed machine's step-by-step run; 1.3 = polyBoundGraph, U = n^k+k). T(e) = `∃¹ ∀¹ ∃¹ σ_SAT_matrix` is the posed target. The problem's sentence is `σ_SAT = ∃¹ T` (rfl). Frame: `hCon : Entailment.Consistent 𝗣𝗔` (hypothesis). Neither T, σ_SAT nor any derived result is an axiom or hypothesis.
| item | Lean name | file | status |
|---|---|---|---|
| link3 in Clay env | `clay_target_is_sigma` | ClayEnv.lean | build, proved (rfl) |
| link2/6 matrix = step t | `clay_target_matrix` (= formula_step_t_is_target) | ClayEnv.lean | build |
| link4 in Clay env | `clay_link4` | ClayEnv.lean | build |
| link1 frame | `clay_frame`, `clay_ne_blocked_of_eq_end`, `clay_eq_blocked_of_ne_end` | ClayEnv.lean | build |
| 8.2/8.3 delivery and judgement steps | `clay_delivery_8_2`, `clay_delivery_8_3`, `clay_not_drop_conclusion`, `clay_exists_cutFree_proof`, `clay_step_cutFree` | ClayEnv.lean | build |
| Core in Clay env | `clay_core` | checks/clay_env.lean | assembles from the two links below |
| link5 ≠ | `link5_clay` | checks/clay_env.lean | **OPEN** `hCon, p, hp, Γ, ψ, s, hψ, hSub, hT, hM, h4, hsCF, hNoEq : ¬𝗣𝗔 ⊢ σ_SAT ⊢ False` |
| link5 = | `link5_clay_eq` | checks/clay_env.lean | **OPEN** `hCon, p, hp, Γ, ψ, t, d, hψ, hSub, hM, hNoNe : ¬𝗣𝗔 ⊢ ∼σ_SAT ⊢ False` |
ZFC occurrence checklist: checks/zfc_env_audit.md (194 lines, file:line).


## 官方对应定理补齐与组装定理（官方对应定理补齐分支，提交 77a06ea，2026-12-15 Asia/Shanghai）

新文件 `Audit/OfficialMatch.lean`，只加定理，没有改动任何已有定义（SettlesAt、taskCells、firstSteps、ClayDerivesRuleM 及 chainO 依赖的一切都未动）。

| Lean 名 | 位置 | 内容 |
|---|---|---|
| `settlesAt_official` | Audit/OfficialMatch.lean:60 | SettlesAt envOfSat B ⇔ 对每个有 m 个不同变量的 cslib CNF φ：SatNat (encode (encCNF φ)) ⇔ B 中有候选在 cslib 的 CNF.eval 下满足 φ |
| `taskCells_official` | Audit/OfficialMatch.lean:75 | taskCells envOfSat x 是“满足上一条官方条件的候选集上，cslib 编码长度（encFintype + encBool）之和”的可取到的最小值（IsLeast）；在 cslib CNF φ 上 = (varC φ + 1)·2^(varC φ) |
| `firstSteps_official` | Audit/OfficialMatch.lean:110 | firstSteps envOfSat x 是同一最小值；对每个 k，firstSteps ≤ \|w\|^k+k ⇔ 存在官方 Env 机器在 Cook 输入 w 上写出这么多格且 Env.tM ≤ \|w\|^k+k |
| `shortcut_task_as_m_grows` | Audit/OfficialMatch.lean:139 | 前提 FitsWith SatNat e k（陈述，不断言）与 m 增长（n 至多是 m 的多项式）：对每个 M 有 m ≥ M 的数据使 (m+1)·2^m 超过 e 自己的窗口；在那里窗口内的共用候选集 C 少于 2^m 个，compTaskI 每轮相同、每轮非空、都在 e 的搜索读集里（chainK）；且这些数据上 ¬OwnKFit envOfSat。不断言任何一端，无机器下界，未与 chainO 连接 |

验证（在 77a06ea 上实际运行）：
- `lake build Audit.Solution Audit.Challenge` 通过；sorry 只在 Audit/Challenge.lean。
- `#print axioms`：四条新定理与 chainO、verumM、chainT 均为 [propext, Classical.choice, Quot.sound]。
- 新证明里没有显式的 classical / by_cases / Classical.*；shortcut_task_as_m_grows 的证明项里直接出现 Decidable.byContradiction，来自 omega 对 ℕ 不等式的处理。被调用的既有引理与库带来的 Classical.choice 只作信息。
- `lake comparator --paranoid --json`（审计检出目录，2026-12-15 12:01:58 → 12:05:40，EXIT 0）：判定 accepted；6 个内核（nanoda、lean4lean 32295、con-ron 32298、con-leche 32298、Lean paranoid、Lean default）以及 compare_statements、check_axioms 等全部 success。
- 运行前后 sha 检查：1210 个被跟踪文件与 77a06ea 逐个相同，0 个不同；theorem_names 1347（原 1343 + 4），与 Challenge、Solution 的名字和顺序一致。


## 共用读集与按候选求和：能推出什么（分支 derive-shared-sum，提交 31abfe9，2026-12-15 Asia/Shanghai）

新文件 `Audit/DeriveShared.lean`，只加定理，没有改动任何已有定义，不连 chainO，不断言任何一端，不涉及任何机器。

| Lean 名 | 位置 | 内容 |
|---|---|---|
| `deliveryStep_k_fixed` | Audit/DeriveShared.lean:27 | hCon 下每个 σ_SAT 无切证明的交付 ∃ 步：实例 = 自由变量 m 的值（取遍 ℕ），k 值在改变实例时不变（k 定在 ∀x 之前） |
| `shared_iff_settlesAt` | Audit/DeriveShared.lean:48 | 若候选集是 ∀x 之前定下的值的函数，则"在每个用到它的实例上定下目标" ⇔ SettlesAt ⇔（envOfSat 中）= 全集 |
| `deliveryStep_shared_iff_settlesAt` | Audit/DeriveShared.lean:64 | 前两条合在交付步上 |
| `fixedWidth_pairs` | Audit/DeriveShared.lean:83 | (候选, 判定) 列表用 cslib 每对编码（encFintype ++ encBool）定宽拼接：单射，长度 = 每对 cslib 码长之和 = (m+1)·个数 |
| `encList_pairs_length` | Audit/DeriveShared.lean:124 | cslib 自己的列表编码 encList (encProd encFintype encBool)：长度 (4m+5)·个数 = 4·(上述和) + 个数 |
| `taskCells_fixedWidth` | Audit/DeriveShared.lean:153 | 定宽码长 = Σ candTotalCells；在 SettlesAt 集上的最小值可取到且 = taskCells envOfSat x |
| `taskCells_encList` | Audit/DeriveShared.lean:178 | cslib 列表码长 = 4·Σ candTotalCells + \|R\|；最小值 = 4·taskCells + 2^m，介于 taskCells 与 5·taskCells 之间 |

剩余（如实）：(1) 交付步的公式里不带候选集，"候选集是 ∀x 之前定下的值的函数"没有从规则推出（交付的 τ 是 t = n^k+k，本身随实例变；instRule_small 表明逐实例选择每实例至多 1 个候选即可）。(2) cslib 官方列表编码带分隔与首分量加倍，长度不是这个和而是 4·和 + 个数；这个和恰好等于 cslib 每对编码的定宽拼接（单射）的长度。

验证（在 31abfe9 上实际运行）：
- `lake build Audit.Challenge Audit.Solution` 通过；sorry 只在 Audit/Challenge.lean。
- `#print axioms`：七条新定理及其 x_ 条目、chainO、verumM、chainT 均为 [propext, Classical.choice, Quot.sound]。
- 新证明里没有显式 classical；fixedWidth_pairs 与 taskCells_encList 的证明项里出现 Decidable.byContradiction，来自 omega 对 ℕ 不等式（可判定）的处理。
- `lake comparator --paranoid --json`（新克隆 /workspace/rigor_ds_shared/repo，2026-12-15 12:45:39 → 12:49:16，EXIT 0）：accepted；6 个内核（nanoda、lean4lean、con-ron、con-leche、Lean paranoid、Lean default）及 compare_statements、check_axioms 全部 success。第一次运行因克隆里缺 pins/Foundation/.lake 在 build_challenge 失败（只读文件系统），补拷后重跑。
- 运行前后 sha 检查：1211 个被跟踪文件与 31abfe9 逐个相同，0 个不同；theorem_names 1354（1347 + 7），与 Challenge、Solution、报告的名字和顺序一致。


## 逐实例选择 = 目标自己的任务；读 = 共用部分 + 任务部分（分支 derive-shared-sum，提交 87d7a63，2026-12-15 Asia/Shanghai）

新文件 `Audit/SelectionTask.lean`，只加定理，没有改动任何已有定义，不连 chainO，不断言任何一端，不涉及任何机器或步数。

| Lean 名 | 位置 | 内容 |
|---|---|---|
| `settlesInst_envOfSat_iff` | Audit/SelectionTask.lean:28 | envOfSat 中：候选集定下实例 ⇔（实例可满足 → 集合本身含一个解） |
| `selection_is_task` | Audit/SelectionTask.lean:42 | 定下每个实例的选择 S：在每个可满足实例上 S 含一个解；若每实例至多 1 个候选，则 S cs = {t} 且 t 是解（选择即目标的求解任务） |
| `selection_task_rounds` | Audit/SelectionTask.lean:60 | chainK 的读集结论推广到任意定下每个实例的选择：\|C\| < 2^m 时 compTaskI C i 每轮相同、每轮不空，其中每个 t 都在 S (ptCons t) 里 |
| `selection_decomp` | Audit/SelectionTask.lean:73 | 每个实例被 C ∪ (S cs \\ C) 定下，任务部分 S cs \\ C ⊆ compTaskI C 0；任务部分处处为空 ⇔ SettlesAt C ⇔ C = 全集 ⇔ compTaskI C 0 = ∅ |
| `deliveryStep_read_decomp` | Audit/SelectionTask.lean:97 | 交付 ∃ 步上，对 k 值的函数 G：单靠 G 定下每个实例 ⇔ 对任一定下每个实例的 S 任务部分处处为空 ⇔ G = 全集 |

剩余（如实）："环境能供给的部分 = ∀x 之前定下的数据"仍是对规则的读法，不是定理；这些定理证明的是：不共用的那部分恰好是目标自己的求解任务（含解），而 SettlesAt 恰好刻画"任务部分为空"。

验证（在 87d7a63 上实际运行）：build 通过；五条新定理及其 x_ 条目与 chainO、verumM、chainT 的公理均为 [propext, Classical.choice, Quot.sound]；sorry 只在 Challenge.lean（Defs.lean 里只是注释文字）；新证明中无显式 classical，也无 byContradiction/byCases；`lake comparator --paranoid --json`（新克隆 /workspace/rigor_sel_task/repo，13:01:18 → 13:04:54，EXIT 0）accepted，6 个内核全部 success；运行前后 1212 个被跟踪文件与 87d7a63 逐个相同；theorem_names 1359（1354 + 5），与 Challenge、Solution、报告一致且同序。


## 官方编码下的往返；交付步 ∀x 之前的数据 = 官方的（机器，k）（分支 derive-shared-sum，提交 d5a254a，2026-12-15 Asia/Shanghai）

新文件 `Audit/OfficialK.lean`，只加定理，没有改动任何已有定义，不连 chainO，不断言任何一端。

| Lean 名 | 位置 | 内容 |
|---|---|---|
| `race_of_ge` | Audit/OfficialK.lean:28 | 任何计数 c φ ≥ (m+1)·2^m 都有 race_official 的往返形状（纯算术，只用下界） |
| `race_of_sandwich` | Audit/OfficialK.lean:47 | 同上，条件写成 (m+1)·2^m ≤ c φ ≤ K·(m+1)·2^m |
| `race_official_encList` | Audit/OfficialK.lean:59 | cslib encList 在定下目标的候选集上的最小长度 = (4m+5)·2^m（IsLeast），介于 (m+1)·2^m 与 5·(m+1)·2^m，并有同样的往返 |
| `deliveryStep_machine_k_fixed` | Audit/OfficialK.lean:87 | hCon 下每个 σ_SAT 无切证明的交付 ∃ 步：实例变量 m 既不在 k 项里，也不在机器项里 |
| `deliveryStep_official_k` | Audit/OfficialK.lean:157 | 两项的值在每个实例上相同；步公式 ⇔ (τ = \|x\|^k+k ∧ (e 在 \|x\|^k+k 内接受 x ↔ SatNat x))；在每个实例上成立 ⇒ FitsWith SatNat e k；FitsWith 在 cslib CNF 上即官方 (encCNF φ).length^k+k 内接受 ⇔ 可满足；(∃ e k, FitsWith SatNat e k) ⇔ Millennium.ClayPVersusNP |

剩余（如实）：唯一的读法是"定在 ∀x 之前的（机器，k）就是环境所能供给的"。（机器，k）与官方 P 定义里的那一对的对应，已由上表最后一条证明。

验证（在 d5a254a 上实际运行）：build 通过；五条新定理及其 x_ 条目、chainO、verumM、chainT 的公理均为 [propext, Classical.choice, Quot.sound]；sorry 只在 Challenge.lean（Defs.lean 里只是注释文字）。我们自己的证明里：deliveryStep_machine_k_fixed 用了 classical（只为 family_or_drop 要求的 DecidablePred 实例），并对 Nonempty 用了 Classical.choice（和已有的 deliveryStep_access 写法相同）；race_of_ge 与 race_official_encList 里有 Decidable.byContradiction，来自 omega 处理 ℕ 不等式（可判定）。`lake comparator --paranoid --json` 在复用的克隆 /workspace/rigor_sel_task/repo 上运行（fetch 后 checkout，跑前确认工作区干净；13:15:22 → 13:19:17，EXIT 0）：accepted，6 个内核全部 success。运行前后 1213 个被跟踪文件与 d5a254a 逐个相同。theorem_names 1364（1359 + 5），与 Challenge、Solution、报告一致且同序。


## 交付步的数据不随实例与输入长度变化（分支 derive-shared-sum，提交，2026-12-15 Asia/Shanghai）

只在 `Audit/OfficialK.lean` 末尾加 1 条定理，没有新增或改动任何定义，不连 chainO，不断言任何一端，不涉及任何机器的步数。

| Lean 名 | 位置 | 内容 |
|---|---|---|
| `deliveryStep_data_length_free` | Audit/OfficialK.lean:212 | hCon 下每个 σ_SAT 无切证明的交付 ∃ 步：对除实例变量 m 之外的每一组赋值，有一对（机器 e，k），在每个实例 x（任意长度）上机器项的值 = e、k 项的值 = k，且步公式 ⇔ (τ = `inputLen x ^ k + k` ∧ (e 在其内接受 x ↔ SatNat x))；因此任何只是（机器，k）的函数的数据（对任意 G : ℕ → ℕ → X）在所有实例、所有长度上取同一个值；每个长度 n 都是某个实例的长度（inputLen x = n） |

剩余（如实）：交付步的公式里不带候选集，"候选集是（机器，k）的函数"没有被这条定理证明；这条定理只说明：只要候选集对照到（机器，k），它就不随长度与实例变化。

验证（在 上实际运行）：build 通过；`deliveryStep_data_length_free`、`x_deliveryStep_data_length_free`、chainO、verumM 的公理均为 [propext, Classical.choice, Quot.sound]；sorry 只在 Challenge.lean。新证明脚本里没有显式 classical、by_cases、Classical.*，证明项里也没有 Decidable.byContradiction、Classical.*；它调用 deliveryStep_official_k，经它继承 deliveryStep_machine_k_fixed 里已有的两处（classical 于 OfficialK:93，Classical.choice 于 :149），只作信息。`lake comparator --paranoid --json`（/workspace/rigor_sel_task/repo，14:09 → 14:12，EXIT 0）accepted；6 个内核全部 success（lean4lean checked 32347，con-leche 与 con-ron 各 accepted 32350）；theorem_names 1365（1364 + 1）。运行后 1213 个被跟踪文件逐个与 a3ce07f 比 sha256：1209 个相同，4 个不同（OfficialK.lean、Challenge.lean、Solution.lean、comparator.json，即本提交有意改动的文件）。
