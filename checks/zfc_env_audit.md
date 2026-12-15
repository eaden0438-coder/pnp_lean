# ZFC-as-environment audit , every occurrence of 𝗭𝗙𝗖 in PCNPStep2/*.lean

Clay environment = Foundation `𝗣𝗔` (math base rules on ℕ) + Clay 1.1–1.3 inside σ_SAT_matrix; T(e) = ∃k∀x∃t σ_SAT_matrix, σ_SAT = ∃e T(e). Counterparts in `PCNPStep2/ClayEnv.lean` (build) and `checks/clay_env.lean` (draft).

Status per file: what each occurrence became.


## PCNPStep2/BounceAttempt.lean (8)
Became: exists_cutFree_proof → `clay_exists_cutFree_proof` (build); bounce_x_iff_bridge, bounce_x_of_clay, bounce_8_2_or_8_3: not ported (iff with Bounce / soundness: excluded)

- [ ] PCNPStep2/BounceAttempt.lean:16: `/-- 𝗭𝗙𝗖 ⊢ σ 时，有一个不含切的 𝗭𝗙𝗖 证明（Foundation `hauptsatz`，所用公理不变）。 -/`
- [ ] PCNPStep2/BounceAttempt.lean:17: `theorem exists_cutFree_proof {σ : Sentence ℒₛₑₜ} (h : 𝗭𝗙𝗖 ⊢ σ) :`
- [ ] PCNPStep2/BounceAttempt.lean:18: `∃ p : 𝗭𝗙𝗖.Proof σ, LK.Derivation.IsCutFree p.derivation := by`
- [ ] PCNPStep2/BounceAttempt.lean:34: `theorem bounce_8_2_iff_bridge (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_2 ↔ Bridge_8_2 := by`
- [ ] PCNPStep2/BounceAttempt.lean:43: `theorem bounce_8_3_iff_bridge (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 ↔ Bridge_8_3 := by`
- [ ] PCNPStep2/BounceAttempt.lean:66: `theorem core_iff_bounces (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/BounceAttempt.lean:71: `theorem bounce_8_2_iff_clay_imp (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/BounceAttempt.lean:79: `theorem bounce_8_3_iff_not_clay_imp (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`

## PCNPStep2/BounceSymbols.lean (2)
Became: kept (ZFC); not re-encoded

- [ ] PCNPStep2/BounceSymbols.lean:15: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/BounceSymbols.lean:32: `∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →`

## PCNPStep2/Complete.lean (8)
Became: kept (ZFC); its first half is layer 2 (needs the delivered machine via delivery_is_shortcut = soundness); not re-encoded

- [ ] PCNPStep2/Complete.lean:18: `theorem pcnp_lean_complete (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/Complete.lean:20: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Complete.lean:76: `((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ Millennium.ClayPVersusNP) ∧`
- [ ] PCNPStep2/Complete.lean:86: `(∀ p : 𝗭𝗙𝗖.Proof φ_Clay,`
- [ ] PCNPStep2/Complete.lean:88: `∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧`
- [ ] PCNPStep2/Complete.lean:107: `(∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),`
- [ ] PCNPStep2/Complete.lean:109: `∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧`
- [ ] PCNPStep2/Complete.lean:116: `(𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP))`

## PCNPStep2/CompleteLayered.lean (11)
Became: layer1_rules uses hCon on 𝗭𝗙𝗖 only for link1 → Clay counterpart `clay_frame`; layer2/layer3 ZFC statements kept; no Clay-env layered wrapper yet

- [ ] PCNPStep2/CompleteLayered.lean:4: `第 2 层：“= 已证”假设下（∀ p : 𝗭𝗙𝗖.Proof φ_Clay …）真正依赖交出的 M、k 的那些合取项。`
- [ ] PCNPStep2/CompleteLayered.lean:19: `theorem layer1_rules (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/CompleteLayered.lean:40: `(¬ ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ (𝗭𝗙𝗖 ⊢ ∼φ_Clay))) ∧`
- [ ] PCNPStep2/CompleteLayered.lean:54: `theorem layer2_eq_assumption (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/CompleteLayered.lean:55: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/CompleteLayered.lean:85: `((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ Millennium.ClayPVersusNP) ∧`
- [ ] PCNPStep2/CompleteLayered.lean:94: `theorem layer3_ne_assumption (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/CompleteLayered.lean:98: `(∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),`
- [ ] PCNPStep2/CompleteLayered.lean:99: `∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧`
- [ ] PCNPStep2/CompleteLayered.lean:103: `(𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP)) :=`
- [ ] PCNPStep2/CompleteLayered.lean:107: `theorem pcnp_lean_layered (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`

## PCNPStep2/CutFreeConsistency.lean (14)
Became: isCutFree_of_stepOf is language-generic → used as `clay_step_cutFree` (build); consistent_of_bounce_x / *_of_inconsistent: not ported yet (ZFC kept)

- [ ] PCNPStep2/CutFreeConsistency.lean:6: `𝗭𝗙𝗖 若不相容，取用到的公理 A 的一个 ∼A 推导（不相容的定义本身），Hauptsatz 去切，`
- [ ] PCNPStep2/CutFreeConsistency.lean:40: `/-- 𝗭𝗙𝗖 不相容（不借模型）：有公理 A ⊆ 𝗭𝗙𝗖 和一个不含切的 ∼A 推导。 -/`
- [ ] PCNPStep2/CutFreeConsistency.lean:41: `lemma cutFree_neg_axioms_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/CutFreeConsistency.lean:42: `∃ A : Multiset (Sentence ℒₛₑₜ), (∀ a ∈ A, a ∈ 𝗭𝗙𝗖) ∧`
- [ ] PCNPStep2/CutFreeConsistency.lean:50: `/-- 𝗭𝗙𝗖 不相容时，存在一个不含切的 φ_Clay 证明，里面确有交出步（原陈述，不借模型）。 -/`
- [ ] PCNPStep2/CutFreeConsistency.lean:51: `theorem delivery_step_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/CutFreeConsistency.lean:52: `∃ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation ∧`
- [ ] PCNPStep2/CutFreeConsistency.lean:67: `/-- 𝗭𝗙𝗖 不相容时，存在一个不含切的 ∼φ_Clay 证明，里面确有判定步（all，不借模型）。 -/`
- [ ] PCNPStep2/CutFreeConsistency.lean:68: `theorem judgement_step_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/CutFreeConsistency.lean:69: `∃ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation ∧`
- [ ] PCNPStep2/CutFreeConsistency.lean:90: `/-- 8.2 撞回要求 𝗭𝗙𝗖 一致（原陈述，不借模型）。 -/`
- [ ] PCNPStep2/CutFreeConsistency.lean:91: `theorem consistent_of_bounce_8_2 (h : Bounce_8_2) : Entailment.Consistent 𝗭𝗙𝗖 := by`
- [ ] PCNPStep2/CutFreeConsistency.lean:96: `/-- 8.3 撞回要求 𝗭𝗙𝗖 一致（原陈述，不借模型）。 -/`
- [ ] PCNPStep2/CutFreeConsistency.lean:97: `theorem consistent_of_bounce_8_3 (h : Bounce_8_3) : Entailment.Consistent 𝗭𝗙𝗖 := by`

## PCNPStep2/Delivery.lean (4)
Became: Delivery_8_2/8_3, Bounce_8_2/8_3 (ZFC) → Clay env statements written inline in `clay_delivery_8_2/8_3` (build) and `link5_clay`/`link5_clay_eq` (checks)

- [ ] PCNPStep2/Delivery.lean:46: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Delivery.lean:54: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Delivery.lean:62: `∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Delivery.lean:69: `∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →`

## PCNPStep2/DeliveryProof.lean (8)
Became: not_drop_conclusion → `clay_not_drop_conclusion`; delivery_8_2/8_3 → `clay_delivery_8_2/8_3`; emb_φ_Clay_eq/emb_neg_φ_Clay_eq → `emb_σ_SAT_eq`/`emb_neg_σ_SAT_eq` (all ClayEnv.lean, build)

- [ ] PCNPStep2/DeliveryProof.lean:8: `* 对 𝗭𝗙𝗖 的不含切证明 p：若没有引入 φ_Clay（或 ∼φ_Clay）的那一步，删去之后得到 ∼(所用公理) 的推导，`
- [ ] PCNPStep2/DeliveryProof.lean:9: `即 𝗭𝗙𝗖 不相容；与路线 A 的前提 hCon（这道题的规则本身合法）矛盾。`
- [ ] PCNPStep2/DeliveryProof.lean:10: `这里只用 Con(𝗭𝗙𝗖)，不用可靠性去碰 8.2/8.3 的桥本身。`
- [ ] PCNPStep2/DeliveryProof.lean:161: `/-- 从 𝗭𝗙𝗖 的证明里删去结论 σ（全部出现）后若仍可推导，则 𝗭𝗙𝗖 不相容，矛盾。`
- [ ] PCNPStep2/DeliveryProof.lean:163: `lemma not_drop_conclusion (hCon : Entailment.Consistent 𝗭𝗙𝗖) {σ : Sentence ℒₛₑₜ} (p : 𝗭𝗙𝗖.Proof σ)`
- [ ] PCNPStep2/DeliveryProof.lean:174: `have hinc : Entailment.Inconsistent 𝗭𝗙𝗖 :=`
- [ ] PCNPStep2/DeliveryProof.lean:195: `theorem delivery_8_2 (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Delivery_8_2 := by`
- [ ] PCNPStep2/DeliveryProof.lean:205: `theorem delivery_8_3 (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Delivery_8_3 := by`

## PCNPStep2/Forcing.lean (12)
Became: kept (ZFC); delivery_is_shortcut / delivery_ne_is_judgement use Universe (soundness) — excluded from the Clay chain, not ported

- [ ] PCNPStep2/Forcing.lean:3: `* 𝗭𝗙𝗖 若证出 φ_Clay，则 ClayPVersusNP 成立（SAT ∈ P），并且证明里有交出那一步（delivery_8_2）。`
- [ ] PCNPStep2/Forcing.lean:4: `* 𝗭𝗙𝗖 若证出 ∼φ_Clay，则 ClayPVersusNP 不成立（SAT ∉ P），并且证明里有最后判定那一步（delivery_8_3）。`
- [ ] PCNPStep2/Forcing.lean:18: `/-- 交出 =：𝗭𝗙𝗖 证出 φ_Clay，则 Clay 陈述成立。 -/`
- [ ] PCNPStep2/Forcing.lean:19: `theorem delivery_is_shortcut : (𝗭𝗙𝗖 ⊢ φ_Clay) → Millennium.ClayPVersusNP := fun h ↦`
- [ ] PCNPStep2/Forcing.lean:23: `theorem delivery_is_shortcut_SAT : (𝗭𝗙𝗖 ⊢ φ_Clay) → SAT ∈ P encCNF := fun h ↦`
- [ ] PCNPStep2/Forcing.lean:26: `/-- 交出 ≠（最后判定）：𝗭𝗙𝗖 证出 ∼φ_Clay，则 Clay 陈述不成立。 -/`
- [ ] PCNPStep2/Forcing.lean:27: `theorem delivery_ne_is_judgement : (𝗭𝗙𝗖 ⊢ ∼φ_Clay) → ¬ Millennium.ClayPVersusNP := fun h ↦`
- [ ] PCNPStep2/Forcing.lean:31: `theorem delivery_ne_is_judgement_SAT : (𝗭𝗙𝗖 ⊢ ∼φ_Clay) → SAT ∉ P encCNF := fun h ↦`
- [ ] PCNPStep2/Forcing.lean:57: `theorem forced_8_2 (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/Forcing.lean:58: `(𝗭𝗙𝗖 ⊢ φ_Clay) → Delivery_8_2 ∧ Millennium.ClayPVersusNP := fun h ↦`
- [ ] PCNPStep2/Forcing.lean:62: `theorem forced_8_3 (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/Forcing.lean:63: `(𝗭𝗙𝗖 ⊢ ∼φ_Clay) → Delivery_8_3 ∧ ¬ Millennium.ClayPVersusNP := fun h ↦`

## PCNPStep2/HybridStop.lean (2)
Became: kept (ZFC); not re-encoded

- [ ] PCNPStep2/HybridStop.lean:18: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/HybridStop.lean:45: `p : Theory.Proof 𝗭𝗙𝗖 φ_Clay`

## PCNPStep2/MutualLock.lean (10)
Became: not_both_ends_Con → `clay_frame`; bounce_8_3_of_eq_end_Con → `clay_ne_blocked_of_eq_end`; bounce_8_2_of_ne_end_Con → `clay_eq_blocked_of_ne_end` (build)

- [ ] PCNPStep2/MutualLock.lean:3: `在路线 A 的前提“这道题的规则本身合法”（Entailment.Consistent 𝗭𝗙𝗖）下，纯推导层面写出：`
- [ ] PCNPStep2/MutualLock.lean:4: `= 端走到（𝗭𝗙𝗖 ⊢ φ_Clay）时，≠ 端的判定步在任何不含切的 ∼φ_Clay 证明里都不出现（Bounce_8_3）；反过来同样。`
- [ ] PCNPStep2/MutualLock.lean:15: `theorem not_both_ends_Con (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/MutualLock.lean:16: `¬ ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)) := by`
- [ ] PCNPStep2/MutualLock.lean:20: `/-- 互锁（= 端走到则 ≠ 端被撞回）：规则合法且 𝗭𝗙𝗖 ⊢ φ_Clay 时，Bounce_8_3。 -/`
- [ ] PCNPStep2/MutualLock.lean:21: `theorem bounce_8_3_of_eq_end_Con (hCon : Entailment.Consistent 𝗭𝗙𝗖)`
- [ ] PCNPStep2/MutualLock.lean:22: `(h : 𝗭𝗙𝗖 ⊢ φ_Clay) : Bounce_8_3 :=`
- [ ] PCNPStep2/MutualLock.lean:25: `/-- 互锁（≠ 端走到则 = 端被撞回）：规则合法且 𝗭𝗙𝗖 ⊢ ∼φ_Clay 时，Bounce_8_2。 -/`
- [ ] PCNPStep2/MutualLock.lean:26: `theorem bounce_8_2_of_ne_end_Con (hCon : Entailment.Consistent 𝗭𝗙𝗖)`
- [ ] PCNPStep2/MutualLock.lean:27: `(h : 𝗭𝗙𝗖 ⊢ ∼φ_Clay) : Bounce_8_2 :=`

## PCNPStep2/NeEndChain.lean (2)
Became: link1 → `clay_frame`; link3 → `clay_target_is_sigma`; link4 → `clay_link4`; link2/link6 are arithmetic (σ_SAT_matrix) already, reused as `clay_target_matrix` (build)

- [ ] PCNPStep2/NeEndChain.lean:13: `theorem link1_frame (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/NeEndChain.lean:14: `¬ ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)) :=`

## PCNPStep2/OmegaArith.lean (1)
Became: kept (ZFC); not re-encoded

- [ ] PCNPStep2/OmegaArith.lean:19: `that any later `𝗭𝗙𝗖 ⊢` development can treat as defined, total, and`

## PCNPStep2/Simplified.lean (7)
Became: kept (ZFC); not re-encoded

- [ ] PCNPStep2/Simplified.lean:18: `theorem pcnp_lean_simplified (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/Simplified.lean:20: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Simplified.lean:53: `(∀ p : 𝗭𝗙𝗖.Proof φ_Clay,`
- [ ] PCNPStep2/Simplified.lean:55: `∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧`
- [ ] PCNPStep2/Simplified.lean:74: `(∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),`
- [ ] PCNPStep2/Simplified.lean:76: `∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧`
- [ ] PCNPStep2/Simplified.lean:83: `(𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP))`

## PCNPStep2/SingleFact.lean (3)
Became: kept (ZFC); not re-encoded

- [ ] PCNPStep2/SingleFact.lean:14: `theorem single_fact_iff_core (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/SingleFact.lean:15: `((∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/SingleFact.lean:20: `(∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →`

## PCNPStep2/Smoke.lean (1)
Became: kept (ZFC); smoke test only

- [ ] PCNPStep2/Smoke.lean:16: `later theorem can mention both `𝗭𝗙𝗖 ⊢ φ` and `Millennium.ClayPVersusNP`.`

## PCNPStep2/Statements.lean (7)
Became: P_C_NP_Core / Bridge_8_2 / Bridge_8_3 (ZFC) → Clay env: `clay_core (hCon : Entailment.Consistent 𝗣𝗔) : ¬(𝗣𝗔 ⊢ σ_SAT) ∧ ¬(𝗣𝗔 ⊢ ∼σ_SAT)` (checks/clay_env.lean; assembles, open at link5_clay / link5_clay_eq)

- [ ] PCNPStep2/Statements.lean:6: `E = 𝗭𝗙𝗖（Foundation `ZermeloFraenkelChoice`，未改动）。`
- [ ] PCNPStep2/Statements.lean:21: `/-- 总定理的核心部分：𝗭𝗙𝗖 证不出 φ_Clay（=），也证不出 ∼φ_Clay（≠）。 -/`
- [ ] PCNPStep2/Statements.lean:22: `abbrev P_C_NP_Core : Prop := ¬ (𝗭𝗙𝗖 ⊢ φ_Clay) ∧ ¬ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)`
- [ ] PCNPStep2/Statements.lean:26: `P_C_NP_Core ↔ Entailment.Independent 𝗭𝗙𝗖 φ_Clay := Iff.rfl`
- [ ] PCNPStep2/Statements.lean:31: `所以这样的推导不存在。陈述只用 Foundation 的 `⊢`、`𝗭𝗙𝗖` 与已证忠实的 φ_Clay。 -/`
- [ ] PCNPStep2/Statements.lean:32: `abbrev Bridge_8_2 : Prop := ¬ (𝗭𝗙𝗖 ⊢ φ_Clay)`
- [ ] PCNPStep2/Statements.lean:38: `abbrev Bridge_8_3 : Prop := ¬ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)`

## PCNPStep2/Steps221.lean (10)
Became: kept (ZFC); layer 2 (machine from delivery); not re-encoded

- [ ] PCNPStep2/Steps221.lean:19: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps221.lean:37: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps221.lean:52: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps221.lean:82: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps221.lean:120: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps221.lean:135: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps221.lean:156: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps221.lean:181: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps221.lean:205: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps221.lean:273: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`

## PCNPStep2/Steps222.lean (11)
Became: kept (ZFC); layer 2; not re-encoded

- [ ] PCNPStep2/Steps222.lean:19: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:38: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:55: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:78: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:100: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:126: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:147: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:166: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:186: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:206: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps222.lean:222: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`

## PCNPStep2/Steps24R.lean (10)
Became: kept (ZFC); layer 2; not re-encoded

- [ ] PCNPStep2/Steps24R.lean:19: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps24R.lean:39: `/-- 推理 1（L375–377）：任意神奇捷径若存在，仍在环境 E 里，不能靠另一套数学逃。交出它的是这同一个 𝗭𝗙𝗖 里的证明，它满足的是这同一套数学里的 Clay 陈述（delivery_is_shortcut）。 -/`
- [ ] PCNPStep2/Steps24R.lean:41: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps24R.lean:49: `(𝗭𝗙𝗖 ⊢ φ_Clay) ∧ Millennium.ClayPVersusNP := by`
- [ ] PCNPStep2/Steps24R.lean:57: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps24R.lean:80: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps24R.lean:102: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps24R.lean:129: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps24R.lean:179: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`
- [ ] PCNPStep2/Steps24R.lean:207: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`

## PCNPStep2/StuckAtDelivery.lean (8)
Became: kept (ZFC); not re-encoded

- [ ] PCNPStep2/StuckAtDelivery.lean:21: `theorem stuck_at_delivery (hCon : Entailment.Consistent 𝗭𝗙𝗖) :`
- [ ] PCNPStep2/StuckAtDelivery.lean:24: `(∀ p : 𝗭𝗙𝗖.Proof φ_Clay,`
- [ ] PCNPStep2/StuckAtDelivery.lean:26: `∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧`
- [ ] PCNPStep2/StuckAtDelivery.lean:45: `(∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),`
- [ ] PCNPStep2/StuckAtDelivery.lean:47: `∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧`
- [ ] PCNPStep2/StuckAtDelivery.lean:54: `(𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP))`
- [ ] PCNPStep2/StuckAtDelivery.lean:58: `obtain ⟨q, hq⟩ := exists_cutFree_proof (⟨p⟩ : 𝗭𝗙𝗖 ⊢ φ_Clay)`
- [ ] PCNPStep2/StuckAtDelivery.lean:63: `obtain ⟨q, hq⟩ := exists_cutFree_proof (⟨p⟩ : 𝗭𝗙𝗖 ⊢ ∼φ_Clay)`

## PCNPStep2/StuckSyntactic.lean (5)
Became: forced_8_x_syn kept (ZFC); not re-encoded

- [ ] PCNPStep2/StuckSyntactic.lean:16: `theorem forced_8_2_syn (hCon : Entailment.Consistent 𝗭𝗙𝗖) (h : 𝗭𝗙𝗖 ⊢ φ_Clay) :`
- [ ] PCNPStep2/StuckSyntactic.lean:17: `∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧`
- [ ] PCNPStep2/StuckSyntactic.lean:38: `theorem forced_8_3_syn (hCon : Entailment.Consistent 𝗭𝗙𝗖) (h : 𝗭𝗙𝗖 ⊢ ∼φ_Clay) :`
- [ ] PCNPStep2/StuckSyntactic.lean:39: `∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧`
- [ ] PCNPStep2/StuckSyntactic.lean:62: `∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →`

## PCNPStep2/ToSet.lean (2)
Became: kept (ZFC); not re-encoded

- [ ] PCNPStep2/ToSet.lean:25: ``𝗭𝗙𝗖 ⊢` totality and functionality). Those proofs, once available,`
- [ ] PCNPStep2/ToSet.lean:26: `can instantiate `DirectTranslation 𝗭𝗙𝗖 ℒₒᵣ` with the same defining`

## STATUS.md (33)
Became: historical ZFC rows kept as record; section added stating the Clay environment and counterparts.

- [ ] STATUS.md:14: `| 题目本身 | `P_C_NP_Core_iff_Independent`、`P_C_NP_Core_iff_bridges` | Statements.lean | P_C_NP_Core 逐字就是“ZFC 证不出 φ_Clay，也证不出 ∼φ_Clay” | 已证（Iff.rfl） |`
- [ ] STATUS.md:36: `| 推理 1（L375–377） | `reasoning1_in_E` | Steps24R.lean | 交出它的是同一个 𝗭𝗙𝗖 里的证明，它满足同一套数学里的 Clay 陈述 | 已证（复述） |`
- [ ] STATUS.md:51: `| 8.1（L817–819） | `delivery_8_2` | DeliveryProof.lean | ZFC 里任何不含切的 φ_Clay 证明，都含一步 exs，交出 φ_Clay 开头“存在一台机器”的项 t | 已证 |`
- [ ] STATUS.md:52: `| 8.1（L817–819） | `delivery_8_3` | DeliveryProof.lean | ZFC 里任何不含切的 ∼φ_Clay 证明，都含一步 all，对任意机器作“没有这样的 k”的判定 | 已证 |`
- [ ] STATUS.md:53: `| 8.1 | `exists_cutFree_proof` | BounceAttempt.lean | ZFC ⊢ σ 时有不含切的证明（Foundation hauptsatz） | 已证 |`
- [ ] STATUS.md:54: `| 8.2（L821–823） | `delivery_is_shortcut` | Forcing.lean | ZFC ⊢ φ_Clay ⇒ Clay P=NP 陈述成立（交出 = 交出神奇捷径） | 已证 |`
- [ ] STATUS.md:57: `| 8.2 | `bounce_8_2_iff_bridge` | BounceAttempt.lean | Bounce_8_2（交出那一步不出现）⇔ ¬(ZFC ⊢ φ_Clay) | 已证 |`
- [ ] STATUS.md:59: `| 8.3（L825–829） | `delivery_ne_is_judgement` | Forcing.lean | ZFC ⊢ ∼φ_Clay ⇒ Clay P=NP 陈述不成立 | 已证 |`
- [ ] STATUS.md:60: `| 8.3 | `bounce_8_3_iff_bridge` | BounceAttempt.lean | Bounce_8_3 ⇔ ¬(ZFC ⊢ ∼φ_Clay) | 已证 |`
- [ ] STATUS.md:62: `| 8.1（L817–819）、8.2（L821–823）、8.3（L825–829） | `stuck_at_delivery` | StuckAtDelivery.lean | 每个 ZFC 证明都被逼到交出那一步，并写出那一步交出的是什么（= 端：不含切的 q、exs 交出 t、两半；≠ 端：`
- [ ] STATUS.md:63: `| 总核心 | `bridge_8_2_or_8_3`、`bounce_8_2_or_8_3` | Forcing.lean / BounceAttempt.lean | 两端至少有一端到不了（由 ZFC 的可靠性） | 已证 |`
- [ ] STATUS.md:68: ``Bounce_8_2 ∧ Bounce_8_3`（即 `P_C_NP_Core`：ZFC ⊬ φ_Clay 且 ZFC ⊬ ∼φ_Clay）是 Lean 的目标（最强结论，循环结论的入口），正在形式化：当前 Prop F 的分段写法是形式化写错，不是逻辑缺口。`
- [ ] STATUS.md:70: `原因（一行）：Lean 里证明 ¬(ZFC ⊢ X) 的现成路线是给出一个 X 不成立的 ZFC 模型（可靠性），而对“=”那一端，这读出来就是“不存在这样的机器”——正是 L829 排除的写法。`
- [ ] STATUS.md:80: `Bounce_8_2 / Bounce_8_3 / P_C_NP_Core: still not closed. Any closing proof of either Bounce, from the cut-free derivation's structure alone, also prov`
- [ ] STATUS.md:81: `If 𝗭𝗙𝗖 is inconsistent, there is a cut-free φ_Clay proof that really contains the exs delivery step.`
- [ ] STATUS.md:85: `Under Consistent 𝗭𝗙𝗖: if the = end is derived then Bounce_8_3 holds, and if the ≠ end is derived then Bounce_8_2 holds.`
- [ ] STATUS.md:91: `- Retracted from the build: CutFreeConsistency.lean, moved to attic/CutFreeConsistency_retracted.lean. Its three lemmas went through del`
- [ ] STATUS.md:105: `What the stop needs: a lemma whose conclusion is about the all-step s (an occurrence in p.derivation) and whose only premise about 𝗭𝗙𝗖 is hCon.`
- [ ] STATUS.md:131: `The conclusion speaks about which LK steps occur in a 𝗭𝗙𝗖 derivation. The library has no model-free lemma that turns a clause fact on values into a re`
- [ ] STATUS.md:141: `The end sequent of p also contains ∼A (the ZFC axioms used). So formulas above s range over instances of subformulas of ZFC axioms, not only those of `
- [ ] STATUS.md:241: `- = end, `eq_end_from_ne (hCon) (h83)`. Verbatim stop: `hCon, h83, hNoRef : ¬𝗭𝗙𝗖 ⊢ ∼φ_Clay, hHere : 𝗭𝗙𝗖 ⊢ φ_Clay ⊢ False`.`
- [ ] STATUS.md:245: `The = end: with the ≠ end, Bounce_8_3 gives ¬𝗭𝗙𝗖 ⊢ ∼φ_Clay (hNoRef). Under hCon that is compatible with hHere : 𝗭𝗙𝗖 ⊢ φ_Clay, so the = end needs its o`
- [ ] STATUS.md:250: `- Piece (b), `ne_conclusion_not_obtained`: completing s ⇒ the ≠ conclusion (𝗭𝗙𝗖 ⊢ ∼φ_Clay) is not obtained.`
- [ ] STATUS.md:251: `In context: hNegT (link 4, "T is negated"), hPosed (link 3), hRules (link 2), hHolds (link 6, "target holds"). Verbatim stop: `hCon, p, hp, Γ, ψ, s, h`
- [ ] STATUS.md:269: `The piece of "the all step needs the frame whose target is T" the encoding does not yet carry: in Lean, the all step's environment is only what p.deri`
- [ ] STATUS.md:271: `To carry it, the dependence of every 𝗭𝗙𝗖 derivation on "the frame whose target is T" would need a Lean form. The candidates are adding T or its standi`
- [ ] STATUS.md:276: `- hClaim : 𝗭𝗙𝗖 ⊢ ∼φ_Clay: s is claimed as a completed step of a proof under that frame (Route A).`
- [ ] STATUS.md:280: `In Lean the frame consists of hCon, a statement about 𝗭𝗙𝗖 not deriving a contradiction, and link6_target_stands, a set of formula identities that hold`
- [ ] STATUS.md:281: `The judged formula being ∼T (hNeg) falsifies neither. hCon is untouched by one occurrence of ∼φ_Clay (with hCon, l1 only excludes 𝗭𝗙𝗖 ⊢ φ_Clay alongsi`
- [ ] STATUS.md:285: `Files: `PCNPStep2/RuleTheorems.lean` (layer 1), `PCNPStep2/CompleteLayered.lean` (`layer1_rules`, `layer2_eq_assumption`, `layer3_ne_assumption`, `pcn`
- [ ] STATUS.md:305: `| 2 | p : 𝗭𝗙𝗖.Proof φ_Clay, cut-free, exs step | `layer2_eq_assumption` | 交出的同一台 M、同一个 k 上的 19 项（判定 SAT、Delivered、t_M ≤ U、run 停机、2.3、2.3.1、2.3.2、推理 1、`
- [ ] STATUS.md:308: `| 3 | p : 𝗭𝗙𝗖.Proof ∼φ_Clay | `layer3_ne_assumption`.2 | ≠ 端：8.3 判定步 | L825–829 |`
- [ ] STATUS.md:312: `| 5 (layered) | — | `link5_layered` | checks/link5_layered.lean | **OPEN**. Hypotheses only `hCon, p, hp, Γ, ψ, s, hψ, hSub`; la`

## CLAIM_MAP.md (15)
Became: historical ZFC rows kept as record; section added stating the Clay environment and counterparts.

- [ ] CLAIM_MAP.md:12: `| 3 | “我们这个式子甚至就是规则本身导出的产物,如果我们的式子违法,那么都是在否定规则”;“克莱规则里想完成目标必须做到我们给出的式子的本质任务…这个前提可不是我定义，而是克莱规则给出的前提” (legality of t's content from 1.1–1.3) |`
- [ ] CLAIM_MAP.md:21: `| 12 | 8.2 所以这类证明在“要交出最后的 T_M”这一步被撞回去 (= end bounce, route A) | paper L823; | Bounce_8_2_Con | checks/ne_end_v1, route_A_close_v3 | — `
- [ ] CLAIM_MAP.md:22: `| 13 | “不等于端是规则推出式子这个目标啊，否定这个目标就等于否定规则的目标”; 8.3 这类证明在“要最后判定不存在这样的机器”这一步被撞回去 (≠ end bounce) | (18:54)； paper L827 | Bounce_8_3_Con `
- [ ] CLAIM_MAP.md:97: `| = end | “这一点完成后进入等于端其实很好证” | | `eq_end_from_ne` | checks/ne_chain.lean | this commit | — | checks | **OPEN**: `hCon, h83, hNoRef, hHere `
- [ ] CLAIM_MAP.md:102: `| 5b "'T cannot be met' is never reached" (the ≠ conclusion is not obtained) | | `ne_conclusion_not_obtained` | checks/link5`
- [ ] CLAIM_MAP.md:110: `| 5 | “目标都被假设不成立了，T本身都被否定了哪来的all规则会推出克莱环境” | `link5_frame` | checks/link5_frame.lean | **OPEN**: `hCon, p, hp, Γ, ψ, s, hψ, hSub, l4, l6`
- [ ] CLAIM_MAP.md:116: `Files: `PCNPStep2/RuleTheorems.lean` (layer 1), `PCNPStep2/CompleteLayered.lean` (`layer1_rules`, `layer2_eq_assumption`, `layer3_ne_assumption`, `pcn`
- [ ] CLAIM_MAP.md:136: `| 2 | p : 𝗭𝗙𝗖.Proof φ_Clay, cut-free, exs step | `layer2_eq_assumption` | 交出的同一台 M、同一个 k 上的 19 项（判定 SAT、Delivered、t_M ≤ U、run 停机、2.3、2.3.1、2.3.2、推理 1、`
- [ ] CLAIM_MAP.md:139: `| 3 | p : 𝗭𝗙𝗖.Proof ∼φ_Clay | `layer3_ne_assumption`.2 | ≠ 端：8.3 判定步 | L825–829 |`
- [ ] CLAIM_MAP.md:143: `| 5 (layered) | — | `link5_layered` | checks/link5_layered.lean | **OPEN**. Hypotheses only `hCon, p, hp, Γ, ψ, s, hψ, hSub`; la`
- [ ] CLAIM_MAP.md:149: `| A2 | frame route: rule_frame hCon applied to ⟨?, ⟨p⟩⟩ | `⊢ 𝗭𝗙𝗖 ⊢ φ_Clay` (this is the = endpoint itself, excluded) |`
- [ ] CLAIM_MAP.md:150: `| A3 | cut route: s derives Γ⁺, ∼T(&0); cut it against a rule derivation of T(&0) | `⊢ ∃ Δ, Nonempty (⊢ᴸᴷ¹ Δ + ⦃Rewriting.free (Rewriting.emb (isNatOp`
- [ ] CLAIM_MAP.md:161: `| B7 | frame clash: s completed ⇒ rules illegitimate | `⊢ Entailment.Inconsistent 𝗭𝗙𝗖` |`
- [ ] CLAIM_MAP.md:169: `| C2 | | `⊢ ∃ χ ∈ Γ, χ ≠ Rewriting.emb (∼φ_Clay) ∧ ∀ A ∈ 𝗭𝗙𝗖, χ ≠ ∼Rewriting.emb A` | doesn't connect yet; also no discharge f`
- [ ] CLAIM_MAP.md:171: `| C4 | | `⊢ ¬∀ A ∈ p.axioms, A ∈ 𝗭𝗙𝗖` | doesn't connect yet; p : 𝗭𝗙𝗖.Proof carries p.axioms ⊆ 𝗭𝗙𝗖 |`
