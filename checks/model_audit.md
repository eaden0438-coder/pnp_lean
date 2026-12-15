# model audit (2026-12-02, about 19:20 Asia/Shanghai)

Taint check: checks/taint_v1.lean / .out. It follows every PCNPStep2 theorem's full constant closure (types and values, opaque ones included) and flags
`models_of_provable` / `models_zfc` / `zfc_consistent` / `consistent_of_model` (soundness) and `SetTheory.Universe`.
Result: 47 theorems use soundness, and **all 47 reach it through one place**, Forcing.lean `delivery_is_shortcut` / `delivery_ne_is_judgement`
(`models_of_provable Universe.models_zfc h`). Another 32 use `Universe` only, never soundness. These are PhiClay/UniverseIso, the faithfulness check.

## (i) The retracted lemmas, re-proved with the same statements and without any model
PCNPStep2/CutFreeConsistency.lean (back in the build; 3 axioms; taint = none):
`delivery_step_of_inconsistent`, `judgement_step_of_inconsistent` (new, the ≠ side), `consistent_of_bounce_8_2`, `consistent_of_bounce_8_3`,
plus helpers `cutFree_neg_axioms_of_inconsistent`, `stepOf_cast`, `isCutFree_cast`.
Where the instance came in: the old proof went through `delivery_8_2` and `bounce_8_x_iff_bridge`, whose `not_drop_conclusion` used Foundation's
`zfc_consistent` instance (a model). That instance was our encoding shortcut. argument does not need it.
New proof: if 𝗭𝗙𝗖 is inconsistent, `Theory.Proof.inconsistent_iff` gives axioms A and a derivation of ∼A. Hauptsatz removes the cuts. Weakening by ψ[&0]
(or free ψ, using that the shifts of sentences are fixed) and then exs/all gives a cut-free φ_Clay (∼φ_Clay) proof whose last step is the delivery (judgement) step.
Statements are unchanged.

## (ii) Classification
| Use | Where | Class | Action |
|---|---|---|---|
| `universe_models_φ_Clay_iff`, `universe_models_neg_φ_Clay_iff`, the *_val/*_eval lemmas | PhiClay.lean | A: checks that φ_Clay says the Clay text | kept; not used in any bounce/route-A theorem |
| ω≅ℕ in Universe | UniverseIso.lean | A | kept |
| `SAT_mem_P_iff_ClayPVersusNP` | ClaySentence.lean | not tainted (no Universe, no soundness) | — |
| `delivery_is_shortcut`, `delivery_ne_is_judgement` (+ _SAT) | Forcing.lean | C: reads the delivery/judgement step as handing a meta-level machine / truth value via a model (layer 1, machine as subject); step is the derivation's own premise ψ[t] | kept as check, no longer needed by route A; syntactic replacements below |
| `forced_8_2/8_3` | Forcing.lean | B: the delivery half is clean, the Clay-truth half is soundness | replacement `forced_8_2_syn`, `forced_8_3_syn` (StuckSyntactic.lean, clean): delivered/judged step + its literal content |
| `stuck_at_delivery`, `pcnp_lean_complete`, `pcnp_lean_simplified`, `delivery_two_halves` | StuckAtDelivery/Complete/Simplified/HybridStop | C (machine M extracted from proof) + B (delivery part) | clean core = `forced_8_2_syn`/`forced_8_3_syn`; originals kept unchanged (statements reviewed) |
| `step221_*`, `collision_221`, `steps221_one_M` | Steps221.lean | C: subject is the machine obtained by soundness | clean counterparts on step t: `formula_step_t_is_target`, `step_t_*` (StepT.lean) |
| `sec22x_*`, `propA_on_delivered`, `propC_reading`, `propE_execute` | Steps222.lean | C (same extraction); the numeric content is clean as `propA_compression`, `stmtF_task_holds` | kept |
| `five_rings_on_delivered`, `reasoning1..6`, `sec24_order` | Steps24R.lean | C (same) | kept |
| `formula_step_t_is_goal` (checks only) | checks/formula_step_t_goal | parts (1)(2) clean, part (3) C | `formula_step_t_is_goal_syn` = (1)+(2), in build, clean |
| `bounce_8_2_of_not_clay`, `bounce_8_3_of_clay`, `bounce_8_2_or_8_3`, `bridge_8_2_or_8_3`, `core_iff(_SAT)`, `bounce_8_x_iff_(not_)clay_imp` | BounceAttempt/Forcing | C: they split cases on the meta truth of ClayPVersusNP obtained via the model | kept as checks; route A does not use them |
No original statement was changed or removed. The build is green.
The route-A chain (DeliveryProof, BounceSymbols, MutualLock, StepT, CutFreeConsistency, StuckSyntactic) is model-free theorem by theorem.

## (a) ≠ end on its own: unchanged
`consistent_of_bounce_8_3` goes Bounce_8_3 → Con(ZFC), the converse direction. It does not close Bounce_8_3_Con.
The stop is still verbatim checks/ne_end_v1.out: `hCon, p, hp, Γ, s, hψ, hs : StepOf s.all p.derivation, hJ, hMat, hTgt ⊢ False`.
