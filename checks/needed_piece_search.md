# for C1–C4, the piece each final goal needs, and whether the repo already proves it

Searched: PCNPStep2/, PCNPBridge/, checks/, attic/, archive-detours/ for theorems on the all step, StepOf,
cut-free proofs of ∼φ_Clay, judged_content, delivery_ne_is_judgement, forced_8_3(_syn),
judgement_step_of_inconsistent, consistent_of_bounce_8_3, and every theorem whose conclusion is Bounce_8_3 or Bridge_8_3.

## Theorems in the repo that conclude Bounce_8_3 / Bridge_8_3 (= ¬ 𝗭𝗙𝗖 ⊢ ∼φ_Clay)
| name | file | premise it needs | usable here? |
|---|---|---|---|
| bounce_8_3_of_bridge | BounceAttempt.lean | Bridge_8_3 | it is the goal |
| bounce_8_3_iff_bridge (hCon) | BounceAttempt.lean | – (iff) | iff with Bounce: excluded as a closing step |
| bounce_8_3_of_eq_end_Con | MutualLock.lean | 𝗭𝗙𝗖 ⊢ φ_Clay | = endpoint: excluded |
| bounce_8_3_of_clay | BounceAttempt.lean | Millennium.ClayPVersusNP, via delivery_ne_is_judgement (models_of_provable Universe) | soundness/Universe: excluded |
| bounce_8_3_iff_not_clay_imp | BounceAttempt.lean | iff, via delivery_ne_is_judgement | soundness + iff: excluded |
| bounce_8_2_or_8_3 | BounceAttempt.lean | case split on ClayPVersusNP + soundness | excluded |

## Theorems about the all step / cut-free ∼φ_Clay proofs (none concludes ¬StepOf or Bridge_8_3)
judged_content, link4_judged_is_negT, endpoint_8_3_is_step_t, judged_negation_lands/unfolded (content of what s judges);
delivery_8_3 (hCon: such an s exists in every cut-free proof); judgement_step_of_inconsistent (such an s exists if 𝗭𝗙𝗖 inconsistent);
isCutFree_of_stepOf (s is cut-free); forced_8_3_syn (hCon, 𝗭𝗙𝗖 ⊢ ∼φ_Clay ⇒ Delivery_8_3 ∧ judged content); consistent_of_bounce_8_3 (Bounce ⇒ Con, opposite direction).

## Per C-shape
| shape | what the final goal needs | proved in repo? |
|---|---|---|
| C1 | Rewriting.emb φ_Clay ≠ ∃¹T | repo proves the opposite (link3 / emb_φ_Clay_eq) |
| C2 | a side formula of s outside {∼φ_Clay} ∪ ∼𝗭𝗙𝗖 | no lemma about Γ of s beyond its shape; delivery_8_3 / judgement_step_of_inconsistent only give existence |
| C3 | ¬ (T/[u] splits as link2) | repo proves the opposite (link6_target_stands.1) |
| C4 | ¬ ∀ A ∈ p.axioms, A ∈ 𝗭𝗙𝗖 | repo has the opposite as a field (p.axioms_mem) |

Outcome: no theorem in the repo, under any name or in any layer, gives the missing piece in a form allowed by the constraints.
