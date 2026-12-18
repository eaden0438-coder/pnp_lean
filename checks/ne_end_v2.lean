/- draft (not in build): ≠ end, assembly from the model-free lemmas only. -/
import PCNPStep2.MutualLock
import PCNPStep2.StepT
import PCNPStep2.CutFreeConsistency
import PCNPStep2.StuckSyntactic
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

theorem Bounce_8_3_Con_ne_end (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 := by
  intro p hp Γ ψ s hψ hs
  have hψeq : ψ = Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) := by
    rw [emb_neg_φ_Clay_eq] at hψ; simpa using hψ
  subst hψeq
  -- the ≠ end is derived: 𝗭𝗙𝗖 ⊢ ∼φ_Clay (this p)
  have hNe : 𝗭𝗙𝗖 ⊢ ∼φ_Clay := ⟨p⟩
  -- forced_8_3_syn: the judgement step and its literal content (same shape as s, hs)
  obtain ⟨q, hq, Γ', s', hs', hJ'⟩ := forced_8_3_syn hCon hNe
  -- endpoint_8_3_is_step_t / formula_step_t_is_target: the inner clause is step t = target
  obtain ⟨hJ, hMat, hTgt⟩ := endpoint_8_3_is_step_t
  -- formula_step_t_is_goal_syn: the target every shortcut must complete (Prop A/A′/B, all k)
  have hGoal := fun k => propA_compression k
  -- step_t_not_written_out / written_out_t_internal: value-level, for every e k
  have hNW := step_t_not_written_out
  have hWO := written_out_t_internal
  -- MutualLock: from the ≠ end, the = end is bounced (Bounce_8_2), and both ends are not derivable together
  have h82 : Bounce_8_2 := bounce_8_2_of_ne_end_Con hCon hNe
  have hNotEq : ¬ 𝗭𝗙𝗖 ⊢ φ_Clay := fun h => not_both_ends_Con hCon ⟨h, hNe⟩
  -- CutFreeConsistency: Bounce_8_2 ⇒ Con 𝗭𝗙𝗖 (already a premise; adds nothing new)
  have hC2 := consistent_of_bounce_8_2 h82
  trace_state
  sorry

end PCNPStep2
