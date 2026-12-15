/- draft (not in build). Reductio on the ≠ judgement step s.
-/
import PCNPStep2.StepT
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2
open Semiformula

theorem Bounce_8_3_Con_reductio (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 := by
  intro p hp Γ ψ s hψ hs
  -- reductio hypothesis: the judgement step s is completed in p (hs)
  have hψeq : ψ = Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) := by
    rw [emb_neg_φ_Clay_eq] at hψ; simpa using hψ
  subst hψeq
  -- what s judges (hJ, hMat) and the target under the Clay clauses (hTgt, hRead)
  obtain ⟨hJ, hMat, hTgt⟩ := endpoint_8_3_is_step_t
  have hRead := target_reads
  have hsub := isCutFree_of_stepOf hs hp
  --the proved target theorems, instantiated directly (not as hypotheses)
  have hTarget := formula_step_t_is_target          -- 3901571
  have hGoal2 := propA_compression                  -- formula_step_t_is_goal_syn part 2
  have hGoal1 := delivered_content                  -- formula_step_t_is_goal_syn part 1
  have hNW := step_t_not_written_out
  trace_state
  sorry
end PCNPStep2
