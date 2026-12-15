/- draft (not in build). Nested reductio,:

-/
import PCNPStep2.StepT
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2
open Semiformula

theorem Bounce_8_3_Con_nested
    -- 1. outer frame: all Clay rules legal (opened at the start)
    (h13 : ∀ t x k, polyBoundGraph.Evalb (t :> ![x, k]) ↔ t = polyBoundChar (List.Vector.ofFn ![x, k]))
    (h12 : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (w : List Bool) (t : ℕ),
      acceptsWithin (Encodable.encode d) (Encodable.encode w) t ↔
        Turing.MultiTapeTM.Universal.universal (d, w.map Turing.MultiTapeTM.Universal.eBit, t) =
          ([Turing.MultiTapeTM.Universal.eBit true], true))
    (h11 : ∀ (M : Env.TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (Env.run M w m).IsHalting),
      Env.run M w (m + 1) = Env.step M (Env.run M w m) h)
    (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 := by
  intro p hp Γ ψ s hψ
  -- 2. nested sub-assumption inside the frame: the ≠ judgement step s is completed
  intro hSub
  have hψeq : ψ = Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) := by
    rw [emb_neg_φ_Clay_eq] at hψ; simpa using hψ
  subst hψeq
  -- what s judges: the negation of our formula's inner part, at the free machine &0 (endpoint_8_3_is_step_t)
  obtain ⟨hJ, hMat, -⟩ := endpoint_8_3_is_step_t
  -- 3. the proved target inside the frame, instantiated directly
  have hTarget := formula_step_t_is_target         -- 3901571
  have hGoal1 := delivered_content                 -- formula_step_t_is_goal_syn part 1
  have hGoal2 := propA_compression                 -- formula_step_t_is_goal_syn part 2
  have hRead := target_reads
  -- at the level of the judged formula (no ∃k for a given e): the requirement clause holds everywhere
  have hReq := target_requirement_holds
  -- what the negation judged by s lands on, under the Clay clauses
  have hLand := judged_negation_lands
  --unfold the acceptance clause through 1.2 (h12 = acceptsWithin_encode): the run inside is exactly U steps
  have hUnf := judged_negation_unfolded
  -- contradiction should land on hTarget; 4. discharge hSub
  trace_state
  sorry
end PCNPStep2
