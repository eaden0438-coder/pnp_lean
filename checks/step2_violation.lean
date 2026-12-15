/- Draft (not in build). Step 2 of the nested reductio: a completed ≠ judgement would require a clause violation.
-/
import PCNPStep2.StepT
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2
open Semiformula

/-- Step 2: a completed ≠ judgement s requires that the formula's clock requirement (the rules' target written into
  the formula) be violated somewhere. -/
theorem completed_ne_requires_violation (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏
        toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))))⦄)
    (hSub : StepOf (LK.Derivation.all s) p.derivation) :
    ∃ k x, ¬ ∃ t, t = polyBound x k ∧ polyBoundGraph.Evalb (t :> ![x, k]) := by
  -- the judged formula is syntactically ∼(the rules' target formula) (judged_content / endpoint_8_3_is_step_t)
  obtain ⟨hJ, hMat, hTgt⟩ := endpoint_8_3_is_step_t
  have hUnf := judged_negation_unfolded
  have hLand := judged_negation_lands
  trace_state
  sorry

/-- the judged formula of s contains the target formula T (it is ∼T), so it presupposes T as posed;
  the proved target (formula_step_t_is_target, target_requirement_holds) is T's content; completing s negates its own precondition.
-/
theorem completed_ne_negates_own_precondition (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏
        toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))))⦄)
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  -- containment: the judged formula is literally ∼T with T the rules' target formula (as posed)
  have hContain :
      (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
          SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) =
        ∼(Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
          SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) := by simp
  -- T's content, proved inside the frame
  have hTarget := formula_step_t_is_target
  have hReq := target_requirement_holds
  have hUnf := judged_negation_unfolded
  trace_state
  sorry

/-- Steps 1–4 assembled: with step 2, the reductio closes on target_requirement_holds. -/
theorem Bounce_8_3_Con_of_step2 (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 := by
  intro p hp Γ ψ s hψ hSub
  have hψeq : ψ = Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) := by
    rw [emb_neg_φ_Clay_eq] at hψ; simpa using hψ
  subst hψeq
  obtain ⟨k, x, hv⟩ := completed_ne_requires_violation hCon p hp Γ s hSub
  exact hv (target_requirement_holds k x)
end PCNPStep2
