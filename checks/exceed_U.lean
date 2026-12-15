/- draft (not in build). Occurrence-level form of and paper Prop H (L629–637), 8.3 (L827):
   往 P≠NP 走要的是最后判定…要求能把“超出 U”写成已经走出来的一步。上面这一截走不出来。
   Target: under hCon only, the all-step s (the final judgement) is not a completed step of any cut-free ∼φ_Clay derivation. -/
import PCNPStep2.StepT
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

/-- / Prop H in derivation form: the judgement step, whose premise is our formula negated at the free machine
  (∼isNat(&0) ⋎ ∼∃k∀x∃t σ_SAT_matrix), does not occur as a completed step. -/
theorem exceed_U_not_completed (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏
            toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))))⦄),
        ¬ StepOf (LK.Derivation.all s) p.derivation := by
  intro p hp Γ s hs
  -- (1): the premise is ∼(our formula); our formula's matrix is step t = U
  --     with 3-SAT done within that same t, violating no clause (formula_step_t_is_target, endpoint_8_3_is_step_t).
  obtain ⟨hJ, hMat, hTgt⟩ := endpoint_8_3_is_step_t
  -- (2) /Prop H: 公式把“一旦超出”写死为仍要求不超过 U: for every e, k, x the only t of the matrix is U,
  -- with positive residual under the fixed k (step_t_not_written_out); / is the requirement
  --     (premise hw of written_out_t_internal), not a completed value.
  have hH := step_t_not_written_out
  -- (3) what an occurrence of s carries: s is a cut-free sub-derivation of p (StepOf), its conclusion has the judged formula.
  have hsub : LK.Derivation.IsCutFree (LK.Derivation.all s) := isCutFree_of_stepOf hs hp
  trace_state
  sorry

end PCNPStep2
