/- draft (not in build). Step 2, requirement reading only: “目标成立” = every n fits under U
   (stmtF_task_holds (i) / propA_compression (ii)) + the clock (target_requirement_holds); stay at the posed formula ∼T. -/
import PCNPStep2.StepT
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

theorem completed_ne_negates_own_precondition_req (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏
        toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))))⦄)
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  -- the judged formula is literally ∼T, T the posed target formula
  have hContain :
      (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
          SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) =
        ∼(Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
          SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) := by simp
  -- T as posed: its clauses (delivered_content)
  have hPosed := delivered_content
  -- “目标成立”: the requirement every n fits under U, and the clock clause at t = U
  have hFits : ∀ k, ∀ x W : ℕ, ∃ r : ℚ, 0 < r ∧ r * (W : ℚ) ≤ (polyBound x k : ℚ) :=
    fun k => (stmtF_task_holds k).1
  have hPropA := propA_compression
  have hReq := target_requirement_holds
  trace_state
  sorry
end PCNPStep2
