/- draft (not in build). / read off existing syntax:
   the premise of the all-step s carries ∼∃k∀x∃t σ_SAT_matrix at the free machine variable; in ℒₛₑₜ every term is a
   free variable (setTerm_is_fvar), so no step above s ever has a written-out number for k, x or t — every
   witness for the inner quantifiers is a variable &n (exs_witness_is_variable), and the clause content at it is
   fixed only by h13/h12/h11 through σ_SAT_matrix (formula_step_t_is_target). -/
import PCNPStep2.StepT
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

theorem requirement_not_completed
    (h13 : ∀ t x k, polyBoundGraph.Evalb (t :> ![x, k]) ↔ t = polyBoundChar (List.Vector.ofFn ![x, k]))
    (h12 : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (w : List Bool) (t : ℕ),
      acceptsWithin (Encodable.encode d) (Encodable.encode w) t ↔
        Turing.MultiTapeTM.Universal.universal (d, w.map Turing.MultiTapeTM.Universal.eBit, t) =
          ([Turing.MultiTapeTM.Universal.eBit true], true))
    (h11 : ∀ (M : Env.TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (Env.run M w m).IsHalting),
      Env.run M w (m + 1) = Env.step M (Env.run M w m) h)
    (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏
            toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))))⦄),
        ¬ StepOf (LK.Derivation.all s) p.derivation := by
  intro p hp Γ s hs
  obtain ⟨hJ, hMat, hTgt⟩ := endpoint_8_3_is_step_t
  have hH := step_t_not_written_out
  have hsub : LK.Derivation.IsCutFree (LK.Derivation.all s) := isCutFree_of_stepOf hs hp
  -- syntax: every term that any step above s can carry is a variable &n (no written-out value of t, k or x)
  have hVar : ∀ t : SyntacticTerm ℒₛₑₜ, ∃ n : ℕ, t = &n := setTerm_is_fvar
  trace_state
  sorry

end PCNPStep2
