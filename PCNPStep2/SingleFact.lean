import PCNPStep2.BounceSymbols
import PCNPStep2.BounceAttempt

/-!
  Single-fact formulation shared by both ends. States directly on the unfolded clauses of φ_Clay
  the single syntactic fact that closes both 8.2 and 8.3 simultaneously, and proves its equivalence
  with P_C_NP_Core (via bounce_8_2/8_3_iff_symbols and core_iff_bounces). No extra defs/premises/axioms/models.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

theorem single_fact_iff_core (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ((∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
        ∀ (Γ : LK.Sequent ℒₛₑₜ) (t : SyntacticTerm ℒₛₑₜ)
          (s : ⊢ᴸᴷ¹ Γ + ⦃(Rewriting.emb (isNatOp.operator ![#0] ⋏
              toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)))/[t]⦄),
          ¬ StepOf (LK.Derivation.exs s) p.derivation) ∧
     (∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →
        ∀ (Γ : LK.Sequent ℒₛₑₜ)
          (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏
              toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))))⦄),
          ¬ StepOf (LK.Derivation.all s) p.derivation)) ↔ P_C_NP_Core := by
  rw [core_iff_bounces hCon, bounce_8_2_iff_symbols, bounce_8_3_iff_symbols]

end PCNPStep2

#print axioms PCNPStep2.single_fact_iff_core
