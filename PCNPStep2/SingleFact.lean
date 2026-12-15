import PCNPStep2.BounceSymbols
import PCNPStep2.BounceAttempt

/-!
   两端用同一条事实。这里只把“能同时关掉 8.2、8.3 两个 ⊢ False 的那一条事实”
  在 φ_Clay 展开后的子句上原样写出，并证明它与 P_C_NP_Core 等价（经 bounce_8_2/8_3_iff_symbols、
  core_iff_bounces）。不加定义、前提、公理；不用可靠性；不取机器。这条事实本身还没有证明。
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
