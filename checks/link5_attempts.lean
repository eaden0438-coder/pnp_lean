/- distinct encodings of link 5 (not in build). -/
import PCNPStep2.CompleteLayered
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

-- A1: compose everything, let automation search.
theorem a1 (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  have L1 := layer1_rules hCon
  have h4 := link4_judged_is_negT hψ
  have hsCF := isCutFree_of_stepOf hSub hp
  subst h4
  simp_all
  trace_state
  sorry

-- A2: frame contradiction route — need 𝗭𝗙𝗖 ⊢ φ_Clay from layer 1 (= endpoint).
theorem a2 (hCon : Entailment.Consistent 𝗭𝗙𝗖) (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) : False := by
  apply rule_frame hCon
  refine ⟨?_, ⟨p⟩⟩
  trace_state
  sorry

-- A3: the premise of s: from s, 𝗭𝗙𝗖-axioms ⊢ ∼T(&0); try to obtain a derivation of T(&0) from layer 1.
theorem a3 (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  have h4 := link4_judged_is_negT hψ
  subst h4
  -- needed: a derivation ⊢ᴸᴷ¹ Γ' + ⦃T(&0)⦄ with Γ' from 𝗭𝗙𝗖, to cut against s
  have hT : ∃ Δ : LK.Sequent ℒₛₑₜ, Nonempty (⊢ᴸᴷ¹ Δ + ⦃Rewriting.free (Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) : SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)⦄) := by
    trace_state
    sorry
  sorry
end PCNPStep2
