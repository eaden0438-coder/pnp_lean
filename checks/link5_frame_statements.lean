/- new STATEMENT shapes for step 5, not in build.
   Each Ck is the 'nowhere to derive in' lemma stated differently; each dk discharges it to Bounce_8_3
   with layer-1 theorems and is sorry-free given Ck. Only Ck itself stops. -/
import PCNPStep2.CompleteLayered
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

/-- T 本身（第 2/3 环的 T）。只是缩写本文件里的表达式，不进 build。 -/
local notation "𝐓" => (Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
    SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)

-- C1 (+ 唯一目标): under the completed ≠ step, φ_Clay is no longer ∃¹T,
--    i.e. the problem's target is gone.
theorem C1 (hCon : Entailment.Consistent 𝗭𝗙𝗖) (p : 𝗭𝗙𝗖.Proof (∼φ_Clay))
    (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
    (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄) (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) :
    Rewriting.emb φ_Clay ≠ (∃¹ 𝐓 : Proposition ℒₛₑₜ) := by
  have h4 := link4_judged_is_negT hψ
  trace_state
  sorry
theorem d1 (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 :=
  fun p hp Γ ψ s hψ hSub => C1 hCon p hp Γ ψ s hψ hSub rule_target_is_rules_target

-- C2 (the environment s stands in is not the Clay frame:
--    some side formula of s is neither ∼φ_Clay nor a negated 𝗭𝗙𝗖 axiom (p's own end-sequent).
theorem C2 (hCon : Entailment.Consistent 𝗭𝗙𝗖) (p : 𝗭𝗙𝗖.Proof (∼φ_Clay))
    (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
    (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄) (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) :
    ∃ χ ∈ Γ, χ ≠ Rewriting.emb (∼φ_Clay) ∧ ∀ A ∈ 𝗭𝗙𝗖, χ ≠ ∼(Rewriting.emb A) := by
  have h4 := link4_judged_is_negT hψ
  trace_state
  sorry

-- C3 (the judged ∼T presupposes T posed as the
--    frame's target; under hSub that posed target (link6_target_stands, first clause) is absent.
theorem C3 (hCon : Entailment.Consistent 𝗭𝗙𝗖) (p : 𝗭𝗙𝗖.Proof (∼φ_Clay))
    (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
    (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄) (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) :
    ¬ (∀ u : SyntacticTerm ℒₛₑₜ, 𝐓/[u] =
        (Rewriting.emb (isNatOp.operator ![#0] : SetTheorySemiformula Empty 1) :
          Semiproposition ℒₛₑₜ 1)/[u] ⋏
        (Rewriting.emb ((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
            ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1) :
          Semiproposition ℒₛₑₜ 1)/[u]) := by
  have h4 := link4_judged_is_negT hψ
  trace_state
  sorry
theorem d3 (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 :=
  fun p hp Γ ψ s hψ hSub => C3 hCon p hp Γ ψ s hψ hSub rule_target_stands.1

-- C4:
--    the completed ≠ step needs a premise outside the Clay rules: some axiom p uses is not a 𝗭𝗙𝗖 axiom.
theorem C4 (hCon : Entailment.Consistent 𝗭𝗙𝗖) (p : 𝗭𝗙𝗖.Proof (∼φ_Clay))
    (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
    (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄) (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) :
    ¬ (∀ A ∈ p.axioms, A ∈ 𝗭𝗙𝗖) := by
  have h4 := link4_judged_is_negT hψ
  trace_state
  sorry

end PCNPStep2
