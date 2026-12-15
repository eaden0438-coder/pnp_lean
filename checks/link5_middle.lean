/- draft (not in build): only the middle implication, then the discharge.
   
   Middle: under the nested sub-assumption that T is denied as the thing judged (s's formula is ∼T),
   the point "the target is not satisfied" (the all step concluding ∀∼T = ∼σ_SAT) is not reached:
   all s is not a completed step of p. Premises it may use: the target is posed and aimed toward P=NP
   (clay_target_is_sigma), the judged formula is ∼T (clay_link4), T stands (link6_target_stands). -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

theorem link5_middle_step (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT))
    (hDenied : ψ = Rewriting.emb (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1))) :
    ¬ StepOf (LK.Derivation.all s) p.derivation := by
  have hPosed := clay_target_is_sigma      -- the target is posed, aimed toward P=NP
  have hStands := link6_target_stands      -- T stands as the posed target
  intro hSub
  -- what "all s" is, as an LK step: from s : ⊢ Γ⁺, ∼T(&0) to ⊢ Γ, ∀∼T
  subst hDenied
  trace_state
  sorry

-- discharge (sorry-free given the middle)
theorem link5_middle (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False :=
  link5_middle_step hCon p hp Γ ψ s hψ (clay_link4 hψ) hSub
end PCNPStep2
