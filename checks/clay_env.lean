/- draft (not in build): link 5 / = end / Core in the Clay environment (𝗣𝗔 + 1.1–1.3 inside σ_SAT_matrix; T posed target). -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

-- link 5 (≠ end, nested): frame hCon on the Clay environment; sub-assumption: s completed judging ∼T
theorem link5_clay (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  have hT := clay_target_is_sigma          -- layer 1: σ_SAT = ∃e T(e), T posed
  have hM := clay_target_matrix            -- layer 1: T's matrix = step t = U against SAT
  have h4 := clay_link4 hψ                 -- layer 3: s judges ∼T
  have hsCF := clay_step_cutFree p hp s hSub
  have hNoEq : ¬ 𝗣𝗔 ⊢ σ_SAT := clay_eq_blocked_of_ne_end hCon ⟨p⟩
  trace_state
  sorry

-- = end (nested): s completed is the exs delivery of T at a term
theorem link5_clay_eq (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof σ_SAT) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄)
    (hψ : ∃¹ ψ = Rewriting.emb σ_SAT)
    (hSub : StepOf (LK.Derivation.exs d) p.derivation) : False := by
  have hM := clay_target_matrix
  have hNoNe : ¬ 𝗣𝗔 ⊢ ∼σ_SAT := clay_ne_blocked_of_eq_end hCon ⟨p⟩
  trace_state
  sorry

-- Core in the Clay environment, from the two links
theorem clay_core (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) ∧ ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := clay_exists_cutFree_proof h
    obtain ⟨Γ, ψ, t, d, hψ, hs⟩ := clay_delivery_8_2 hCon p hp
    exact link5_clay_eq hCon p hp Γ ψ t d hψ hs
  · intro h
    obtain ⟨p, hp⟩ := clay_exists_cutFree_proof h
    obtain ⟨Γ, ψ, s, hψ, hs⟩ := clay_delivery_8_3 hCon p hp
    exact link5_clay hCon p hp Γ ψ s hψ hs
end PCNPStep2
