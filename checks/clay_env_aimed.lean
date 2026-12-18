/- draft (not in build): the Clay environment as rules + its own target, with no new def:
   the environment is the pair (rules, target) = (𝗣𝗔, σ_SAT) — 𝗣𝗔 is my encoding of "math base rules",
   1.1–1.3 sit in σ_SAT_matrix — and its target is T by the proved clay_target_is_sigma (a theorem,
   not a hypothesis). s stands in this environment: its sequent is built from the environment's rules.
   Step 5: s completed judges ∼T ⇒ the environment's target is gone ⇒ False. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

theorem link5_aimed (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  -- the environment: rules + its own target (a pair of existing objects, not a def)
  let env : Theory ℒₒᵣ × Sentence ℒₒᵣ := (𝗣𝗔, σ_SAT)
  -- layer 1: the environment's target IS T (proved)
  have hAim : env.2 = ∃¹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) := clay_target_is_sigma
  -- s stands in the environment: p's axioms are the environment's rules
  have hRules : ∀ A ∈ p.axioms, A ∈ env.1 := p.axioms_mem
  -- layer 3: s judges ∼T
  have h4 := clay_link4 hψ
  -- "the environment no longer has a target": needed as  env.2 ≠ ∃¹ T  (or: env has no second component)
  trace_state
  sorry
end PCNPStep2
