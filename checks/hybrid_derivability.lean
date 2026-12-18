/- draft (not in build): the hybrid clause stated at the level of 𝗣𝗔 derivations, not Nat facts.
   Hybrid clause, derivation form: in a cut-free 𝗣𝗔 proof of ∼σ_SAT, the ≠ judgement is an all step made at the
   free variable &0 (the n that ranges over everything), judging ∼T; it is never a step at a written-out n where
   the bound is exceeded. A forced timeout would be a 𝗣𝗔 derivation, at some written-out x and k, of the clock clause
   failing. 𝗣𝗔 = my encoding of the math base rules. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-- Hybrid clause (≠ side), derivation form: every cut-free proof of ∼σ_SAT has its ≠ judgement as an all step at
  the free variable, judging ∼T (clay_delivery_8_3 + clay_link4). -/
theorem hybrid_ne_judgement_at_variable (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free
        (Rewriting.emb (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1)) : Semiproposition ℒₒᵣ 1)⦄),
      StepOf (LK.Derivation.all s) p.derivation := by
  obtain ⟨Γ, ψ, s, hψ, hs⟩ := clay_delivery_8_3 hCon p hp
  have h4 := clay_link4 hψ
  subst h4
  exact ⟨Γ, s, hs⟩

/-- Hybrid clause (= side), derivation form: every cut-free proof of σ_SAT delivers through an exs step whose
  witness is a variable, not a written-out code (setTerm_is_fvar analogue for ℒₒᵣ is not available: ℒₒᵣ has
  function symbols, so only the exs step itself is recorded). -/
theorem hybrid_eq_delivery_step (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof σ_SAT) (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (ψ : Semiproposition ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      ∃¹ ψ = Rewriting.emb σ_SAT ∧ StepOf (LK.Derivation.exs d) p.derivation :=
  clay_delivery_8_2 hCon p hp

/-- ≠ end, contradiction route: a ≠ proof would need a forced timeout, i.e. a 𝗣𝗔 derivation, at some written-out
  x, k, of the clock clause failing; the hybrid has no such derivation. -/
theorem hybrid_ne_end_deriv (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  intro hNe
  obtain ⟨p, hp⟩ := clay_exists_cutFree_proof hNe
  obtain ⟨Γ, s, hs⟩ := hybrid_ne_judgement_at_variable hCon p hp
  -- step A ("≠ needs the forced timeout"): from the judgement at the variable to a forced timeout at numerals
  have hForced : ∃ x k : ℕ, 𝗣𝗔 ⊢ ∼(∃¹ (polyBoundGraph /[#0, ‘↑x’, ‘↑k’]) : ArithmeticSentence) := by
    trace_state
    sorry
  -- step B ("the hybrid has no forced timeout"): no 𝗣𝗔 derivation of the clock failing at numerals
  obtain ⟨x, k, hxk⟩ := hForced
  trace_state
  sorry

/-- = end, contradiction route: an = proof would need the final delivery (a written-out count covering every n). -/
theorem hybrid_eq_end_deriv (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) := by
  intro hEq
  obtain ⟨p, hp⟩ := clay_exists_cutFree_proof hEq
  obtain ⟨Γ, ψ, t, d, hψ, hs⟩ := hybrid_eq_delivery_step hCon p hp
  trace_state
  sorry
end PCNPStep2

#print axioms PCNPStep2.hybrid_ne_judgement_at_variable
#print axioms PCNPStep2.hybrid_eq_delivery_step
