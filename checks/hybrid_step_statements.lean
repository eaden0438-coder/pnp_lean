/- draft (not in build): statements in wording, beside the clay_core endpoints.
   The Clay rule environment is a hybrid: mathematical base rules with a physical limit.
   Completing the derivation is itself under 1.1–1.3. The ≠ all step at the free variable is a finished step,
   but not a last completion of the ≠ judgement (no last n; reading time still compressed). The = exs step is a
   finished step, but not a last delivery of T_M (命题 F / 8.2: no last completion of the task).

   How these differ from the endpoints  ¬(𝗣𝗔 ⊢ σ_SAT) / ¬(𝗣𝗔 ⊢ ∼σ_SAT)  (clay_core, checks/clay_env.lean):
   * they are stated *for every* cut-free proof p, i.e. under p; they do not say p does not exist;
   * "not a last completion / not a last delivery" is carried by the conjoined ℕ facts (no last n, residual reading
     nonzero and under the same U, no written-out count covering every n) standing next to the step fact.
     Lean does not make the step *depend* on those facts; the conjunction records both, side by side.
   So they are proved, and they are not the endpoints. 𝗣𝗔 = my encoding of the math base rules. No new def. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-- ≠ side: every cut-free proof of ∼σ_SAT has its ≠ judgement as an all step at the free variable, judging ∼T
  (a finished step), and with every fixed k ≥ 1 there is no last n and the remaining reading is nonzero and under
  the same U (not a last completion). -/
theorem hybrid_ne_step_not_last (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) :
    (∃ (Γ : LK.Sequent ℒₒᵣ) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free
        (Rewriting.emb (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1)) : Semiproposition ℒₒᵣ 1)⦄),
      StepOf (LK.Derivation.all s) p.derivation) ∧
    (∀ k e : ℕ, 1 ≤ k → ∀ T : ℕ, ∃ x, T < polyBound x k) ∧
    (∀ k x j : ℕ, j < polyBound x k →
      0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k) := by
  obtain ⟨Γ, ψ, s, hψ, hs⟩ := clay_delivery_8_3 hCon p hp
  have h4 := clay_link4 hψ
  subst h4
  refine ⟨⟨Γ, s, hs⟩, fun k e hk => (step_t_not_written_out k e).2.2 hk, fun k x j hj => ?_⟩
  have := (step_t_not_written_out k 0).2.1 x j hj
  exact ⟨this.1, this.2.1⟩

/-- = side: every cut-free proof of σ_SAT delivers through an exs step (a finished step), and with every fixed
  k ≥ 1 no written-out count covers every n (not a last delivery of T_M). -/
theorem hybrid_eq_step_not_last (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof σ_SAT) (hp : LK.Derivation.IsCutFree p.derivation) :
    (∃ (Γ : LK.Sequent ℒₒᵣ) (ψ : Semiproposition ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      ∃¹ ψ = Rewriting.emb σ_SAT ∧ StepOf (LK.Derivation.exs d) p.derivation) ∧
    (∀ k e : ℕ, 1 ≤ k → ¬ ∃ T : ℕ, ∀ x, polyBound x k ≤ T) := by
  refine ⟨clay_delivery_8_2 hCon p hp, fun k e hk => ?_⟩
  rintro ⟨T, hT⟩
  obtain ⟨x, hx⟩ := (step_t_not_written_out k e).2.2 hk T
  exact absurd (hT x) (Nat.not_le.mpr hx)

end PCNPStep2

#print axioms PCNPStep2.hybrid_ne_step_not_last
#print axioms PCNPStep2.hybrid_eq_step_not_last
