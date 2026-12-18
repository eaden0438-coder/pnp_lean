/- draft (not in build): hand-overs read off the completed steps themselves.
   ≠: a completed final judgement would have to hand over 'reading exceeded U' at a written-out n, i.e. its premise
   formula would be ∼T at a closed term (not a variable). hybrid_ne_judgement_at_variable: it is at the free variable.
   =: a completed delivery would have to hand over the final T_M, i.e. its delivered term would be the final written-out
   count; m3_no_last_delivery: with k fixed none covers every n. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

local notation "𝐓" => (Rewriting.emb (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1)) : Semiproposition ℒₒᵣ 1)

/-- clash (≠): the free-variable instance of ∼T is not its instance at a term that is not a variable. -/
theorem ne_clash (t : SyntacticTerm ℒₒᵣ) (ht : ∀ m, t ≠ &m) : Rewriting.free 𝐓 ≠ 𝐓/[t] := by
  intro h
  trace_state
  sorry

/-- ≠ end: the completed judgement must hand over the exceeded reading at a written-out n. -/
theorem steps_ne_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  intro hNe
  obtain ⟨p, hp⟩ := clay_exists_cutFree_proof hNe
  -- hand-over: the ≠ judgement step is at a closed term (a written-out n), as a step of p
  have hHand : ∃ (Γ : LK.Sequent ℒₒᵣ) (t : SyntacticTerm ℒₒᵣ) (_ : ∀ m, t ≠ &m)
      (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free 𝐓⦄), Rewriting.free 𝐓 = 𝐓/[t] ∧ StepOf (LK.Derivation.all s) p.derivation := by
    trace_state
    sorry
  obtain ⟨Γ, t, ht, s, heq, -⟩ := hHand
  exact ne_clash t ht heq

/-- = end: the completed delivery must hand over the final T_M: a k ≥ 1 and a written-out count T covering every n. -/
theorem steps_eq_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) := by
  intro hEq
  obtain ⟨p, hp⟩ := clay_exists_cutFree_proof hEq
  obtain ⟨Γ, ψ, t, d, hψ, hs⟩ := clay_delivery_8_2 hCon p hp
  have hFinal : ∃ k e T : ℕ, 1 ≤ k ∧ ∀ x, polyBound x k ≤ T := by
    trace_state
    sorry
  obtain ⟨k, e, T, hk, hT⟩ := hFinal
  obtain ⟨x, hx⟩ := (step_t_not_written_out k e).2.2 hk T
  exact absurd (hT x) (Nat.not_le.mpr hx)
end PCNPStep2
