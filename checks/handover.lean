/- draft (not in build): the "needs" rewritten as what a completed task step must hand over (paper 8.2/8.3,
   命题 I and F), refuted by the hybrid facts of checks/three_models.lean (restated here). -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-- ≠ hand-over (8.3, 命题 I): 'the reading exceeded U' at the task step for this k — some reading amount j that
  has reached U still leaves reading to do (the residual U − j is still positive at j = U or beyond). -/
theorem handover_ne_refuted (k : ℕ) :
    ¬ ∃ x j : ℕ, polyBound x k ≤ j ∧ 0 < polyBound x k - j ∧ j ≤ polyBound x k := by
  rintro ⟨x, j, h1, h2, -⟩
  omega

/-- = hand-over (8.2, 命题 F): the final T_M for this k — one written-out count covering the task step at every n. -/
theorem handover_eq_refuted (k e : ℕ) (hk : 1 ≤ k) : ¬ ∃ T : ℕ, ∀ x, polyBound x k ≤ T := by
  rintro ⟨T, hT⟩
  obtain ⟨x, hx⟩ := (step_t_not_written_out k e).2.2 hk T
  exact absurd (hT x) (Nat.not_le.mpr hx)

/-- ≠ end, contradiction route: a completed ≠ judgement must hand over the exceeded reading. -/
theorem handover_ne_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  intro hNe
  have hHand : ∃ k x j : ℕ, polyBound x k ≤ j ∧ 0 < polyBound x k - j ∧ j ≤ polyBound x k := by
    trace_state
    sorry
  obtain ⟨k, x, j, h⟩ := hHand
  exact handover_ne_refuted k ⟨x, j, h⟩

/-- = end, contradiction route: a completed = delivery must hand over the final T_M (k ≥ 1). -/
theorem handover_eq_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) := by
  intro hEq
  have hHand : ∃ k e : ℕ, 1 ≤ k ∧ ∃ T : ℕ, ∀ x, polyBound x k ≤ T := by
    trace_state
    sorry
  obtain ⟨k, e, hk, hT⟩ := hHand
  exact handover_eq_refuted k e hk hT

theorem handover_core (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) ∧ ¬ (𝗣𝗔 ⊢ ∼σ_SAT) :=
  ⟨handover_eq_end hCon, handover_ne_end hCon⟩
end PCNPStep2

#print axioms PCNPStep2.handover_ne_refuted
#print axioms PCNPStep2.handover_eq_refuted
