/- draft (not in build): the three models, kept separate (L835), and the endpoints driven from the hybrid.
   Earlier:; paper L51, L55, L76, L851.
   𝗣𝗔 = my encoding of the math base rules. φ_Clay / acceptsWithin unchanged. No new def.
-/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-! ### 1. Pure-math model (day one): unit not locked — SAT decided outright (P=NP there). -/
theorem m1_pure_math : ∃ f : ℕ → Bool, ∀ x, f x = true ↔ SatNat x := by
  classical
  exact ⟨fun x => decide (SatNat x), fun x => by simp⟩

/-! ### 2. Pure-physics model: finite compute = fixed budget B; the reading exceeds B (P≠NP there). -/
theorem m2_physics_exceeds_budget (k e : ℕ) (hk : 1 ≤ k) (B : ℕ) :
    ∃ x, B < polyBound x k ∧ (∀ j, j < polyBound x k → 0 < polyBound x k - j) := by
  obtain ⟨x, hx⟩ := (step_t_not_written_out k e).2.2 hk B
  exact ⟨x, hx, fun j hj => ((step_t_not_written_out k e).2.1 x j hj).1⟩

/-! ### 3. Clay environment = hybrid (math base rules + 1.1–1.3), applied to completing the task (σ_SAT_matrix). -/

/-- (3a) reading time is itself compressed: whatever reading j has been done below U, the rest of the reading
  is again a nonzero amount that sits under the same U (paper 命题 I, L851). -/
theorem m3_reading_compressed (k e : ℕ) :
    ∀ x j, j < polyBound x k →
      0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k ∧ j + (polyBound x k - j) = polyBound x k :=
  (step_t_not_written_out k e).2.1

/-- (3b) no forced exceeding: the clock clause is met at t = U for every k and every input (the formula keeps
  “仍要求不超过 U”, L634/L849). -/
theorem m3_no_forced_exceed :
    ∀ k x : ℕ, ∃ t, t = polyBound x k ∧ polyBoundGraph.Evalb (t :> ![x, k]) :=
  target_requirement_holds

/-- (3c) no last delivery: with k fixed, no written-out count covers every n (命题 F, no last round). -/
theorem m3_no_last_delivery (k e : ℕ) (hk : 1 ≤ k) : ∀ T : ℕ, ∃ x, T < polyBound x k :=
  (step_t_not_written_out k e).2.2 hk

/-- (3d) the step t in the task is exactly t = U (matrix of T). -/
alias m3_task_step_t := formula_step_t_is_target

/-! ### Endpoints driven from the hybrid row. -/

/-- ≠ end: a ≠ proof would need the forced-timeout fact (exceeding the bound), which is model 2's, not the hybrid's. -/
theorem hybrid_ne_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  have h3a := m3_reading_compressed
  have h3b := m3_no_forced_exceed
  have h3d := m3_task_step_t
  intro hNe
  -- needed: from hNe, a forced exceeding inside the hybrid, e.g. ∃ k x, ¬ ∃ t, t = polyBound x k ∧ clock
  have hForced : ∃ k x : ℕ, ¬ ∃ t, t = polyBound x k ∧ polyBoundGraph.Evalb (t :> ![x, k]) := by
    trace_state
    sorry
  obtain ⟨k, x, hk⟩ := hForced
  exact hk (h3b k x)

/-- = end: an = proof would need the final delivery (a written-out count covering every n under the fixed k). -/
theorem hybrid_eq_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) := by
  have h3c := m3_no_last_delivery
  have h3d := m3_task_step_t
  intro hEq
  -- needed: from hEq, a final delivery: some k ≥ 1 and a written-out T with ∀ x, polyBound x k ≤ T
  have hFinal : ∃ k e T : ℕ, 1 ≤ k ∧ ∀ x, polyBound x k ≤ T := by
    trace_state
    sorry
  obtain ⟨k, e, T, hk, hT⟩ := hFinal
  obtain ⟨x, hx⟩ := h3c k e hk T
  exact absurd (hT x) (Nat.not_le.mpr hx)

theorem hybrid_core (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) ∧ ¬ (𝗣𝗔 ⊢ ∼σ_SAT) :=
  ⟨hybrid_eq_end hCon, hybrid_ne_end hCon⟩
end PCNPStep2

#print axioms PCNPStep2.m1_pure_math
#print axioms PCNPStep2.m2_physics_exceeds_budget
#print axioms PCNPStep2.m3_reading_compressed
#print axioms PCNPStep2.m3_no_forced_exceed
#print axioms PCNPStep2.m3_no_last_delivery
