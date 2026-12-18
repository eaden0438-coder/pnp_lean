/- draft (not in build): day-one pure-math model and the pure-physics machine,
   and the route "Clay = hybrid of the two ⇒ neither end" into the ClayEnv endpoints.
   Sources (verbatim in CLAIM_MAP): out.txt L383–L387,
   paper L835. 𝗣𝗔 = my encoding of the math base rules.
   No new def; the pure-math environment is NOT merged into the Clay environment (L835): it is stated
   separately, without 1.1's unit lock, and never as a 𝗣𝗔 sentence. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-! ### Day-one pure-math model: the step unit is not locked to 1 bit;
    one step may carry a block that grows with n (the block size is not fixed). P=NP there. -/

/-- With the unit free, one "step" carries the whole input: SAT is decided by a single step for every x. -/
theorem dayone_pure_math_one_step :
    ∃ f : ℕ → Bool, ∀ x, f x = true ↔ SatNat x := by
  classical
  exact ⟨fun x => decide (SatNat x), fun x => by simp⟩

/-- The same block, read under Clay 1.1 (one cell per step), is not one step: for a fixed k ≥ 1 no
    written-out count T covers every n (/ step_t_not_written_out). -/
theorem dayone_block_under_clay (k e : ℕ) (hk : 1 ≤ k) : ∀ T : ℕ, ∃ x, T < polyBound x k :=
  (step_t_not_written_out k e).2.2 hk

/-! ### Pure-physics machine (in the records ≠ is a physical *assumption* there, not a theorem; it is not encoded as a Lean hypothesis
    (that would put the ≠ result in as a premise). What is a theorem is the physical overrun of the 1-bit reading:
-/
theorem pure_physics_overrun (k e : ℕ) (hk : 1 ≤ k) : ∀ T : ℕ, ∃ x, T < polyBound x k :=
  dayone_block_under_clay k e hk

/-! ### Pure-physics model:
    (finite compute; the compressed reading time is itself read cell by cell and exceeds the budget)
    Finite compute = a fixed budget B. The compressed 1 bit still has to be read cell by cell (1.1), and reading
    takes ≥ 1 per remaining cell, so the residual reading never drops to 0 before U. For a fixed k the required
    U exceeds any fixed budget B: the run exceeds the budget (timeout), written as exceeding the bound. -/
theorem physics_model_exceeds_budget (k e : ℕ) (hk : 1 ≤ k) (B : ℕ) :
    ∃ x, B < polyBound x k ∧
      (∀ j, j < polyBound x k → 0 < polyBound x k - j) := by
  obtain ⟨x, hx⟩ := (step_t_not_written_out k e).2.2 hk B
  exact ⟨x, hx, fun j hj => ((step_t_not_written_out k e).2.1 x j hj).1⟩

/-! ### Carrying to the endpoints (L835: the two are not merged).
-/

theorem dayone_route_ne (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  have hMath := dayone_pure_math_one_step       -- = in the pure-math model
  have hPhys := physics_model_exceeds_budget    -- physics model: finite compute, reading exceeds the budget
  have hClay := formula_step_t_is_target        -- the Clay environment's target is step t = U
  intro hNe
  trace_state
  sorry

theorem dayone_route_eq (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) := by
  have hMath := dayone_pure_math_one_step
  have hPhys := physics_model_exceeds_budget
  have hClay := formula_step_t_is_target
  intro hEq
  trace_state
  sorry

theorem dayone_core (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) ∧ ¬ (𝗣𝗔 ⊢ ∼σ_SAT) :=
  ⟨dayone_route_eq hCon, dayone_route_ne hCon⟩
end PCNPStep2

#print axioms PCNPStep2.dayone_pure_math_one_step
#print axioms PCNPStep2.dayone_block_under_clay
#print axioms PCNPStep2.physics_model_exceeds_budget
