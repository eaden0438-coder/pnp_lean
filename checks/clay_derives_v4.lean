/- STATUS: STOPPED, NOT SHIPPED. Why no ρ-dependent completion clause meets N1–N4 (see report / CLAIM_MAP).
   Below: the k = 0 facts. At k = 0 the 命题 I lemmas' conclusions are all compatible with a finished reading,
   so N3 "failure at k = 0 through m3_reading_compressed / m3_no_last_delivery / formula_step_t_is_target"
   has no lemma to go through. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-- at k = 0 the clock is constant: U(x,0) = |x|^0 + 0 = 1 (Clay 1.3, polyBound). -/
theorem k0_clock (x : ℕ) : polyBound x 0 = 1 := by simp [polyBound]

/-- m3_no_last_delivery needs 1 ≤ k: at k = 0 one written-out count covers every n. -/
theorem k0_last_delivery_exists : ∃ T : ℕ, ∀ x, polyBound x 0 ≤ T := ⟨1, fun x => by simp [k0_clock]⟩

/-- m3_reading_compressed at k = 0: the only amount short of U is j = 0, and reading 1 more bit reaches U. -/
theorem k0_reading_finishes (k e x : ℕ) (hk : k = 0) :
    (∀ j, j < polyBound x k → j = 0) ∧ (0 + 1 = polyBound x k) ∧
    (∀ j, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k) := by
  subst hk
  refine ⟨fun j hj => by simp [k0_clock] at hj; omega, by simp [k0_clock], fun j hj => ?_⟩
  exact ⟨((step_t_not_written_out 0 e).2.1 x j hj).1, ((step_t_not_written_out 0 e).2.1 x j hj).2.1⟩

end PCNPStep2
#print axioms PCNPStep2.k0_clock
#print axioms PCNPStep2.k0_last_delivery_exists
#print axioms PCNPStep2.k0_reading_finishes
