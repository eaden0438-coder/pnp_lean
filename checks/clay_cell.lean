/- STATUS: STOPPED, NOT SHIPPED. Closed-vs-all-n rule for “算完”. Facts only. -/
import PCNPStep2.ClayEnv
namespace PCNPStep2

/-- fixed n (closed input): the cell's reading finishes within U(n,k) — e.g. n = 1, k = 1. (positive witness) -/
theorem fixed_n_finishes : ∃ T : ℕ, polyBound 1 1 ≤ T := ⟨_, le_rfl⟩

/-- all n, k ≥ 1: no last delivery covering every n (命题 F, via step_t_not_written_out pt 3 = m3_no_last_delivery). -/
theorem all_n_no_last (k e : ℕ) (hk : 1 ≤ k) : ¬ ∃ T : ℕ, ∀ n, polyBound n k ≤ T := by
  rintro ⟨T, hT⟩
  obtain ⟨n, hn⟩ := (step_t_not_written_out k e).2.2 hk T
  exact absurd (hT n) (Nat.not_le.mpr hn)

/-- all n, k = 0: the clock alone HAS a last delivery covering every n (U = 1). -/
theorem all_n_k0_last_exists : ∃ T : ℕ, ∀ n, polyBound n 0 ≤ T := ⟨1, fun n => by simp [polyBound]⟩

/-- all n, k = 0, with the 1.1 reading of the input itself counted: the input length exceeds U = 1 for some n,
    i.e. the reading overruns the bound — the timeout shape (超出 U), not a compression loop. -/
theorem all_n_k0_input_exceeds : ∀ T : ℕ, ∃ n, T < inputLen n ∧ polyBound n 0 = 1 := by
  intro T
  obtain ⟨n, hn⟩ := inputLen_unbounded (T + 1)
  exact ⟨n, by omega, by simp [polyBound]⟩

end PCNPStep2
#print axioms PCNPStep2.fixed_n_finishes
#print axioms PCNPStep2.all_n_no_last
#print axioms PCNPStep2.all_n_k0_last_exists
#print axioms PCNPStep2.all_n_k0_input_exceeds
