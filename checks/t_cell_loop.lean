/- draft (not in build): “t 那一格算完” as finishing the computation of the cell itself (命题 I, L51/L851).
   Kept: t_cell_is_hard_target (= formula_step_t_is_target); the remaining-reading half (∀ x j, j < U → 0 < U-j ∧ U-j ≤ U).
   Dropped: the uniform-T reading of 算完. 𝗣𝗔 = my encoding of the math base rules. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

alias t_cell_is_hard_target' := formula_step_t_is_target

/-- 命题 I on the t cell: at every reading amount j short of U, reading remains, and what remains is again under
  the same U (R₁ ⇒ ℛ(R₁) ⇒ R₁). -/
theorem t_cell_loop (k e : ℕ) :
    ∀ x j : ℕ, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k :=
  fun x j hj => ⟨((step_t_not_written_out k e).2.1 x j hj).1, ((step_t_not_written_out k e).2.1 x j hj).2.1⟩

/-- “这一格t算完”, the paper's wording, shown openly (not an axiom): at some n, the cell's reading has been done
  inside U with nothing left to read, at an amount j short of U (the compressed reading ends before U). -/
def geSuanWan (k : ℕ) : Prop := ∃ x j : ℕ, j < polyBound x k ∧ polyBound x k - j = 0

/-- the loop refutes it. -/
theorem geSuanWan_refuted (k e : ℕ) : ¬ geSuanWan k := by
  rintro ⟨x, j, hj, h0⟩
  have := (t_cell_loop k e x j hj).1
  omega

/-- bounce, with the link as a visible premise. -/
theorem t_cell_loop_bounce_ne (hLink : 𝗣𝗔 ⊢ ∼σ_SAT → ∃ k, geSuanWan k) : ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  intro h; obtain ⟨k, hk⟩ := hLink h; exact geSuanWan_refuted k 0 hk
theorem t_cell_loop_bounce_eq (hLink : 𝗣𝗔 ⊢ σ_SAT → ∃ k, geSuanWan k) : ¬ (𝗣𝗔 ⊢ σ_SAT) := by
  intro h; obtain ⟨k, hk⟩ := hLink h; exact geSuanWan_refuted k 0 hk

/-- the link from a 𝗣𝗔 proof (≠ side) — open. -/
theorem t_cell_loop_link_ne (hCon : Entailment.Consistent 𝗣𝗔) (h : 𝗣𝗔 ⊢ ∼σ_SAT) : ∃ k, geSuanWan k := by
  obtain ⟨p, hp⟩ := clay_exists_cutFree_proof h
  trace_state
  sorry
end PCNPStep2

#print axioms PCNPStep2.t_cell_loop
#print axioms PCNPStep2.geSuanWan_refuted
#print axioms PCNPStep2.t_cell_loop_bounce_ne
