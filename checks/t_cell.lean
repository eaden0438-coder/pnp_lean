/- draft (not in build): 
   𝗣𝗔 = my encoding of the math base rules. φ_Clay / acceptsWithin unchanged.

-/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-! (1) The t cell of the target is exactly U. -/
alias t_cell_is_hard_target := formula_step_t_is_target
-- also: clay_target_is_sigma (σ_SAT = ∃e T(e)), link6_target_stands (T stands as the posed target)

/-! (2) “按照克莱的规则这一格t永远算不完，因为1bit算力和计算时间无限压缩循环了” (命题 I L51/L851).
    Existing proved form: step_t_not_written_out, parts 2 and 3 (= m3_reading_compressed, m3_no_last_delivery).
    Written from them, for the t cell with k fixed: no written-out value of t covers every n, and at every
    reading amount j short of U the remaining reading is nonzero and again under the same U. -/
theorem t_cell_never_completed (k e : ℕ) (hk : 1 ≤ k) :
    (¬ ∃ T : ℕ, ∀ x, polyBound x k ≤ T) ∧
    (∀ x j : ℕ, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k) := by
  refine ⟨?_, fun x j hj => ?_⟩
  · rintro ⟨T, hT⟩
    obtain ⟨x, hx⟩ := (step_t_not_written_out k e).2.2 hk T
    exact absurd (hT x) (Nat.not_le.mpr hx)
  · have := (step_t_not_written_out k e).2.1 x j hj
    exact ⟨this.1, this.2.1⟩

/-! (3) Locate the step that fills / judges the innermost ∃t slot of σ_SAT_matrix.
    ≠ side: ∼σ_SAT = ∀e ∀k ∃x ∀t ∼matrix. The innermost slot is judged by an all step whose formula is ∼matrix with
    t free. Existing lemmas (principal_or_drop, clay_delivery_8_3) locate only the outermost ∀e step. -/
theorem t_slot_step_ne (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (χ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free χ⦄),
      StepOf (LK.Derivation.all s) p.derivation ∧
      ∃ (a b c : SyntacticSemiterm ℒₒᵣ 1),
        χ = ((Rewriting.emb (∼σ_SAT_matrix : ArithmeticSemisentence 4) : Semiproposition ℒₒᵣ 4) ⇜ ![#0, a, b, c]) := by
  trace_state
  sorry

/-! (3, link) “完成目标” for the t cell: the slot's step is a completed computation of t, i.e. hands over one value of
    t for the fixed k at every n (最后的 T_M / "t exceeded U" as a finished value). Written in the paper's wording as a
    statement, NOT an axiom. Stated as a proposition, the only form that (2) refutes is "one written-out value of t
    covers every n for the fixed k". That is the uniform-T shape already reported as exhausted. It is shown here for
    him to see, as an explicit premise of the bounce, not hidden. -/
/-- 完成目标（t 那一格的硬指标被算完）: the paper's wording, shown as a statement. -/
def wanchengMubiao_t (k : ℕ) : Prop := ∃ T : ℕ, ∀ x, polyBound x k ≤ T

/-! (4) Bounce, given the link (visible premise hLink). -/
theorem t_cell_bounce_ne (hLink : 𝗣𝗔 ⊢ ∼σ_SAT → ∃ k e : ℕ, 1 ≤ k ∧ wanchengMubiao_t k) : ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  intro hNe
  obtain ⟨k, e, hk, hDone⟩ := hLink hNe
  exact (t_cell_never_completed k e hk).1 hDone

theorem t_cell_bounce_eq (hLink : 𝗣𝗔 ⊢ σ_SAT → ∃ k e : ℕ, 1 ≤ k ∧ wanchengMubiao_t k) : ¬ (𝗣𝗔 ⊢ σ_SAT) := by
  intro hEq
  obtain ⟨k, e, hk, hDone⟩ := hLink hEq
  exact (t_cell_never_completed k e hk).1 hDone

/-- the link itself, from a 𝗣𝗔 proof (≠ side) — the open step. -/
theorem t_cell_link_ne (hCon : Entailment.Consistent 𝗣𝗔) (h : 𝗣𝗔 ⊢ ∼σ_SAT) : ∃ k e : ℕ, 1 ≤ k ∧ wanchengMubiao_t k := by
  obtain ⟨p, hp⟩ := clay_exists_cutFree_proof h
  trace_state
  sorry
end PCNPStep2

#print axioms PCNPStep2.t_cell_never_completed
#print axioms PCNPStep2.t_cell_bounce_ne
#print axioms PCNPStep2.t_cell_bounce_eq
