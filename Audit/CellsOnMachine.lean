import Audit.CandidateCells
import PCNP.Environment
/-! stage 4 (not words): rule 1.1 on the official machine model
  `Env.TuringMachine` (Cook's appendix, PCNP/Environment.lean): each step adds at most one cell to the tape, so a run
  that has written C cells beyond its input has taken at least C steps, and `Env.tM` is at least C. With rule 1.3
  (n^k + k) this is the per-datum count of `FitRuleM`. Cell counts are the task's size only; having the cells is not
  reaching the end. Nothing is stated about what a machine deciding the target produces (no
  machine lower bound). Not in the default build. -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section CellsOnMachine

/-! ### stage 4: rule 1.1 on Env.TuringMachine -/

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- the cells on the tape of a configuration. -/
def tapeLen {M : Env.TuringMachine σ} (c : Env.Config M) : ℕ := c.leftRev.length + c.right.length

/-- one transition (the four cases of Cook's appendix) adds at most one cell. -/
theorem tapeLen_applyDelta (M : Env.TuringMachine σ) (c : Env.Config M) (q' : M.Q) (s' : M.Γ) (dir : Env.Dir) :
    tapeLen (Env.applyDelta M c q' s' dir) ≤ tapeLen c + 1 := by
  have hr : 0 < c.right.length := List.length_pos_iff.2 c.right_ne
  have ht : c.right.tail.length = c.right.length - 1 := List.length_tail
  cases dir with
  | left =>
    simp only [Env.applyDelta]
    rcases h : c.leftRev with _ | ⟨a, x'⟩ <;> simp [tapeLen, h] <;> omega
  | right =>
    simp only [Env.applyDelta]
    split <;> simp [tapeLen] <;> omega

theorem tapeLen_run (M : Env.TuringMachine σ) (w : List σ) (n : ℕ) :
    tapeLen (Env.run M w n) ≤ tapeLen (Env.init M w) + n := by
  induction n with
  | zero => simp [Env.run]
  | succ n ih =>
    simp only [Env.run]
    split_ifs with h
    · omega
    · unfold Env.step
      exact le_trans (tapeLen_applyDelta M _ _ _ _) (by omega)

/-- once halted, the run stays. -/
theorem run_stays (M : Env.TuringMachine σ) (w : List σ) {N : ℕ} (hN : (Env.run M w N).IsHalting) (j : ℕ) :
    Env.run M w (N + j) = Env.run M w N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc]
    simp only [Env.run]
    rw [ih, dite_cond_eq_true (eq_true hN)]

/-- RULE 1.1 on the official model: a run that has written C cells beyond its input has t_M(w) ≥ C (t_M = ∞ when it
  never halts). A property of every machine and every input; it states nothing about which cells a machine must
  write. -/
theorem cells_le_tM (M : Env.TuringMachine σ) (w : List σ) (C : ℕ)
    (h : ∃ n, tapeLen (Env.init M w) + C ≤ tapeLen (Env.run M w n)) : (C : ℕ∞) ≤ Env.tM M w := by
  unfold Env.tM
  apply le_sInf
  rintro _ ⟨N, hN, rfl⟩
  obtain ⟨n, hn⟩ := h
  have hb : tapeLen (Env.run M w n) ≤ tapeLen (Env.init M w) + N := by
    rcases le_or_gt n N with hle | hlt
    · have := tapeLen_run M w n; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      rw [run_stays M w hN j]; exact tapeLen_run M w N
  show (C : ℕ∞) ≤ (N : ℕ∞)
  exact_mod_cast (show C ≤ N by omega)

/-! (`loss_zero_of_run` and `no_run_fits_envOfSat`, which carried the run premise hW, are archived in
  archive-detours/run_premise; replaced by the premise-free `loss_zero_iff_fitSteps` and `fitSteps_gt_envOfSat (renamed at from fitSteps_exceeds_envOfSat)` in
  Audit/RunPremiseRemoved.lean.) -/

end CellsOnMachine
end PCNPStep2
