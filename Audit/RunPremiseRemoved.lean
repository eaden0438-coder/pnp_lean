import Audit.Wiring
/-! stage W: the run premise is removed.
  The run premise hW of `loss_zero_of_run` is removed. By rule 1.2 the fitting process is itself a computation; by
  rule 1.1 it is counted on the official model one step per cell; by 1.3 its count is compared with n^k + k. So the
  fitting computation's step count for C cells on input w is a quantity of the official Env objects:
  `fitSteps w C` = the least t_M(w) over Env machines whose run on w writes C cells beyond w. Theorem: it is exactly
  C (≥: `cells_le_tM`, rule 1.1 on every machine; ≤: a concrete Env machine writing one cell per step). The bridge
  then holds with NO run premise: the loss at a datum is empty iff the fitting computation of the first step's cells
  fits n^k + k. Nothing is said about which machine decides the target (no machine lower bound).
  Note: fitSteps and the cell count are the task's SIZE only. Writing those cells is not
  reaching the end: in 3-SAT each round's writing hands the same task to the next round. The direction proved
  elsewhere (Audit/SettlingSetMinimum.lean, `reach_target_done`) is: reaching the target ⇒ the task is completed. Not in the default
  build.
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section RunPremiseRemoved

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- a concrete Env machine: C states that each move left at the tape's left end (one new cell per step), then
  accept. -/
def writerTM (σ : Type) [DecidableEq σ] [Fintype σ] (C : ℕ) : Env.TuringMachine σ where
  Γ := Option σ
  Q := Fin (C + 2)
  embed := ⟨some, Option.some_injective _⟩
  blank := none
  blank_not_input := by intro s h; cases h
  q0 := ⟨0, by omega⟩
  qaccept := ⟨C, by omega⟩
  qreject := ⟨C + 1, by omega⟩
  accept_ne_reject := by simp [Fin.ext_iff]
  δ := fun q s => if h : q.val < C then (⟨q.val + 1, by omega⟩, s, Env.Dir.left) else (q, s, Env.Dir.left)

/-- the writer's state as a number. -/
def wval {C : ℕ} (q : (writerTM σ C).Q) : ℕ := Fin.val (n := C + 2) q

theorem writer_step (C : ℕ) (c : Env.Config (writerTM σ C)) (hc : wval c.state < C) (hl : c.leftRev = [])
    (hn : ¬ c.IsHalting) :
    wval (Env.step _ c hn).state = wval c.state + 1 ∧ (Env.step _ c hn).leftRev = [] ∧
      tapeLen (Env.step _ c hn) = tapeLen c + 1 := by
  obtain ⟨l, q, r, hr⟩ := c
  simp only at hl hc; subst hl
  cases r with
  | nil => exact absurd rfl hr
  | cons a r =>
    unfold wval at hc ⊢
    simp [Env.step, Env.applyDelta, writerTM, hc, tapeLen, Env.Config.scanned]

theorem writer_halting_iff (C : ℕ) (c : Env.Config (writerTM σ C)) :
    c.IsHalting ↔ (wval c.state = C ∨ wval c.state = C + 1) := by
  unfold Env.Config.IsHalting Env.TuringMachine.IsHaltingState wval
  exact or_congr (Fin.ext_iff (n := C + 2)) (Fin.ext_iff (n := C + 2))

theorem writer_run (C : ℕ) (w : List σ) (i : ℕ) (hi : i ≤ C) :
    wval (Env.run (writerTM σ C) w i).state = i ∧ (Env.run (writerTM σ C) w i).leftRev = [] ∧
      tapeLen (Env.run (writerTM σ C) w i) = tapeLen (Env.init (writerTM σ C) w) + i := by
  induction i with
  | zero =>
    refine ⟨?_, ?_, rfl⟩ <;> simp only [Env.run, Env.init] <;> split <;> rfl
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hn : ¬ (Env.run (writerTM σ C) w i).IsHalting := by
      rw [writer_halting_iff]; omega
    have hs := writer_step C _ (by omega) h2 hn
    have he : Env.run (writerTM σ C) w (i + 1) = Env.step _ (Env.run (writerTM σ C) w i) hn := by
      simp only [Env.run]; rw [dite_cond_eq_false (eq_false hn)]
    rw [he]; refine ⟨by omega, hs.2.1, by omega⟩

theorem writer_tM (C : ℕ) (w : List σ) : Env.tM (writerTM σ C) w = C := by
  unfold Env.tM
  apply le_antisymm
  · apply sInf_le
    refine ⟨C, ?_, rfl⟩
    show (Env.run (writerTM σ C) w C).IsHalting
    rw [writer_halting_iff]; left; exact (writer_run C w C le_rfl).1
  · apply le_sInf
    rintro _ ⟨N, hN, rfl⟩
    show (C : ℕ∞) ≤ (N : ℕ∞)
    by_contra hlt
    have hlt' : N < C := by exact_mod_cast not_le.1 hlt
    have := (writer_run C w N hlt'.le).1
    have hN' : (Env.run (writerTM σ C) w N).IsHalting := hN
    rw [writer_halting_iff] at hN'
    omega

theorem writer_cells (C : ℕ) (w : List σ) :
    tapeLen (Env.init (writerTM σ C) w) + C ≤ tapeLen (Env.run (writerTM σ C) w C) :=
  (writer_run C w C le_rfl).2.2.ge

/-- RULE 1.2 + 1.1 on the official model: the size of a task of C cells on input w, measured as the least t_M(w) over
  Env machines whose run on w has C cells beyond w. A size only: having those cells is not reaching the end. -/
noncomputable def fitSteps (σ : Type) [DecidableEq σ] [Fintype σ] (w : List σ) (C : ℕ) : ℕ∞ :=
  sInf {s | ∃ M : Env.TuringMachine σ, (∃ n, tapeLen (Env.init M w) + C ≤ tapeLen (Env.run M w n)) ∧
    s = Env.tM M w}

/-- the fitting computation of C cells takes exactly C steps (rule 1.1: one step per cell). -/
theorem fitSteps_eq (w : List σ) (C : ℕ) : fitSteps σ w C = C :=
  le_antisymm (sInf_le ⟨writerTM σ C, ⟨C, writer_cells C w⟩, (writer_tM C w).symm⟩)
    (le_sInf (by rintro _ ⟨M, hW, rfl⟩; exact cells_le_tM M w C hW))

/-- THE BRIDGE WITHOUT A RUN PREMISE (rules 1.2, 1.1, 1.3 on official objects): at a datum x and the machine's k, the
  rules' loss is empty iff the fitting computation of the first step's cells, on the datum's Cook input, has step
  count at most |w|^k + k. -/
theorem loss_zero_iff_fitSteps (Γ : LangS) (x k : ℕ) (f : ℕ → ℕ) :
    lossD Γ (fun _ => x) (fun _ => k) f = 0 ↔
      fitSteps Bool (envInput x) (firstSteps Γ x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞) := by
  rw [lossD_eq_zero_iff, fitSteps_eq, ← inputLen_eq_envInput]
  simp only [stepU, polyBound, Nat.cast_le]

/-- at a Cook input w itself (datum encode w): the bound is |w|^k + k. -/
theorem loss_zero_iff_fitSteps_input (Γ : LangS) (w : List Bool) (k : ℕ) (f : ℕ → ℕ) :
    lossD Γ (fun _ => encode w) (fun _ => k) f = 0 ↔
      fitSteps Bool w (firstSteps Γ (encode w)) ≤ ((w.length ^ k + k : ℕ) : ℕ∞) := by
  rw [loss_zero_iff_fitSteps, envInput_encode]

/-- Clay 1.3's ∃k (k fixed once, before every datum) on official objects: `OwnKFit` is exactly that some k makes the
  fitting computation of the first step's cells fit |w|^k + k at every datum of the target. -/
theorem ownKFit_iff_env (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFit Γ xa ↔ ∃ k : ℕ, ∀ f, fitSteps Bool (envInput (xa f)) (firstSteps Γ (xa f)) ≤
      (((envInput (xa f)).length ^ k + k : ℕ) : ℕ∞) := by
  rw [ownKFit_iff]
  simp only [fitSteps_eq, polyBound, inputLen_eq_envInput, Nat.cast_le]

/-- 3-SAT's environment without a run premise: at every fixed k there are data, n as large as wished, at which the
  size of the first step's task is larger than |w|^k + k. -/
theorem fitSteps_gt_envOfSat (k M0 : ℕ) : ∃ x, M0 ≤ varCount x ∧
    (((envInput x).length ^ k + k : ℕ) : ℕ∞) < fitSteps Bool (envInput x) (firstSteps envOfSat x) := by
  obtain ⟨f, -, hM, hf⟩ := loss_nonempty_at envOfSat_expKept (xa := fun f => f 0) (kb := fun _ => k)
    (fun _ x => ⟨fun _ => x, rfl, rfl⟩) (fun _ => 0) M0
  refine ⟨f 0, hM, lt_of_not_ge fun h => hf ((loss_zero_iff_fitSteps envOfSat (f 0) k f).2 h)⟩

end RunPremiseRemoved
end PCNPStep2
