/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.PsubsetNP
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Simulation invariant for the `P ⊆ NP` verifier

After the `2 * |w| + 4`-step preamble, `verifierTM M` is in `sim M.q0`
with `M`'s input written as work-symbols, plus extra leading and trailing
work-blanks. This file defines the representation of an `M`-configuration
by a verifier configuration (head-relative integer tape) and proves that
one non-halting step of `M` is copied by one verifier step.
-/

namespace Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-! ### Head-relative tape -/

/-- The symbol at integer offset `i` from the head: `i = 0` is the scanned
cell, negative offsets lie in `leftRev`, and cells off the written tape
are blank. -/
def tapeAt {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (i : ℤ) : M.Γ :=
  if 0 ≤ i then c.right.getD i.toNat M.blank
  else c.leftRev.getD (-i - 1).toNat M.blank

theorem tapeAt_nonneg {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) {i : ℤ} (h : 0 ≤ i) :
    tapeAt c i = c.right.getD i.toNat M.blank :=
  if_pos h

theorem tapeAt_neg {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) {i : ℤ} (h : i < 0) :
    tapeAt c i = c.leftRev.getD (-i - 1).toNat M.blank :=
  if_neg (not_le.mpr h)

theorem getD_zero_of_ne_nil {α : Type} (l : List α) (d : α) (h : l ≠ []) :
    l.getD 0 d = l.head h := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a t => simp

theorem tapeAt_zero {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) : tapeAt c 0 = c.scanned := by
  rw [tapeAt_nonneg c (le_refl (0 : ℤ)), Int.toNat_zero, Config.scanned,
    getD_zero_of_ne_nil _ _ c.right_ne]

theorem getD_succ_cons {α : Type} (a : α) (l : List α) (n : ℕ) (d : α) :
    (a :: l).getD (n + 1) d = l.getD n d := by
  simp

theorem getD_tail {α : Type} (l : List α) (n : ℕ) (d : α) :
    l.tail.getD n d = l.getD (n + 1) d := by
  cases l <;> simp

theorem toNat_add_one_of_nonneg {i : ℤ} (h : 0 ≤ i) :
    (i + 1).toNat = i.toNat + 1 := by
  omega

theorem toNat_sub_one_of_ge_one {i : ℤ} (h : 1 ≤ i) :
    (i - 1).toNat = i.toNat - 1 := by
  omega

theorem toNat_neg_pred_of_lt_neg_one {i : ℤ} (h : i < -1) :
    (-i - 1).toNat = (-(i + 1) - 1).toNat + 1 := by
  omega

theorem toNat_neg_of_neg {i : ℤ} (h : i < 0) :
    (-i).toNat = (-i - 1).toNat + 1 := by
  omega

theorem length_eq_one_of_tail_eq_nil {α : Type} {l : List α}
    (hne : l ≠ []) (h : l.tail = []) : l.length = 1 := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons _ t =>
      simp at h
      subst h
      simp

theorem toNat_pos_of_pos {i : ℤ} (h : 0 < i) : 1 ≤ i.toNat := by
  have : i.toNat ≠ 0 := by
    intro hz
    have : i ≤ 0 := Int.toNat_eq_zero.mp hz
    omega
  omega

theorem applyDelta_right_leftRev {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (q' : M.Q) (s' : M.Γ) :
    (applyDelta M c q' s' .right).leftRev = s' :: c.leftRev := by
  by_cases hy : c.right.tail = []
  · rw [applyDelta_right_end (hy := hy)]
  · rw [applyDelta_right (hy := hy)]

theorem applyDelta_right_right {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (q' : M.Q) (s' : M.Γ) :
    (applyDelta M c q' s' .right).right =
      if c.right.tail = [] then [M.blank] else c.right.tail := by
  by_cases hy : c.right.tail = []
  · rw [applyDelta_right_end (hy := hy), if_pos hy]
  · rw [applyDelta_right (hy := hy), if_neg hy]

theorem applyDelta_left_leftRev {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (q' : M.Q) (s' : M.Γ) :
    (applyDelta M c q' s' .left).leftRev = c.leftRev.tail := by
  rcases hleft : c.leftRev with _ | ⟨a, x'⟩
  · rw [applyDelta_left_end (hleft := hleft)]
    simp
  · rw [applyDelta_left (hleft := hleft)]
    simp

theorem applyDelta_left_right {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (q' : M.Q) (s' : M.Γ) :
    (applyDelta M c q' s' .left).right =
      (if h : c.leftRev = [] then M.blank else c.leftRev.head h) ::
        s' :: c.right.tail := by
  rcases hleft : c.leftRev with _ | ⟨a, x'⟩
  · rw [applyDelta_left_end (hleft := hleft)]
    simp
  · rw [applyDelta_left (hleft := hleft)]
    simp

/-! ### `applyDelta` on the integer tape -/

theorem tapeAt_applyDelta_right {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (q' : M.Q) (s' : M.Γ) (i : ℤ) :
    tapeAt (applyDelta M c q' s' .right) i =
      if i = -1 then s' else tapeAt c (i + 1) := by
  by_cases hi : i = -1
  · subst hi
    have hneg : ¬ 0 ≤ (-1 : ℤ) := by omega
    rw [tapeAt, if_neg hneg, if_pos rfl, applyDelta_right_leftRev]
    simp
  · rw [if_neg hi]
    by_cases hpos : 0 ≤ i
    · have hpos' : 0 ≤ i + 1 := by omega
      rw [tapeAt_nonneg _ hpos, tapeAt_nonneg _ hpos', applyDelta_right_right,
        toNat_add_one_of_nonneg hpos]
      by_cases hy : c.right.tail = []
      · rw [if_pos hy]
        have hlen : c.right.length = 1 :=
          length_eq_one_of_tail_eq_nil c.right_ne hy
        have h1 : c.right.getD (i.toNat + 1) M.blank = M.blank :=
          List.getD_eq_default _ _ (by omega)
        rw [h1]
        by_cases hi0 : i = 0
        · subst hi0
          simp
        · have : 1 ≤ i.toNat := toNat_pos_of_pos (by omega)
          exact List.getD_eq_default _ _ (by omega)
      · rw [if_neg hy, getD_tail]
    · have hneg : i < 0 := lt_of_not_ge hpos
      have hi' : i < -1 := by omega
      have hneg' : i + 1 < 0 := by omega
      rw [tapeAt_neg _ hneg, tapeAt_neg _ hneg', applyDelta_right_leftRev,
        toNat_neg_pred_of_lt_neg_one hi', getD_succ_cons]

theorem tapeAt_applyDelta_left {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (q' : M.Q) (s' : M.Γ) (i : ℤ) :
    tapeAt (applyDelta M c q' s' .left) i =
      if i = 1 then s' else tapeAt c (i - 1) := by
  by_cases hi : i = 1
  · subst hi
    have hpos : 0 ≤ (1 : ℤ) := by omega
    rw [if_pos rfl, tapeAt_nonneg _ hpos, applyDelta_left_right, Int.toNat_one]
    simp
  · rw [if_neg hi]
    by_cases hpos : 0 ≤ i
    · rw [tapeAt_nonneg _ hpos, applyDelta_left_right]
      rcases eq_or_lt_of_le hpos with rfl | hgt
      · have hneg : (-1 : ℤ) < 0 := by omega
        rw [tapeAt_neg (i := (0 : ℤ) - 1) _ (by omega)]
        simp [Int.toNat_zero]
        rcases hL : c.leftRev with _ | ⟨a, x'⟩
        · simp [hL]
        · simp [hL]
      · have hpos' : 0 ≤ i - 1 := by omega
        have hge : 1 ≤ i := by omega
        have hn2 : 2 ≤ i.toNat := by
          have : 1 < i := by omega
          have : 1 ≤ i.toNat := toNat_pos_of_pos (by omega)
          have : i.toNat ≠ 1 := by
            intro h
            have : (i.toNat : ℤ) = 1 := by simp [h]
            have : i = 1 := by
              have hi' : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hpos
              omega
            exact hi this
          omega
        rw [tapeAt_nonneg _ hpos', toNat_sub_one_of_ge_one hge]
        rcases hr : c.right with _ | ⟨s, y⟩
        · exact (c.right_ne hr).elim
        · simp only [List.tail_cons]
          trans y.getD (i.toNat - 2) M.blank
          · rw [show i.toNat = i.toNat - 2 + 2 from by omega]
            simp [getD_succ_cons]
          · rw [show i.toNat - 1 = i.toNat - 2 + 1 from by omega]
            simp [getD_succ_cons]
    · have hneg : i < 0 := lt_of_not_ge hpos
      have hneg' : i - 1 < 0 := by omega
      rw [tapeAt_neg _ hneg, tapeAt_neg _ hneg', applyDelta_left_leftRev]
      have : (-(i - 1) - 1).toNat = (-i - 1).toNat + 1 := by omega
      rw [this, getD_tail]


theorem applyDelta_state {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (q' : M.Q) (s' : M.Γ) (d : Dir) :
    (applyDelta M c q' s' d).state = q' := by
  cases d
  · rcases h : c.leftRev with _ | ⟨a, x'⟩
    · rw [applyDelta_left_end (hleft := h)]
    · rw [applyDelta_left (hleft := h)]
  · by_cases hy : c.right.tail = []
    · rw [applyDelta_right_end (hy := hy)]
    · rw [applyDelta_right (hy := hy)]

/-! ### Work-symbol decoding and representation -/

def asWork (M : TuringMachine σ) (s : (verifierTM M).Γ) : Option M.Γ :=
  match (s : VerifierTape σ M.Γ) with
  | .work γ => some γ
  | .input _ => none

theorem asWork_workSym (M : TuringMachine σ) (γ : M.Γ) :
    asWork M (workSym M γ) = some γ :=
  rfl

theorem asWork_blank (M : TuringMachine σ) :
    asWork M (verifierTM M).blank = some M.blank :=
  rfl

theorem asWork_eq_some {M : TuringMachine σ} {s : (verifierTM M).Γ} {γ : M.Γ}
    (h : asWork M s = some γ) : s = workSym M γ := by
  rcases hs : (s : VerifierTape σ M.Γ) with a | g
  · simp [asWork, hs] at h
  · simp [asWork, hs, workSym] at h ⊢
    exact congrArg _ h

/-- `cV` represents `cM` when it is in the corresponding `sim` state and
every integer tape cell of `cV` is the work-symbol wrapping of the same
cell of `cM` (extra work-blanks are allowed). -/
def Represents (M : TuringMachine σ)
    (cV : Config (verifierTM M)) (cM : Config M) : Prop :=
  cV.state = .sim cM.state ∧
  ∀ i : ℤ, asWork M (tapeAt cV i) = some (tapeAt cM i)

theorem represents_isHalting {M : TuringMachine σ}
    {cV : Config (verifierTM M)} {cM : Config M} (h : Represents M cV cM) :
    cV.IsHalting ↔ cM.IsHalting := by
  obtain ⟨hs, _⟩ := h
  simp only [Config.IsHalting, TuringMachine.IsHaltingState, hs,
    verifierTM_qaccept, verifierTM_qreject]
  constructor
  · intro h'
    rcases h' with h' | h'
    · exact Or.inl (VerifierState.sim.inj h')
    · exact Or.inr (VerifierState.sim.inj h')
  · intro h'
    rcases h' with h' | h'
    · exact Or.inl (congrArg VerifierState.sim h')
    · exact Or.inr (congrArg VerifierState.sim h')

theorem represents_scanned {M : TuringMachine σ}
    {cV : Config (verifierTM M)} {cM : Config M} (h : Represents M cV cM) :
    cV.scanned = workSym M cM.scanned := by
  have := h.2 0
  rw [tapeAt_zero, tapeAt_zero] at this
  exact asWork_eq_some this

theorem init_leftRev (M : TuringMachine σ) (w : List σ) :
    (init M w).leftRev = [] := by
  unfold init
  split <;> rfl

theorem init_state (M : TuringMachine σ) (w : List σ) :
    (init M w).state = M.q0 := by
  unfold init
  split <;> rfl

theorem init_right (M : TuringMachine σ) (w : List σ) :
    (init M w).right = if w = [] then [M.blank] else w.map M.embed := by
  unfold init
  split_ifs <;> simp_all

theorem getD_replicate_blank {α : Type} (b : α) (n k : ℕ) :
    (List.replicate k b).getD n b = b := by
  by_cases h : n < k
  · have h' : n < (List.replicate k b).length := by
      simpa [List.length_replicate] using h
    rw [List.getD_eq_getElem (l := List.replicate k b) (d := b) h',
      List.getElem_replicate]
  · have h' : (List.replicate k b).length ≤ n := by
      simpa [List.length_replicate] using Nat.not_lt.mp h
    exact List.getD_eq_default _ _ h'

theorem tapeAt_init (M : TuringMachine σ) (w : List σ) (i : ℤ) :
    tapeAt (init M w) i =
      if h : 0 ≤ i ∧ i.toNat < w.length then M.embed (w[i.toNat]'h.2)
      else M.blank := by
  by_cases hpos : 0 ≤ i
  · rw [tapeAt_nonneg _ hpos, init_right]
    by_cases hw : w = []
    · subst hw
      simp only [↓reduceIte, List.length_nil]
      have : ¬ (0 ≤ i ∧ i.toNat < 0) := fun h => (Nat.not_lt_zero _) h.2
      rw [dite_eq_right this]
      -- [blank].getD _ blank = blank
      simpa using (getD_replicate_blank M.blank i.toNat 1)
    · rw [ite_eq_right hw]
      by_cases hi : i.toNat < w.length
      · rw [dite_eq_left ⟨hpos, hi⟩,
          List.getD_eq_getElem (l := w.map M.embed) (d := M.blank)
            (by simpa [List.length_map] using hi),
          List.getElem_map]
      · rw [dite_eq_right (fun h => hi h.2),
          List.getD_eq_default (l := w.map M.embed) (d := M.blank)
            (by simpa [List.length_map] using Nat.not_lt.mp hi)]
  · have hneg : i < 0 := lt_of_not_ge hpos
    rw [tapeAt_neg _ hneg, init_leftRev]
    have : ¬ (0 ≤ i ∧ i.toNat < w.length) := fun h => hpos h.1
    rw [dite_eq_right this]
    simp

theorem getD_singleton_blank (M : TuringMachine σ) (n : ℕ) :
    ([(verifierTM M).blank] : List (verifierTM M).Γ).getD n
      (verifierTM M).blank = (verifierTM M).blank :=
  getD_replicate_blank _ n 1

theorem getD_two_blanks (M : TuringMachine σ) (n : ℕ) :
    ([(verifierTM M).blank, (verifierTM M).blank] : List (verifierTM M).Γ).getD n
      (verifierTM M).blank = (verifierTM M).blank :=
  getD_replicate_blank _ n 2

theorem getD_workWord_append (M : TuringMachine σ) (w : List σ) (n : ℕ) :
    (workWord M w ++
      [(verifierTM M).blank, (verifierTM M).blank]).getD n
        (verifierTM M).blank =
      if hn : n < w.length then workSym M (M.embed (w[n]'hn))
      else (verifierTM M).blank := by
  by_cases hn : n < w.length
  · have hlen : n < (workWord M w).length := by
      simpa [workWord, List.length_map] using hn
    rw [dite_eq_left hn,
      List.getD_append (workWord M w) _ _ n hlen,
      List.getD_eq_getElem (l := workWord M w) (d := (verifierTM M).blank) hlen]
    simp [workWord]
  · have hlen : (workWord M w).length ≤ n := by
      simpa [workWord, List.length_map] using Nat.not_lt.mp hn
    rw [dite_eq_right hn,
      List.getD_append_right (workWord M w) _ _ n hlen,
      getD_two_blanks]

theorem represents_preamble (M : TuringMachine σ) (w : List σ) :
    Represents M
      (run (verifierTM M) (emptyCert w) (2 * w.length + 4))
      (init M w) := by
  obtain ⟨hs, hl, hr⟩ := run_preamble M w
  refine ⟨?_, fun i => ?_⟩
  · rw [hs, init_state]
  · by_cases hpos : 0 ≤ i
    · have htv :
          tapeAt (run (verifierTM M) (emptyCert w) (2 * w.length + 4)) i =
            (workWord M w ++
              [(verifierTM M).blank, (verifierTM M).blank]).getD i.toNat
                (verifierTM M).blank := by
        rw [tapeAt_nonneg _ hpos, hr]
      rw [htv, getD_workWord_append, tapeAt_init]
      by_cases hi : i.toNat < w.length
      · rw [dite_eq_left hi, dite_eq_left ⟨hpos, hi⟩, asWork_workSym]
      · rw [dite_eq_right hi, dite_eq_right (fun h => hi h.2), asWork_blank]
    · have hneg : i < 0 := lt_of_not_ge hpos
      have htv :
          tapeAt (run (verifierTM M) (emptyCert w) (2 * w.length + 4)) i =
            (verifierTM M).blank := by
        rw [tapeAt_neg _ hneg, hl, getD_singleton_blank]
      rw [htv, asWork_blank, tapeAt_init, dite_eq_right (fun h => hpos h.1)]


/-- A simulation-phase state, typed as `(verifierTM M).Q`. -/
def simState (M : TuringMachine σ) (q : M.Q) : (verifierTM M).Q :=
  VerifierState.sim q

theorem simState_qaccept (M : TuringMachine σ) :
    simState M M.qaccept = (verifierTM M).qaccept :=
  rfl

theorem simState_qreject (M : TuringMachine σ) :
    simState M M.qreject = (verifierTM M).qreject :=
  rfl

theorem step_sim_applyDelta {M : TuringMachine σ}
    (cV : Config (verifierTM M)) (hnh : ¬ cV.IsHalting)
    {q : M.Q} {γ : M.Γ}
    (hs : cV.state = simState M q) (hsym : cV.scanned = workSym M γ) :
    step (verifierTM M) cV hnh =
      applyDelta (verifierTM M) cV
        (simState M (M.δ q γ).1) (workSym M (M.δ q γ).2.1) (M.δ q γ).2.2 := by
  have hδ : (verifierTM M).δ cV.state cV.scanned =
      (simState M (M.δ q γ).1, workSym M (M.δ q γ).2.1, (M.δ q γ).2.2) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    simp [verifierDelta, workSym, simState]
    rfl
  rw [step_eq_applyDelta, hδ]

theorem represents_step {M : TuringMachine σ}
    {cV : Config (verifierTM M)} {cM : Config M}
    (h : Represents M cV cM) (hnhM : ¬ cM.IsHalting)
    (hnhV : ¬ cV.IsHalting) :
    Represents M (step (verifierTM M) cV hnhV) (step M cM hnhM) := by
  obtain ⟨hs, ht⟩ := h
  have hsym : cV.scanned = workSym M cM.scanned :=
    represents_scanned ⟨hs, ht⟩
  have hs' : cV.state = simState M cM.state := hs
  have hstepV :=
    step_sim_applyDelta (M := M) cV hnhV (q := cM.state) (γ := cM.scanned)
      hs' hsym
  refine ⟨?_, fun i => ?_⟩
  · rw [hstepV, step_eq_applyDelta (M := M) cM hnhM, applyDelta_state,
      applyDelta_state, simState]
  · rw [hstepV, step_eq_applyDelta (M := M) cM hnhM]
    cases hd : (M.δ cM.state cM.scanned).2.2
    · have hL :=
        tapeAt_applyDelta_left (M := verifierTM M) cV
          (simState M (M.δ cM.state cM.scanned).1)
          (workSym M (M.δ cM.state cM.scanned).2.1) i
      have hLM :=
        tapeAt_applyDelta_left (M := M) cM
          (M.δ cM.state cM.scanned).1 (M.δ cM.state cM.scanned).2.1 i
      rw [hL, hLM]
      by_cases hi : i = 1
      · subst hi
        simp [asWork_workSym]
      · simp [hi, ht]
    · have hR :=
        tapeAt_applyDelta_right (M := verifierTM M) cV
          (simState M (M.δ cM.state cM.scanned).1)
          (workSym M (M.δ cM.state cM.scanned).2.1) i
      have hRM :=
        tapeAt_applyDelta_right (M := M) cM
          (M.δ cM.state cM.scanned).1 (M.δ cM.state cM.scanned).2.1 i
      rw [hR, hRM]
      by_cases hi : i = -1
      · subst hi
        simp [asWork_workSym]
      · simp [hi, ht]

theorem represents_run (M : TuringMachine σ) (w : List σ) :
    ∀ t : ℕ,
      Represents M
        (run (verifierTM M) (emptyCert w) (2 * w.length + 4 + t))
        (run M w t) := by
  intro t
  induction t with
  | zero =>
      have h0 : run M w 0 = init M w := rfl
      have ht : 2 * w.length + 4 + 0 = 2 * w.length + 4 := by omega
      rw [ht, h0]
      exact represents_preamble M w
  | succ t ih =>
      by_cases hhalt : (run M w t).IsHalting
      · have hhaltV :
            (run (verifierTM M) (emptyCert w)
              (2 * w.length + 4 + t)).IsHalting :=
          (represents_isHalting ih).mpr hhalt
        have htime :
            2 * w.length + 4 + (t + 1) = (2 * w.length + 4 + t) + 1 := by
          omega
        rw [htime, run_stable_of_halting M w t 1 hhalt,
          run_stable_of_halting (verifierTM M) (emptyCert w)
            (2 * w.length + 4 + t) 1 hhaltV]
        exact ih
      · have hnhV :
            ¬ (run (verifierTM M) (emptyCert w)
                (2 * w.length + 4 + t)).IsHalting :=
          mt (represents_isHalting ih).mp hhalt
        have hrunM := run_succ_of_not_halting M w t hhalt
        have hrunV :=
          run_succ_of_not_halting (verifierTM M) (emptyCert w)
            (2 * w.length + 4 + t) hnhV
        have htime :
            2 * w.length + 4 + (t + 1) = (2 * w.length + 4 + t) + 1 := by
          omega
        rw [htime, hrunV, hrunM]
        exact represents_step ih hhalt hnhV


/-! ### Acceptance on a well-formed empty certificate -/

theorem not_isHalting_of_lt_preamble (M : TuringMachine σ) (w : List σ)
    (k : ℕ) (h : k < 2 * w.length + 4) :
    ¬ (run (verifierTM M) (emptyCert w) k).IsHalting := by
  by_cases h1 : k ≤ w.length
  · obtain ⟨hs, _, _⟩ := run_scan M w k h1
    exact not_isHalting_scan M _ hs
  · by_cases h2 : k = w.length + 1
    · subst h2
      obtain ⟨hs, _, _⟩ := run_scan_sep M w
      exact not_isHalting_afterSep M _ hs
    · by_cases h3 : k = w.length + 2
      · subst h3
        obtain ⟨hs, _, _⟩ := run_afterSep M w
        exact not_isHalting_rewind M _ hs
      · by_cases h4 : k = 2 * w.length + 3
        · subst h4
          obtain ⟨hs, _, _⟩ := run_rewind_zero M w
          exact not_isHalting_rewind M _ hs
        · have hk : w.length + 3 ≤ k ∧ k ≤ 2 * w.length + 2 := by omega
          have hj : k - (w.length + 3) < w.length := by omega
          have hkeq : k = w.length + 3 + (k - (w.length + 3)) := by omega
          rw [hkeq]
          obtain ⟨hs, _, _⟩ := run_rewind_pos M w (k - (w.length + 3)) hj
          exact not_isHalting_rewind M _ hs

theorem tM_le_coe_iff {τ : Type} [DecidableEq τ] [Fintype τ]
    (M : TuringMachine τ) (z : List τ) (n : ℕ) :
    tM M z ≤ n ↔ (run M z n).IsHalting := by
  constructor
  · intro h
    have hne : tM M z ≠ ⊤ := by
      intro ht
      rw [ht] at h
      exact (not_le_of_gt (ENat.natCast_lt_top n)) h
    have : ∃ m ≤ n, (run M z m).IsHalting := by
      by_contra H
      push_neg at H
      have hge : (n + 1 : ENat) ≤ tM M z := by
        unfold tM
        apply le_sInf
        intro y hy
        rcases hy with ⟨m, hm, rfl⟩
        have : ¬ m ≤ n := fun hle => H m hle hm
        have hlt : n < m := Nat.lt_of_not_ge this
        exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hlt)
      have : (n + 1 : ENat) ≤ n := hge.trans h
      exact (not_le_of_gt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))) this
    rcases this with ⟨m, hmn, hm⟩
    have hstable := run_stable_of_halting M z m (n - m) hm
    have hsum : m + (n - m) = n := by omega
    rw [hsum] at hstable
    rw [hstable]
    exact hm
  · intro h
    unfold tM
    exact sInf_le ⟨n, h, rfl⟩

theorem verifierTM_accepts_emptyCert (M : TuringMachine σ) (w : List σ) :
    Accepts (verifierTM M) (emptyCert w) ↔ Accepts M w := by
  constructor
  · rintro ⟨n, hn⟩
    have hhaltV : (run (verifierTM M) (emptyCert w) n).IsHalting :=
      isHalting_of_accept _ _ hn
    have hn_ge : 2 * w.length + 4 ≤ n := by
      by_contra hlt
      exact not_isHalting_of_lt_preamble M w n (Nat.lt_of_not_ge hlt) hhaltV
    let t := n - (2 * w.length + 4)
    have hteq : n = 2 * w.length + 4 + t := by omega
    have hrep := represents_run M w t
    rw [← hteq] at hrep
    have hs : (run (verifierTM M) (emptyCert w) n).state =
        .sim (run M w t).state := hrep.1
    rw [hs, verifierTM_qaccept] at hn
    exact ⟨t, VerifierState.sim.inj hn⟩
  · rintro ⟨t, ht⟩
    refine ⟨2 * w.length + 4 + t, ?_⟩
    have hrep := represents_run M w t
    rw [hrep.1, verifierTM_qaccept, ht]


/-! ### One-step behaviour on generic (possibly ill-formed) inputs -/

theorem step_scan_inl_end (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting) {a : σ}
    (hs : c.state = .scan)
    (hsym : c.scanned = (verifierTM M).embed (.inl a))
    (htail : c.right.tail = []) :
    step (verifierTM M) c hnh =
      { leftRev := (verifierTM M).embed (.inl a) :: c.leftRev
        state := .scan
        right := [(verifierTM M).blank]
        right_ne := by simp } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.scan, (verifierTM M).embed (.inl a), .right) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    rfl
  rw [step_eq_applyDelta, hδ]
  exact applyDelta_right_end (M := verifierTM M) c htail

theorem step_scan_reject (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting)
    (hs : c.state = .scan)
    (hsym : ¬ (∃ a, c.scanned = (verifierTM M).embed (.inl a)) ∧
            c.scanned ≠ (verifierTM M).embed .sep) :
    step (verifierTM M) c hnh =
      applyDelta (verifierTM M) c (simState M M.qreject) c.scanned .right := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (simState M M.qreject, c.scanned, .right) := by
    rw [hs, show (verifierTM M).δ = verifierDelta M from rfl]
    -- match on the scanned symbol
    rcases hs' : (c.scanned : VerifierTape σ M.Γ) with a | γ
    · rcases a with x | y | _
      · exact (hsym.1 ⟨x, by rw [hs', verifierTM_embed_apply]⟩).elim
      · simp [verifierDelta, simState, hs']
        rfl
      · exact (hsym.2 (by rw [hs', verifierTM_embed_apply])).elim
    · simp [verifierDelta, simState, hs']
      rfl
  rw [step_eq_applyDelta, hδ]

theorem step_afterSep_reject (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting)
    (hs : c.state = .afterSep)
    (hsym : c.scanned ≠ (verifierTM M).blank) :
    step (verifierTM M) c hnh =
      applyDelta (verifierTM M) c (simState M M.qreject) c.scanned .right := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (simState M M.qreject, c.scanned, .right) := by
    rw [hs, show (verifierTM M).δ = verifierDelta M from rfl]
    rcases hs' : (c.scanned : VerifierTape σ M.Γ) with a | γ
    · simp [verifierDelta, simState, hs']
      rfl
    · simp [verifierDelta, simState, hs']
      split_ifs with hγ
      · have : c.scanned = (verifierTM M).blank := by
          rw [hs', hγ, verifierTM_blank]
        exact (hsym this).elim
      · rfl
  rw [step_eq_applyDelta, hδ]

theorem applyDelta_right_state_reject {M : TuringMachine σ}
    (c : Config (verifierTM M)) :
    (applyDelta (verifierTM M) c (simState M M.qreject) c.scanned .right).state =
      (verifierTM M).qreject := by
  rw [applyDelta_state, simState_qreject]


theorem tM_verifier_emptyCert (M : TuringMachine σ) (w : List σ) :
    tM (verifierTM M) (emptyCert w) = (2 * w.length + 4 : ℕ) + tM M w := by
  by_cases htop : tM M w = ⊤
  · have hVtop : tM (verifierTM M) (emptyCert w) = ⊤ := by
      rw [tM_eq_top_iff] at htop ⊢
      intro n
      by_cases hlt : n < 2 * w.length + 4
      · exact not_isHalting_of_lt_preamble M w n hlt
      · have hteq : n = 2 * w.length + 4 + (n - (2 * w.length + 4)) := by
          omega
        have hrep := represents_run M w (n - (2 * w.length + 4))
        rw [← hteq] at hrep
        exact mt (represents_isHalting hrep).mp (htop _)
    rw [htop, hVtop]
    simp
  · obtain ⟨t, ht'⟩ := ENat.ne_top_iff_exists.mp htop
    have ht : tM M w = t := ht'.symm
    have hhaltM : (run M w t).IsHalting :=
      (tM_le_coe_iff M w t).1 (by simp [ht])
    have hhaltV :
        (run (verifierTM M) (emptyCert w) (2 * w.length + 4 + t)).IsHalting :=
      (represents_isHalting (represents_run M w t)).mpr hhaltM
    have hleV :
        tM (verifierTM M) (emptyCert w) ≤ (2 * w.length + 4 + t : ℕ) :=
      (tM_le_coe_iff _ _ _).2 hhaltV
    have hgeV : (2 * w.length + 4 + t : ℕ) ≤ tM (verifierTM M) (emptyCert w) := by
      -- no earlier halt
      by_contra h
      have hlt : tM (verifierTM M) (emptyCert w) ≤ (2 * w.length + 4 + t - 1 : ℕ) := by
        have : tM (verifierTM M) (emptyCert w) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) hleV
        -- if tM < 2n+4+t as Enats, and tM is a nat
        have : tM (verifierTM M) (emptyCert w) < (2 * w.length + 4 + t : ℕ) :=
          lt_of_not_ge (by
            -- h : ¬ (2n+4+t : ℕ) ≤ tM
            simpa using h)
        -- convert to a nat bound tM ≤ 2n+4+t-1 when 2n+4+t > 0
        have : tM (verifierTM M) (emptyCert w) ≤ ((2 * w.length + 4 + t) - 1 : ℕ) := by
          have ⟨u, hu'⟩ := ENat.ne_top_iff_exists.mp
            (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hleV)
          have hu : tM (verifierTM M) (emptyCert w) = u := hu'.symm
          have : u < 2 * w.length + 4 + t := by
            have := this
            rw [hu] at this
            exact ENat.natCast_lt_natCast.mp this
          have : u ≤ (2 * w.length + 4 + t) - 1 := Nat.le_sub_one_of_lt this
          rw [hu]
          exact_mod_cast this
        exact this
      have hhalt_early :
          (run (verifierTM M) (emptyCert w)
            (2 * w.length + 4 + t - 1)).IsHalting :=
        (tM_le_coe_iff _ _ _).1 hlt
      by_cases hpre : 2 * w.length + 4 + t - 1 < 2 * w.length + 4
      · exact not_isHalting_of_lt_preamble M w _ hpre hhalt_early
      · have ht0 : 0 < t := by omega
        have hteq :
            2 * w.length + 4 + t - 1 =
              2 * w.length + 4 + (t - 1) := by omega
        rw [hteq] at hhalt_early
        have hrep := represents_run M w (t - 1)
        have hhaltM' : (run M w (t - 1)).IsHalting :=
          (represents_isHalting hrep).mp hhalt_early
        have : tM M w ≤ (t - 1 : ℕ) := (tM_le_coe_iff M w (t - 1)).2 hhaltM'
        rw [ht] at this
        exact (not_le_of_gt (Nat.pred_lt (Nat.pos_iff_ne_zero.mp ht0)))
          (ENat.natCast_le_natCast.mp this)
    have : tM (verifierTM M) (emptyCert w) = (2 * w.length + 4 + t : ℕ) :=
      le_antisymm hleV hgeV
    rw [this, ht]
    simp [ENat.coe_add]

end Env
