/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.Environment
import PCNP.Lemmas
import PCNP.PolyBound
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `P ⊆ NP` in Cook's official environment

Cook, §1: “It is easy to see that `P ⊆ NP`. For if `L` is in `P`, we may
take `k = 0` and the checking relation `R` to be simply membership in
`L` (so `y` is always the empty string).”

This file builds, from a polynomial-time Cook machine `M` for `L`, a
polynomial-time Cook machine for the language `{ w# | w ∈ L }`, which is
the checking language of that relation. The construction is a three-phase
single-tape machine over `CheckAlpha σ Unit`:

1. scan the input, accepting the format `(inl _)* sep` and rejecting
   anything else;
2. rewind, rewriting `inl a` to `M`'s symbol `embed a` and `sep` to
   `M`'s blank;
3. simulate `M` literally, with `M`'s accepting and rejecting states as
   the simulator's own halt states.

The preamble takes `2 * |w| + 4` steps on a well-formed input `w#`; the
simulation then uses exactly `t_M(w)` further steps. Ill-formed inputs
are rejected in a linear number of steps. Combined with
`runsInPolynomialTime_of_TM_le_cookBound_add_affine`, this is enough for
`Env.P_subset_NP`.
-/

namespace Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-! ### State and tape alphabets of the verifier -/

/-- Control states of the `P ⊆ NP` verifier, plus a copy of `M`'s states
for the simulation phase. -/
inductive VerifierState (Q : Type) where
  | scan
  | afterSep
  | rewind
  | sim (q : Q)
  deriving DecidableEq, Inhabited

/-- Equivalence used only to inherit `Fintype`. -/
def VerifierState.equiv (Q : Type) : VerifierState Q ≃ Unit ⊕ Unit ⊕ Unit ⊕ Q where
  toFun
    | .scan => .inl ()
    | .afterSep => .inr (.inl ())
    | .rewind => .inr (.inr (.inl ()))
    | .sim q => .inr (.inr (.inr q))
  invFun
    | .inl () => .scan
    | .inr (.inl ()) => .afterSep
    | .inr (.inr (.inl ())) => .rewind
    | .inr (.inr (.inr q)) => .sim q
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    intro x
    rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | _ <;> rfl

instance {Q : Type} [Fintype Q] : Fintype (VerifierState Q) :=
  Fintype.ofEquiv _ (VerifierState.equiv Q).symm

/-- Tape symbols: the original input symbols, or `M`'s work symbols. -/
inductive VerifierTape (σ : Type) (Γ : Type) where
  | input : CheckAlpha σ Unit → VerifierTape σ Γ
  | work : Γ → VerifierTape σ Γ
  deriving DecidableEq

def VerifierTape.equiv (σ Γ : Type) :
    VerifierTape σ Γ ≃ CheckAlpha σ Unit ⊕ Γ where
  toFun
    | .input a => .inl a
    | .work γ => .inr γ
  invFun
    | .inl a => .input a
    | .inr γ => .work γ
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; rcases x with _ | _ <;> rfl

instance {σ Γ : Type} [Fintype σ] [Fintype Γ] : Fintype (VerifierTape σ Γ) :=
  Fintype.ofEquiv _ (VerifierTape.equiv σ Γ).symm

/-! ### The verifier machine -/

/-- Transition of the three-phase verifier for `M`. -/
def verifierDelta (M : TuringMachine σ) :
    VerifierState M.Q → VerifierTape σ M.Γ →
      VerifierState M.Q × VerifierTape σ M.Γ × Dir
  | .scan, s@(.input (.inl _)) => (.scan, s, .right)
  | .scan, s@(.input .sep) => (.afterSep, s, .right)
  | .scan, s => (.sim M.qreject, s, .right)
  | .afterSep, s@(.work γ) =>
      if γ = M.blank then (.rewind, s, .left)
      else (.sim M.qreject, s, .right)
  | .afterSep, s => (.sim M.qreject, s, .right)
  | .rewind, .input (.inl a) => (.rewind, .work (M.embed a), .left)
  | .rewind, .input .sep => (.rewind, .work M.blank, .left)
  | .rewind, .input (.inr _) => (.sim M.qreject, .input (.inr ()), .left)
  | .rewind, .work _ => (.sim M.q0, .work M.blank, .right)
  | .sim q, .work γ =>
      let q' := (M.δ q γ).1
      let γ' := (M.δ q γ).2.1
      let d := (M.δ q γ).2.2
      (.sim q', .work γ', d)
  | .sim _, s => (.sim M.qreject, s, .right)

/-- The Cook machine that checks `{ w# | M accepts w }`. -/
def verifierTM (M : TuringMachine σ) : TuringMachine (CheckAlpha σ Unit) where
  Γ := VerifierTape σ M.Γ
  Q := VerifierState M.Q
  embed :=
    { toFun := VerifierTape.input
      inj' := by
        intro a b h
        cases h
        rfl }
  blank := .work M.blank
  blank_not_input := by
    intro s h
    cases h
  q0 := .scan
  qaccept := .sim M.qaccept
  qreject := .sim M.qreject
  accept_ne_reject := by
    intro h
    exact M.accept_ne_reject (VerifierState.sim.inj h)
  δ := verifierDelta M

@[simp] theorem verifierTM_q0 (M : TuringMachine σ) :
    (verifierTM M).q0 = .scan := rfl

@[simp] theorem verifierTM_qaccept (M : TuringMachine σ) :
    (verifierTM M).qaccept = .sim M.qaccept := rfl

@[simp] theorem verifierTM_qreject (M : TuringMachine σ) :
    (verifierTM M).qreject = .sim M.qreject := rfl

@[simp] theorem verifierTM_blank (M : TuringMachine σ) :
    (verifierTM M).blank = .work M.blank := rfl

theorem verifierTM_isHalting_iff (M : TuringMachine σ)
    (c : Config (verifierTM M)) :
    c.IsHalting ↔ c.state = .sim M.qaccept ∨ c.state = .sim M.qreject :=
  Iff.rfl

theorem not_isHalting_scan (M : TuringMachine σ) (c : Config (verifierTM M))
    (h : c.state = .scan) : ¬ c.IsHalting := by
  intro H
  rw [verifierTM_isHalting_iff, h] at H
  rcases H with h | h <;> cases h

theorem not_isHalting_afterSep (M : TuringMachine σ) (c : Config (verifierTM M))
    (h : c.state = .afterSep) : ¬ c.IsHalting := by
  intro H
  rw [verifierTM_isHalting_iff, h] at H
  rcases H with h | h <;> cases h

theorem not_isHalting_rewind (M : TuringMachine σ) (c : Config (verifierTM M))
    (h : c.state = .rewind) : ¬ c.IsHalting := by
  intro H
  rw [verifierTM_isHalting_iff, h] at H
  rcases H with h | h <;> cases h

theorem not_isHalting_sim_of_not (M : TuringMachine σ)
    (c : Config (verifierTM M)) {q : M.Q}
    (h : c.state = .sim q) (hq : ¬ M.IsHaltingState q) : ¬ c.IsHalting := by
  intro H
  rw [verifierTM_isHalting_iff, h] at H
  apply hq
  rcases H with h' | h'
  · exact Or.inl (VerifierState.sim.inj h')
  · exact Or.inr (VerifierState.sim.inj h')


/-! ### One-step behaviour, from a known transition -/

theorem step_eq_applyDelta {M : TuringMachine σ} (c : Config M)
    (hnh : ¬c.IsHalting) :
    step M c hnh =
      applyDelta M c (M.δ c.state c.scanned).1 (M.δ c.state c.scanned).2.1
        (M.δ c.state c.scanned).2.2 :=
  rfl

theorem applyDelta_right {M : TuringMachine σ} (c : Config M)
    {q' : M.Q} {s' : M.Γ} (hy : c.right.tail ≠ []) :
    applyDelta M c q' s' .right =
      { leftRev := s' :: c.leftRev
        state := q'
        right := c.right.tail
        right_ne := hy } := by
  dsimp [applyDelta]
  rw [dif_neg hy]

theorem applyDelta_right_end {M : TuringMachine σ} (c : Config M)
    {q' : M.Q} {s' : M.Γ} (hy : c.right.tail = []) :
    applyDelta M c q' s' .right =
      { leftRev := s' :: c.leftRev
        state := q'
        right := [M.blank]
        right_ne := by simp } := by
  dsimp [applyDelta]
  rw [dif_pos hy]

theorem applyDelta_left {M : TuringMachine σ} (c : Config M)
    {q' : M.Q} {s' a : M.Γ} {x' : List M.Γ} (hleft : c.leftRev = a :: x') :
    applyDelta M c q' s' .left =
      { leftRev := x'
        state := q'
        right := a :: s' :: c.right.tail
        right_ne := by simp } := by
  unfold applyDelta
  simp [hleft]

theorem applyDelta_left_end {M : TuringMachine σ} (c : Config M)
    {q' : M.Q} {s' : M.Γ} (hleft : c.leftRev = []) :
    applyDelta M c q' s' .left =
      { leftRev := []
        state := q'
        right := M.blank :: s' :: c.right.tail
        right_ne := by simp } := by
  unfold applyDelta
  simp [hleft]

/-! ### One-step behaviour on the `scan` / `afterSep` / `rewind` phases -/

theorem verifierDelta_scan_inl (M : TuringMachine σ) {a : σ}
    (s : VerifierTape σ M.Γ) (h : s = .input (.inl a)) :
    verifierDelta M .scan s = (.scan, s, .right) := by
  subst h; rfl

theorem verifierDelta_scan_sep (M : TuringMachine σ)
    (s : VerifierTape σ M.Γ) (h : s = .input .sep) :
    verifierDelta M .scan s = (.afterSep, s, .right) := by
  subst h; rfl

theorem step_scan_inl (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting) {a : σ}
    (hs : c.state = .scan)
    (hsym : c.scanned = (verifierTM M).embed (.inl a))
    (htail : c.right.tail ≠ []) :
    step (verifierTM M) c hnh =
      { leftRev := (verifierTM M).embed (.inl a) :: c.leftRev
        state := .scan
        right := c.right.tail
        right_ne := htail } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.scan, (verifierTM M).embed (.inl a), .right) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    rfl
  rw [step_eq_applyDelta, hδ]
  exact applyDelta_right c htail

theorem step_scan_sep (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting)
    (hs : c.state = .scan)
    (hsym : c.scanned = (verifierTM M).embed .sep)
    (htail : c.right.tail = []) :
    step (verifierTM M) c hnh =
      { leftRev := (verifierTM M).embed .sep :: c.leftRev
        state := .afterSep
        right := [(verifierTM M).blank]
        right_ne := by simp } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.afterSep, (verifierTM M).embed .sep, .right) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    rfl
  rw [step_eq_applyDelta, hδ]
  exact applyDelta_right_end (M := verifierTM M) c htail


/-! ### Remaining transition tables -/

theorem verifierDelta_afterSep_blank (M : TuringMachine σ)
    (s : VerifierTape σ M.Γ) (h : s = .work M.blank) :
    verifierDelta M .afterSep s = (.rewind, s, .left) := by
  subst h
  simp [verifierDelta]

theorem verifierDelta_rewind_inl (M : TuringMachine σ) (a : σ) :
    verifierDelta M .rewind (.input (.inl a)) =
      (.rewind, .work (M.embed a), .left) :=
  rfl

theorem verifierDelta_rewind_sep (M : TuringMachine σ) :
    verifierDelta M .rewind (.input .sep) =
      (.rewind, .work M.blank, .left) :=
  rfl

theorem verifierDelta_rewind_work (M : TuringMachine σ) (γ : M.Γ) :
    verifierDelta M .rewind (.work γ) =
      (.sim M.q0, .work M.blank, .right) :=
  rfl

theorem verifierDelta_sim_work (M : TuringMachine σ) (q : M.Q) (γ : M.Γ) :
    verifierDelta M (.sim q) (.work γ) =
      (.sim (M.δ q γ).1, .work (M.δ q γ).2.1, (M.δ q γ).2.2) :=
  rfl

theorem delta_eq_verifierDelta (M : TuringMachine σ) :
    (verifierTM M).δ = verifierDelta M :=
  rfl

/-! ### The well-formed input `w#` -/

def emptyCert (w : List σ) : List (CheckAlpha σ Unit) :=
  checkWord w ([] : List Unit)

theorem emptyCert_eq (w : List σ) :
    emptyCert w = w.map CheckAlpha.inl ++ [CheckAlpha.sep] := by
  simp [emptyCert, checkWord]

theorem emptyCert_length (w : List σ) : (emptyCert w).length = w.length + 1 := by
  simp [emptyCert_eq]

theorem emptyCert_ne_nil (w : List σ) : emptyCert w ≠ [] := by
  simp [emptyCert_eq]

/-- Render `w#` in the tape alphabet of `verifierTM M`. Typed as
`(verifierTM M).Γ`, not as `VerifierTape`, so later configuration
equalities do not fight the unfolding of the `Γ` field. -/
def inputWord (M : TuringMachine σ) (w : List σ) : List (verifierTM M).Γ :=
  (emptyCert w).map (verifierTM M).embed

theorem inputWord_length (M : TuringMachine σ) (w : List σ) :
    (inputWord M w).length = w.length + 1 := by
  simp [inputWord, emptyCert_length]

theorem verifierTM_embed_apply (M : TuringMachine σ)
    (a : CheckAlpha σ Unit) :
    (verifierTM M).embed a = VerifierTape.input a :=
  rfl

theorem inputWord_eq (M : TuringMachine σ) (w : List σ) :
    inputWord M w =
      w.map (fun a => (verifierTM M).embed (.inl a)) ++
        [(verifierTM M).embed .sep] := by
  simp only [inputWord, emptyCert_eq, List.map_append, List.map_map,
    List.map_cons, List.map_nil]
  rfl

theorem inputWord_take (M : TuringMachine σ) (w : List σ) (i : ℕ)
    (hi : i ≤ w.length) :
    (inputWord M w).take i =
      (w.take i).map (fun a => (verifierTM M).embed (.inl a)) := by
  have hlen : i ≤ (w.map (fun a => (verifierTM M).embed (.inl a))).length := by
    simpa [List.length_map] using hi
  rw [inputWord_eq, List.take_append_of_le_length hlen, List.map_take]

theorem inputWord_drop (M : TuringMachine σ) (w : List σ) (i : ℕ)
    (hi : i ≤ w.length) :
    (inputWord M w).drop i =
      (w.drop i).map (fun a => (verifierTM M).embed (.inl a)) ++
        [(verifierTM M).embed .sep] := by
  have hlen : i ≤ (w.map (fun a => (verifierTM M).embed (.inl a))).length := by
    simpa [List.length_map] using hi
  rw [inputWord_eq, List.drop_append_of_le_length hlen, List.map_drop]

theorem inputWord_drop_cons (M : TuringMachine σ) (w : List σ) {i : ℕ}
    (hi : i < w.length) :
    (inputWord M w).drop i =
      (verifierTM M).embed (.inl w[i]) :: (inputWord M w).drop (i + 1) := by
  rw [inputWord_drop M w i (Nat.le_of_lt hi),
      inputWord_drop M w (i + 1) (Nat.succ_le_of_lt hi),
      List.drop_eq_getElem_cons hi, List.map_cons, List.cons_append]

theorem inputWord_take_succ (M : TuringMachine σ) (w : List σ) {i : ℕ}
    (hi : i < w.length) :
    (inputWord M w).take (i + 1) =
      (inputWord M w).take i ++ [(verifierTM M).embed (.inl w[i])] := by
  rw [inputWord_take M w (i + 1) (Nat.succ_le_of_lt hi),
      inputWord_take M w i (Nat.le_of_lt hi),
      List.take_succ_eq_append_getElem hi, List.map_append, List.map_cons,
      List.map_nil]

theorem init_emptyCert (M : TuringMachine σ) (w : List σ) :
    init (verifierTM M) (emptyCert w) =
      { leftRev := []
        state := .scan
        right := inputWord M w
        right_ne := by simp [inputWord, emptyCert_ne_nil] } := by
  unfold init
  split_ifs with h
  · exact (emptyCert_ne_nil w h).elim
  · simp [inputWord, verifierTM_q0]

theorem run_succ_of_not_halting {τ : Type} [DecidableEq τ] [Fintype τ]
    (M : TuringMachine τ) (z : List τ) (n : ℕ)
    (h : ¬ (run M z n).IsHalting) :
    run M z (n + 1) = step M (run M z n) h := by
  simp [run, h]

theorem scanned_eq_of_right_cons {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) {s : M.Γ} {y : List M.Γ}
    (h : c.right = s :: y) : c.scanned = s := by
  unfold Config.scanned
  simp [h]

/-- After `i ≤ |w|` steps of scanning a well-formed `w#`, the machine is still
in `scan`, the tape is unchanged, and the head is on the `i`-th symbol. -/
theorem run_scan (M : TuringMachine σ) (w : List σ) :
    ∀ i, i ≤ w.length →
      (run (verifierTM M) (emptyCert w) i).state = .scan ∧
      (run (verifierTM M) (emptyCert w) i).leftRev =
        ((inputWord M w).take i).reverse ∧
      (run (verifierTM M) (emptyCert w) i).right =
        (inputWord M w).drop i := by
  intro i
  induction i with
  | zero =>
      intro _
      change
        (init (verifierTM M) (emptyCert w)).state = .scan ∧
        (init (verifierTM M) (emptyCert w)).leftRev =
          ((inputWord M w).take 0).reverse ∧
        (init (verifierTM M) (emptyCert w)).right =
          (inputWord M w).drop 0
      rw [init_emptyCert]
      exact ⟨rfl, rfl, rfl⟩
  | succ i ih =>
      intro hi
      have hi' : i ≤ w.length := Nat.le_of_succ_le hi
      have hi_lt : i < w.length := Nat.lt_of_succ_le hi
      obtain ⟨hs, hl, hr⟩ := ih hi'
      have hnh : ¬ (run (verifierTM M) (emptyCert w) i).IsHalting :=
        not_isHalting_scan M _ hs
      have hrun := run_succ_of_not_halting (verifierTM M) (emptyCert w) i hnh
      have hsym : (run (verifierTM M) (emptyCert w) i).scanned =
          (verifierTM M).embed (.inl w[i]) :=
        scanned_eq_of_right_cons _ (hr.trans (inputWord_drop_cons M w hi_lt))
      have htail : (run (verifierTM M) (emptyCert w) i).right.tail ≠ [] := by
        have hne : (inputWord M w).drop (i + 1) ≠ [] := by
          have : 0 < ((inputWord M w).drop (i + 1)).length := by
            rw [List.length_drop, inputWord_length]
            omega
          exact List.ne_nil_of_length_pos this
        rw [hr, inputWord_drop_cons M w hi_lt, List.tail_cons]
        exact hne
      have hstep :=
        step_scan_inl (M := M) (run (verifierTM M) (emptyCert w) i) hnh hs
          hsym htail
      refine ⟨?_, ?_, ?_⟩
      · rw [hrun, hstep]
      · have hleft :
            (run (verifierTM M) (emptyCert w) (i + 1)).leftRev =
              ((inputWord M w).take (i + 1)).reverse := by
          rw [hrun, hstep, hl, inputWord_take_succ M w hi_lt,
            List.reverse_append, List.reverse_singleton]
          rfl
        exact hleft
      · have hright :
            (run (verifierTM M) (emptyCert w) (i + 1)).right =
              (inputWord M w).drop (i + 1) := by
          rw [hrun, hstep]
          change (run (verifierTM M) (emptyCert w) i).right.tail
            = (inputWord M w).drop (i + 1)
          rw [hr, inputWord_drop_cons M w hi_lt]
          rfl
        exact hright


/-- Work-tape symbol, typed as `(verifierTM M).Γ`. -/
def workSym (M : TuringMachine σ) (γ : M.Γ) : (verifierTM M).Γ :=
  VerifierTape.work γ

theorem workSym_blank (M : TuringMachine σ) :
    workSym M M.blank = (verifierTM M).blank :=
  rfl

def workWord (M : TuringMachine σ) (w : List σ) : List (verifierTM M).Γ :=
  w.map (fun a => workSym M (M.embed a))

theorem Config.ext {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} {c₁ c₂ : Config M}
    (h₁ : c₁.leftRev = c₂.leftRev) (h₂ : c₁.state = c₂.state)
    (h₃ : c₁.right = c₂.right) : c₁ = c₂ := by
  cases c₁; cases c₂
  cases h₁; cases h₂; cases h₃
  rfl

theorem step_afterSep_blank (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting)
    (hs : c.state = .afterSep)
    (hsym : c.scanned = (verifierTM M).blank)
    {a : (verifierTM M).Γ} {x' : List (verifierTM M).Γ}
    (hleft : c.leftRev = a :: x') :
    step (verifierTM M) c hnh =
      { leftRev := x'
        state := .rewind
        right := a :: (verifierTM M).blank :: c.right.tail
        right_ne := by simp } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.rewind, (verifierTM M).blank, .left) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    simp [verifierDelta, verifierTM_blank]
    rfl
  rw [step_eq_applyDelta, hδ]
  exact applyDelta_left (M := verifierTM M) c hleft

theorem step_rewind_sep_left (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting)
    (hs : c.state = .rewind)
    (hsym : c.scanned = (verifierTM M).embed .sep)
    {a : (verifierTM M).Γ} {x' : List (verifierTM M).Γ}
    (hleft : c.leftRev = a :: x') :
    step (verifierTM M) c hnh =
      { leftRev := x'
        state := .rewind
        right := a :: workSym M M.blank :: c.right.tail
        right_ne := by simp } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.rewind, workSym M M.blank, .left) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    simp [verifierDelta, verifierTM_embed_apply, workSym]
    rfl
  rw [step_eq_applyDelta, hδ]
  exact applyDelta_left (M := verifierTM M) c hleft

theorem step_rewind_sep_end (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting)
    (hs : c.state = .rewind)
    (hsym : c.scanned = (verifierTM M).embed .sep)
    (hleft : c.leftRev = []) :
    step (verifierTM M) c hnh =
      { leftRev := []
        state := .rewind
        right := (verifierTM M).blank :: workSym M M.blank :: c.right.tail
        right_ne := by simp } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.rewind, workSym M M.blank, .left) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    simp [verifierDelta, verifierTM_embed_apply, workSym]
    rfl
  rw [step_eq_applyDelta, hδ]
  simpa [workSym_blank] using applyDelta_left_end (M := verifierTM M) c hleft

theorem step_rewind_inl_left (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting) {b : σ}
    (hs : c.state = .rewind)
    (hsym : c.scanned = (verifierTM M).embed (.inl b))
    {a : (verifierTM M).Γ} {x' : List (verifierTM M).Γ}
    (hleft : c.leftRev = a :: x') :
    step (verifierTM M) c hnh =
      { leftRev := x'
        state := .rewind
        right := a :: workSym M (M.embed b) :: c.right.tail
        right_ne := by simp } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.rewind, workSym M (M.embed b), .left) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    simp [verifierDelta, verifierTM_embed_apply, workSym]
    rfl
  rw [step_eq_applyDelta, hδ]
  exact applyDelta_left (M := verifierTM M) c hleft

theorem step_rewind_inl_end (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting) {b : σ}
    (hs : c.state = .rewind)
    (hsym : c.scanned = (verifierTM M).embed (.inl b))
    (hleft : c.leftRev = []) :
    step (verifierTM M) c hnh =
      { leftRev := []
        state := .rewind
        right := (verifierTM M).blank :: workSym M (M.embed b) :: c.right.tail
        right_ne := by simp } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.rewind, workSym M (M.embed b), .left) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    simp [verifierDelta, verifierTM_embed_apply, workSym]
    rfl
  rw [step_eq_applyDelta, hδ]
  simpa [workSym_blank] using applyDelta_left_end (M := verifierTM M) c hleft

theorem step_rewind_work (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting) {γ : M.Γ}
    (hs : c.state = .rewind)
    (hsym : c.scanned = workSym M γ)
    (htail : c.right.tail ≠ []) :
    step (verifierTM M) c hnh =
      { leftRev := (verifierTM M).blank :: c.leftRev
        state := .sim M.q0
        right := c.right.tail
        right_ne := htail } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.sim M.q0, workSym M M.blank, .right) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    simp [verifierDelta, workSym]
    rfl
  rw [step_eq_applyDelta, hδ]
  simpa [workSym_blank] using applyDelta_right (M := verifierTM M) c htail

theorem run_at_sep (M : TuringMachine σ) (w : List σ) :
    (run (verifierTM M) (emptyCert w) w.length).state = .scan ∧
    (run (verifierTM M) (emptyCert w) w.length).leftRev =
      (w.map (fun a => (verifierTM M).embed (.inl a))).reverse ∧
    (run (verifierTM M) (emptyCert w) w.length).right =
      [(verifierTM M).embed .sep] := by
  obtain ⟨hs, hl, hr⟩ := run_scan M w w.length le_rfl
  refine ⟨hs, ?_, ?_⟩
  · rw [hl, inputWord_take M w w.length le_rfl, List.take_length]
  · rw [hr, inputWord_drop M w w.length le_rfl, List.drop_length,
      List.map_nil, List.nil_append]

theorem run_scan_sep (M : TuringMachine σ) (w : List σ) :
    (run (verifierTM M) (emptyCert w) (w.length + 1)).state = .afterSep ∧
    (run (verifierTM M) (emptyCert w) (w.length + 1)).leftRev =
      (verifierTM M).embed .sep ::
        (w.map (fun a => (verifierTM M).embed (.inl a))).reverse ∧
    (run (verifierTM M) (emptyCert w) (w.length + 1)).right =
      [(verifierTM M).blank] := by
  obtain ⟨hs, hl, hr⟩ := run_at_sep M w
  have hnh : ¬ (run (verifierTM M) (emptyCert w) w.length).IsHalting :=
    not_isHalting_scan M _ hs
  have hrun :=
    run_succ_of_not_halting (verifierTM M) (emptyCert w) w.length hnh
  have hsym : (run (verifierTM M) (emptyCert w) w.length).scanned =
      (verifierTM M).embed .sep :=
    scanned_eq_of_right_cons _ (by rw [hr])
  have htail : (run (verifierTM M) (emptyCert w) w.length).right.tail = [] := by
    rw [hr]; simp
  have hstep :=
    step_scan_sep (M := M) (run (verifierTM M) (emptyCert w) w.length)
      hnh hs hsym htail
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, hstep]
  · rw [hrun, hstep, hl]
  · rw [hrun, hstep]

theorem run_afterSep (M : TuringMachine σ) (w : List σ) :
    (run (verifierTM M) (emptyCert w) (w.length + 2)).state = .rewind ∧
    (run (verifierTM M) (emptyCert w) (w.length + 2)).leftRev =
      (w.map (fun a => (verifierTM M).embed (.inl a))).reverse ∧
    (run (verifierTM M) (emptyCert w) (w.length + 2)).right =
      [(verifierTM M).embed .sep, (verifierTM M).blank] := by
  obtain ⟨hs, hl, hr⟩ := run_scan_sep M w
  have hnh : ¬ (run (verifierTM M) (emptyCert w) (w.length + 1)).IsHalting :=
    not_isHalting_afterSep M _ hs
  have hrun :=
    run_succ_of_not_halting (verifierTM M) (emptyCert w) (w.length + 1) hnh
  have hsym : (run (verifierTM M) (emptyCert w) (w.length + 1)).scanned =
      (verifierTM M).blank :=
    scanned_eq_of_right_cons _ (by rw [hr])
  have hleft :
      (run (verifierTM M) (emptyCert w) (w.length + 1)).leftRev =
        (verifierTM M).embed .sep ::
          (w.map (fun a => (verifierTM M).embed (.inl a))).reverse := hl
  have hstep :=
    step_afterSep_blank (M := M)
      (run (verifierTM M) (emptyCert w) (w.length + 1)) hnh hs hsym hleft
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, hstep]
  · rw [hrun, hstep]
  · rw [hrun, hstep, hr]
    simp
    rfl


theorem map_embed_inl_reverse_cons (M : TuringMachine σ) (w : List σ)
    (h : w ≠ []) :
    (w.map (fun a => (verifierTM M).embed (.inl a))).reverse =
      (verifierTM M).embed (.inl (w.getLast h)) ::
        (w.dropLast.map (fun a => (verifierTM M).embed (.inl a))).reverse := by
  refine (congrArg
      (fun l => (l.map (fun a => (verifierTM M).embed (.inl a))).reverse)
      (List.dropLast_append_getLast h).symm).trans ?_
  rw [List.map_append, List.map_singleton, List.reverse_append,
    List.reverse_singleton, List.singleton_append]

theorem run_rewind_after_sep_nil (M : TuringMachine σ) :
    (run (verifierTM M) (emptyCert ([] : List σ)) 3).state = .rewind ∧
    (run (verifierTM M) (emptyCert ([] : List σ)) 3).leftRev = [] ∧
    (run (verifierTM M) (emptyCert ([] : List σ)) 3).right =
      [(verifierTM M).blank, (verifierTM M).blank, (verifierTM M).blank] := by
  obtain ⟨hs, hl, hr⟩ := run_afterSep M ([] : List σ)
  simp only [List.length_nil, Nat.zero_add] at hs hl hr
  have hnh : ¬ (run (verifierTM M) (emptyCert ([] : List σ)) 2).IsHalting :=
    not_isHalting_rewind M _ hs
  have hrun :=
    run_succ_of_not_halting (verifierTM M) (emptyCert ([] : List σ)) 2 hnh
  have hsym : (run (verifierTM M) (emptyCert ([] : List σ)) 2).scanned =
      (verifierTM M).embed .sep :=
    scanned_eq_of_right_cons _ (by rw [hr])
  have hleft : (run (verifierTM M) (emptyCert ([] : List σ)) 2).leftRev = [] := by
    simpa using hl
  have hstep :=
    step_rewind_sep_end (M := M)
      (run (verifierTM M) (emptyCert ([] : List σ)) 2) hnh hs hsym hleft
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, hstep]
  · rw [hrun, hstep]
  · rw [hrun, hstep, hr]
    simp
    rfl

theorem run_rewind_after_sep_ne (M : TuringMachine σ) (w : List σ) (hw : w ≠ []) :
    (run (verifierTM M) (emptyCert w) (w.length + 3)).state = .rewind ∧
    (run (verifierTM M) (emptyCert w) (w.length + 3)).leftRev =
      (w.dropLast.map (fun a => (verifierTM M).embed (.inl a))).reverse ∧
    (run (verifierTM M) (emptyCert w) (w.length + 3)).right =
      (verifierTM M).embed (.inl (w.getLast hw)) ::
        [(verifierTM M).blank, (verifierTM M).blank] := by
  obtain ⟨hs, hl, hr⟩ := run_afterSep M w
  have hnh : ¬ (run (verifierTM M) (emptyCert w) (w.length + 2)).IsHalting :=
    not_isHalting_rewind M _ hs
  have hrun :=
    run_succ_of_not_halting (verifierTM M) (emptyCert w) (w.length + 2) hnh
  have hsym : (run (verifierTM M) (emptyCert w) (w.length + 2)).scanned =
      (verifierTM M).embed .sep :=
    scanned_eq_of_right_cons _ (by rw [hr])
  have hleft :
      (run (verifierTM M) (emptyCert w) (w.length + 2)).leftRev =
        (verifierTM M).embed (.inl (w.getLast hw)) ::
          (w.dropLast.map (fun a => (verifierTM M).embed (.inl a))).reverse := by
    rw [hl, map_embed_inl_reverse_cons M w hw]
  have hstep :=
    step_rewind_sep_left (M := M)
      (run (verifierTM M) (emptyCert w) (w.length + 2)) hnh hs hsym hleft
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun, hstep]
  · rw [hrun, hstep]
  · rw [hrun, hstep, hr]
    simp [workSym_blank]
    try rfl


theorem getElem_of_eq (w : List σ) {i j : ℕ} (h : i = j)
    (hi : i < w.length) (hj : j < w.length) : w[i] = w[j] := by
  subst h
  rfl

theorem workWord_eq_cons (M : TuringMachine σ) {w : List σ} {i : ℕ}
    (hi : i < w.length) :
    workWord M (w.drop i) =
      workSym M (M.embed w[i]) :: workWord M (w.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, workWord, List.map_cons]
  rfl

theorem idx_lt {n j : ℕ} (hj : j < n) : n - 1 - j < n := by
  omega

theorem run_rewind_pos (M : TuringMachine σ) (w : List σ) :
    ∀ j (hj : j < w.length),
      (run (verifierTM M) (emptyCert w) (w.length + 3 + j)).state = .rewind ∧
      (run (verifierTM M) (emptyCert w) (w.length + 3 + j)).leftRev =
        List.reverse ((w.take (w.length - 1 - j)).map
          (fun a => (verifierTM M).embed (.inl a))) ∧
      (run (verifierTM M) (emptyCert w) (w.length + 3 + j)).right =
        (verifierTM M).embed (.inl (w[w.length - 1 - j]'(idx_lt hj))) ::
          (workWord M (w.drop (w.length - j)) ++
            [(verifierTM M).blank, (verifierTM M).blank]) := by
  intro j
  induction j with
  | zero =>
      intro hj
      have hw : w ≠ [] := List.ne_nil_of_length_pos hj
      obtain ⟨hs, hl, hr⟩ := run_rewind_after_sep_ne M w hw
      have htime : w.length + 3 + 0 = w.length + 3 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [htime]; exact hs
      · rw [htime, hl, List.dropLast_eq_take]; simp
      · rw [htime, hr, List.getLast_eq_getElem]
        simp [workWord]
  | succ j ih =>
      intro hj
      have hj' : j < w.length := Nat.lt_of_succ_lt hj
      obtain ⟨hs, hl, hr⟩ := ih hj'
      have hnh : ¬ (run (verifierTM M) (emptyCert w)
          (w.length + 3 + j)).IsHalting :=
        not_isHalting_rewind M _ hs
      have hrun :=
        run_succ_of_not_halting (verifierTM M) (emptyCert w)
          (w.length + 3 + j) hnh
      have hidx : w.length - 1 - j < w.length := by omega
      have hsym : (run (verifierTM M) (emptyCert w)
          (w.length + 3 + j)).scanned =
          (verifierTM M).embed (.inl (w[w.length - 1 - j]'(by omega))) :=
        scanned_eq_of_right_cons _ (by rw [hr])
      have hleft :
          (run (verifierTM M) (emptyCert w) (w.length + 3 + j)).leftRev =
            (verifierTM M).embed (.inl (w[w.length - 1 - (j + 1)]'(by omega))) ::
              List.reverse ((w.take (w.length - 1 - (j + 1))).map
                (fun a => (verifierTM M).embed (.inl a))) := by
        rw [hl]
        have hi : w.length - 1 - (j + 1) < w.length := by omega
        have htake :
            w.take (w.length - 1 - j) =
              w.take (w.length - 1 - (j + 1)) ++
                [w[w.length - 1 - (j + 1)]'(by omega)] := by
          have : w.length - 1 - j = (w.length - 1 - (j + 1)) + 1 := by omega
          rw [this, List.take_succ_eq_append_getElem hi]
        rw [htake, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
      have hstep :=
        step_rewind_inl_left (M := M)
          (run (verifierTM M) (emptyCert w) (w.length + 3 + j))
          hnh (b := w[w.length - 1 - j]'(by omega)) hs hsym hleft
      refine ⟨?_, ?_, ?_⟩
      · rw [show w.length + 3 + (j + 1) = (w.length + 3 + j) + 1 from rfl,
          hrun, hstep]
      · rw [show w.length + 3 + (j + 1) = (w.length + 3 + j) + 1 from rfl,
          hrun, hstep]
      · have hright :
            (run (verifierTM M) (emptyCert w) (w.length + 3 + (j + 1))).right =
              (verifierTM M).embed (.inl (w[w.length - 1 - (j + 1)]'(by omega))) ::
                (workWord M (w.drop (w.length - (j + 1))) ++
                  [(verifierTM M).blank, (verifierTM M).blank]) := by
          rw [show w.length + 3 + (j + 1) = (w.length + 3 + j) + 1 from rfl,
            hrun]
          have hsright :
              (step (verifierTM M)
                (run (verifierTM M) (emptyCert w) (w.length + 3 + j)) hnh).right =
                (verifierTM M).embed (.inl (w[w.length - 1 - (j + 1)]'(by omega))) ::
                  workSym M (M.embed (w[w.length - 1 - j]'(by omega))) ::
                    (run (verifierTM M) (emptyCert w)
                      (w.length + 3 + j)).right.tail := by
            rw [hstep]
          rw [hsright, hr, List.tail_cons]
          have hdrop :
              workWord M (w.drop (w.length - (j + 1))) =
                workSym M (M.embed (w[w.length - 1 - j]'(by omega))) ::
                  workWord M (w.drop (w.length - j)) := by
            have heq : w.length - (j + 1) = w.length - 1 - j := by omega
            have hsucc : w.length - 1 - j + 1 = w.length - j := by omega
            rw [heq]
            simpa [hsucc] using
              workWord_eq_cons M (w := w) (i := w.length - 1 - j) (by omega)
          rw [hdrop, List.cons_append]
        exact hright

theorem run_rewind_zero (M : TuringMachine σ) (w : List σ) :
    (run (verifierTM M) (emptyCert w) (2 * w.length + 3)).state = .rewind ∧
    (run (verifierTM M) (emptyCert w) (2 * w.length + 3)).leftRev = [] ∧
    (run (verifierTM M) (emptyCert w) (2 * w.length + 3)).right =
      (verifierTM M).blank ::
        (workWord M w ++
          [(verifierTM M).blank, (verifierTM M).blank]) := by
  rcases eq_or_ne w ([] : List σ) with hw | hw
  · subst hw
    simpa [workWord] using run_rewind_after_sep_nil M
  · have hlenpos : 0 < w.length := List.length_pos_of_ne_nil hw
    have hj : w.length - 1 < w.length := by omega
    obtain ⟨hs, hl, hr⟩ := run_rewind_pos M w (w.length - 1) hj
    have htime : 2 * w.length + 3 = (w.length + 3 + (w.length - 1)) + 1 := by
      omega
    have htime0 : w.length + 3 + (w.length - 1) = 2 * w.length + 2 := by omega
    have hnh : ¬ (run (verifierTM M) (emptyCert w)
        (w.length + 3 + (w.length - 1))).IsHalting :=
      not_isHalting_rewind M _ hs
    have hrun :=
      run_succ_of_not_halting (verifierTM M) (emptyCert w)
        (w.length + 3 + (w.length - 1)) hnh
    have hright0 :
        (run (verifierTM M) (emptyCert w)
          (w.length + 3 + (w.length - 1))).right =
          (verifierTM M).embed (.inl (w[0]'(by omega))) ::
            (workWord M (w.drop 1) ++
              [(verifierTM M).blank, (verifierTM M).blank]) := by
      have i0 : w.length - 1 - (w.length - 1) = 0 := by omega
      have i1 : w.length - (w.length - 1) = 1 := by omega
      convert hr
      · exact i0.symm
      · rw [i1]
    have hsym : (run (verifierTM M) (emptyCert w)
        (w.length + 3 + (w.length - 1))).scanned =
        (verifierTM M).embed (.inl (w[0]'(by omega))) :=
      scanned_eq_of_right_cons _ hright0
    have hleft : (run (verifierTM M) (emptyCert w)
        (w.length + 3 + (w.length - 1))).leftRev = [] := by
      rw [hl]
      have : w.length - 1 - (w.length - 1) = 0 := by omega
      simp [this]
    have hstep :=
      step_rewind_inl_end (M := M)
        (run (verifierTM M) (emptyCert w) (w.length + 3 + (w.length - 1)))
        hnh (b := w[0]'(by omega)) hs hsym hleft
    refine ⟨?_, ?_, ?_⟩
    · rw [htime, hrun, hstep]
    · rw [htime, hrun, hstep]
    · have hright :
          (run (verifierTM M) (emptyCert w) (2 * w.length + 3)).right =
            (verifierTM M).blank ::
              (workWord M w ++
                [(verifierTM M).blank, (verifierTM M).blank]) := by
        rw [htime, hrun]
        have hsright :
            (step (verifierTM M)
              (run (verifierTM M) (emptyCert w)
                (w.length + 3 + (w.length - 1))) hnh).right =
              (verifierTM M).blank ::
                workSym M (M.embed (w[0]'(by omega))) ::
                  (run (verifierTM M) (emptyCert w)
                    (w.length + 3 + (w.length - 1))).right.tail := by
          rw [hstep]
        rw [hsright, hright0, List.tail_cons]
        have hw0 : workWord M w =
            workSym M (M.embed (w[0]'(by omega))) :: workWord M (w.drop 1) :=
          workWord_eq_cons M (i := 0) hlenpos
        rw [hw0, List.cons_append]
      exact hright

/-- After the `2*|w|+4`-step preamble, the verifier is in `sim M.q0`
with `M`'s input written as work-symbols, plus one leading and two
trailing work-blanks. -/
theorem run_preamble (M : TuringMachine σ) (w : List σ) :
    (run (verifierTM M) (emptyCert w) (2 * w.length + 4)).state = .sim M.q0 ∧
    (run (verifierTM M) (emptyCert w) (2 * w.length + 4)).leftRev =
      [(verifierTM M).blank] ∧
    (run (verifierTM M) (emptyCert w) (2 * w.length + 4)).right =
      workWord M w ++
        [(verifierTM M).blank, (verifierTM M).blank] := by
  obtain ⟨hs, hl, hr⟩ := run_rewind_zero M w
  have htime : 2 * w.length + 4 = (2 * w.length + 3) + 1 := by omega
  have hnh : ¬ (run (verifierTM M) (emptyCert w)
      (2 * w.length + 3)).IsHalting :=
    not_isHalting_rewind M _ hs
  have hrun :=
    run_succ_of_not_halting (verifierTM M) (emptyCert w)
      (2 * w.length + 3) hnh
  have hsym : (run (verifierTM M) (emptyCert w)
      (2 * w.length + 3)).scanned = workSym M M.blank :=
    scanned_eq_of_right_cons _ (by rw [hr, workSym_blank])
  have htail : (run (verifierTM M) (emptyCert w)
      (2 * w.length + 3)).right.tail ≠ [] := by
    rw [hr, List.tail_cons]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hstep :=
    step_rewind_work (M := M)
      (run (verifierTM M) (emptyCert w) (2 * w.length + 3))
      hnh (γ := M.blank) hs hsym htail
  refine ⟨?_, ?_, ?_⟩
  · rw [htime, hrun, hstep]
  · rw [htime, hrun, hstep, hl]
  · have hright :
        (run (verifierTM M) (emptyCert w) (2 * w.length + 4)).right =
          workWord M w ++
            [(verifierTM M).blank, (verifierTM M).blank] := by
      rw [htime, hrun]
      have hsright :
          (step (verifierTM M)
            (run (verifierTM M) (emptyCert w) (2 * w.length + 3)) hnh).right =
            (run (verifierTM M) (emptyCert w) (2 * w.length + 3)).right.tail := by
        rw [hstep]
      rw [hsright, hr, List.tail_cons]
    exact hright

end Env
