/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular multi-tape → single-tape layout (Milestone C, module 1)

Frontier's `MultiTapeTM k` is simulated, in the classical construction, by a single
tape whose cells are *k-track columns*: at each integer position the cell stores
the k work-tape symbols and k head marks. One multi-tape step is then a scan of
the used window, of length `O(S)` if every head and every non-blank cell lies in
`[-S, S]`. Starting from the official initial configuration, `n` steps stay
inside the window `n`, so the total scan budget is quadratic in the multi-tape
time, hence polynomial when that time is.

This file proves the data-level layout, the functional one-step update (agreeing
with `Action.apply` on the work tapes), the window expansion, and the polynomial
growth of the scan budget. It does **not** yet construct a `SingleTapeTM` that
performs those scans, nor prove `ComputesInTimeAndSpace` / `ComputableInPolyTime`
transfer. Those remaining lemmas are named in the module docstring below and are
not claimed as theorems in this file.

## Proved in this file

* `TrackCell`, `encodeColumn` / decode, unique head marks.
* `applyWork` agrees with `Action.apply` on `workTapes` and `workTapePos`.
* `InWindow` is preserved with increment `+1`; from `Cfg.init`, `n` steps
  lie in the window `n`.
* `simTime` is a quadratic scan budget. If the official time is bounded by
  `c * (n+1)^d`, then `simTime` is bounded by `(16c²+14c+4) * (n+1)^{2d}`
  (`simTime_le_of_pow_bound`). The wrapper through cslib's
  `PolynomiallyBounded` lives in `PCNPBridge/ToSingleTapeBound.lean` and is not
  imported by the `PCNP` target: `PolynomialBound` pulls Mathlib analysis,
  which overflows this machine's memory during `leanchecker` replay.

## Not yet proved

* `toSingleTapeTM`: a cslib `SingleTapeTM` whose alphabet is `TrackCell k Symbol`
  (plus finitely many markers) and which implements the scan/update/return
  cycle, a preamble that writes the initial head marks, and a postamble that
  emits the output word.
* Agreement of that machine with `tm.Computes` / `ComputesInTimeAndSpace`
  within time `simTime t t` (plus a linear preamble/postamble).
* Transfer of `ComputableInPolyTime` from `MultiTapeTM k` to a single-tape
  (or, via `ofSingleTapeTM`, back to a 1-work-tape multi-tape) decider.
-/

namespace Env.MultiToSingle

open Turing Cslib

variable {k : ℕ} {Symbol State : Type*}

/-- One column of the stacked-track layout: the symbols of all `k` work tapes
at a common integer position, together with a head mark on each track. -/
structure TrackCell (k : ℕ) (Symbol : Type*) where
  symbols : Fin k → Option Symbol
  heads : Fin k → Bool
  deriving DecidableEq, Repr, Inhabited

def trackCellEquiv (k : ℕ) (Symbol : Type*) :
    TrackCell k Symbol ≃ ((Fin k → Option Symbol) × (Fin k → Bool)) where
  toFun c := (c.symbols, c.heads)
  invFun p := ⟨p.1, p.2⟩
  left_inv := by intro c; cases c; rfl
  right_inv := by intro p; cases p; rfl

instance {k : ℕ} {Symbol : Type*} [Fintype Symbol] [DecidableEq Symbol] :
    Fintype (TrackCell k Symbol) :=
  Fintype.ofEquiv _ (trackCellEquiv k Symbol).symm

/-- The column at position `z` of work tapes `tapes` with heads `heads`. -/
def encodeColumn (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ)
    (z : ℤ) : TrackCell k Symbol :=
  ⟨fun i => tapes i z, fun i => decide (heads i = z)⟩

@[simp] theorem encodeColumn_symbols (tapes : Fin k → ℤ → Option Symbol)
    (heads : Fin k → ℤ) (z : ℤ) (i : Fin k) :
    (encodeColumn tapes heads z).symbols i = tapes i z :=
  rfl

theorem encodeColumn_heads (tapes : Fin k → ℤ → Option Symbol)
    (heads : Fin k → ℤ) (z : ℤ) (i : Fin k) :
    (encodeColumn tapes heads z).heads i = true ↔ heads i = z := by
  simp [encodeColumn]

theorem encodeColumn_heads_false (tapes : Fin k → ℤ → Option Symbol)
    (heads : Fin k → ℤ) {z : ℤ} {i : Fin k} (h : heads i ≠ z) :
    (encodeColumn tapes heads z).heads i = false := by
  simp [encodeColumn, h]

/-- Recover the work-tape contents from a column function. -/
def decodeTapes (col : ℤ → TrackCell k Symbol) (i : Fin k) (z : ℤ) : Option Symbol :=
  (col z).symbols i

theorem decodeTapes_encodeColumn (tapes : Fin k → ℤ → Option Symbol)
    (heads : Fin k → ℤ) :
    decodeTapes (encodeColumn tapes heads) = tapes := by
  funext i z
  rfl

/-- Each track has its head mark in exactly one column, namely `heads i`. -/
theorem encodeColumn_heads_unique (tapes : Fin k → ℤ → Option Symbol)
    (heads : Fin k → ℤ) (i : Fin k) (z z' : ℤ)
    (hz : (encodeColumn tapes heads z).heads i = true)
    (hz' : (encodeColumn tapes heads z').heads i = true) : z = z' := by
  have h1 : heads i = z := (encodeColumn_heads tapes heads z i).mp hz
  have h2 : heads i = z' := (encodeColumn_heads tapes heads z' i).mp hz'
  exact h1.symm.trans h2

/-- Functional update of the work tapes and heads by a multi-tape work action. -/
def applyWork (a : Fin k → (Option (Option Symbol)) × SignType)
    (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ) :
    (Fin k → ℤ → Option Symbol) × (Fin k → ℤ) :=
  (fun i z =>
      match (a i).1 with
      | none => tapes i z
      | some s => if z = heads i then s else tapes i z,
    fun i => heads i + (a i).2)

theorem applyWork_tapes_none (a : Fin k → (Option (Option Symbol)) × SignType)
    (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ) {i : Fin k}
    (h : (a i).1 = none) (z : ℤ) :
    (applyWork a tapes heads).1 i z = tapes i z := by
  simp [applyWork, h]

theorem applyWork_tapes_write (a : Fin k → (Option (Option Symbol)) × SignType)
    (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ) {i : Fin k}
    {s : Option Symbol} (h : (a i).1 = some s) (z : ℤ) :
    (applyWork a tapes heads).1 i z =
      if z = heads i then s else tapes i z := by
  simp [applyWork, h]

theorem applyWork_heads (a : Fin k → (Option (Option Symbol)) × SignType)
    (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ) (i : Fin k) :
    (applyWork a tapes heads).2 i = heads i + (a i).2 :=
  rfl

/-- The work-tape part of `Action.apply` is exactly `applyWork`. -/
theorem applyWork_eq_action_apply {input : List Symbol}
    (action : Action k Symbol State) (cfg : Cfg k Symbol State input) :
    applyWork action.workTapes cfg.workTapes cfg.workTapePos =
      ((action.apply cfg).workTapes, (action.apply cfg).workTapePos) := by
  refine Prod.ext ?_ ?_
  · funext i z
    unfold applyWork Action.apply
    cases h : (action.workTapes i).1 with
    | none =>
        simp [h]
    | some s =>
        simp [h]
        by_cases hz : z = cfg.workTapePos i
        · subst hz
          simp [Function.update]
        · simp [Function.update, hz]
  · funext i
    rfl

/-- Every head and every non-blank work-tape cell of `cfg` lies in `[-S, S]`. -/
def InWindow {input : List Symbol} (cfg : Cfg k Symbol State input) (S : ℕ) : Prop :=
  (∀ i : Fin k, (cfg.workTapePos i).natAbs ≤ S) ∧
    ∀ i : Fin k, ∀ z : ℤ, cfg.workTapes i z ≠ none → z.natAbs ≤ S

theorem InWindow_init (q₀ : State) (input : List Symbol) :
    InWindow (Cfg.init (k := k) q₀ input) 0 := by
  constructor
  · intro i
    simp [Cfg.init]
  · intro i z hz
    simp [Cfg.init] at hz

theorem natAbs_add_sign (z : ℤ) (s : SignType) :
    (z + s.cast).natAbs ≤ z.natAbs + 1 := by
  have hs : (s.cast : ℤ) = -1 ∨ (s.cast : ℤ) = 0 ∨ (s.cast : ℤ) = 1 := by
    rcases s with _ | _ | _ <;> simp [SignType.cast]
  rcases hs with h | h | h <;> rw [h] <;> omega

/-- One official multi-tape step expands the used window by at most one cell. -/
theorem InWindow_apply {input : List Symbol} (action : Action k Symbol State)
    {cfg : Cfg k Symbol State input} {S : ℕ} (hW : InWindow cfg S) :
    InWindow (action.apply cfg) (S + 1) := by
  constructor
  · intro i
    have hpos := hW.1 i
    have : (action.apply cfg).workTapePos i = cfg.workTapePos i + (action.workTapes i).2 :=
      rfl
    rw [this]
    have := natAbs_add_sign (cfg.workTapePos i) (action.workTapes i).2
    omega
  · intro i z hz
    cases hs : (action.workTapes i).1 with
    | none =>
        have hz0 : cfg.workTapes i z ≠ none := by
          simpa [Action.apply, hs] using hz
        have := hW.2 i z hz0
        omega
    | some s =>
        by_cases hz' : z = cfg.workTapePos i
        · have := hW.1 i
          simpa [hz'] using (by omega : (cfg.workTapePos i).natAbs ≤ S + 1)
        · have hz0 : cfg.workTapes i z ≠ none := by
            simpa [Action.apply, hs, Function.update_of_ne hz'] using hz
          have := hW.2 i z hz0
          omega


/-- Iterate a list of actions, starting from a given configuration. -/
def applyActions {input : List Symbol} (cfg : Cfg k Symbol State input) :
    List (Action k Symbol State) → Cfg k Symbol State input
  | [] => cfg
  | a :: as => applyActions (a.apply cfg) as

theorem applyActions_nil {input : List Symbol} (cfg : Cfg k Symbol State input) :
    applyActions cfg [] = cfg :=
  rfl

theorem applyActions_cons {input : List Symbol} (cfg : Cfg k Symbol State input)
    (a : Action k Symbol State) (as : List (Action k Symbol State)) :
    applyActions cfg (a :: as) = applyActions (a.apply cfg) as :=
  rfl

/-- From a configuration already in the window `S`, `n` further actions stay
inside the window `S + n`. -/
theorem InWindow_applyActions_of {input : List Symbol}
    {cfg : Cfg k Symbol State input} {S : ℕ} (hW : InWindow cfg S)
    (as : List (Action k Symbol State)) :
    InWindow (applyActions cfg as) (S + as.length) := by
  induction as generalizing cfg S with
  | nil =>
      simpa [applyActions] using hW
  | cons a as ih =>
      have h1 : InWindow (a.apply cfg) (S + 1) := InWindow_apply a hW
      have h2 := ih h1
      rw [applyActions_cons, List.length_cons]
      have heq : (S + 1) + as.length = S + (as.length + 1) := by omega
      rwa [← heq]

/-- Starting from `Cfg.init`, `n` official work-tape actions stay inside the
window `n`. -/
theorem InWindow_applyActions_init (q₀ : State) (input : List Symbol)
    (as : List (Action k Symbol State)) :
    InWindow (applyActions (Cfg.init (k := k) q₀ input) as) as.length := by
  simpa using InWindow_applyActions_of (InWindow_init (k := k) q₀ input) as

/-! ### Scan budget -/

/-- Number of columns in the symmetric window `[-S, S]`. -/
def simStepCells (S : ℕ) : ℕ := 2 * S + 1

/-- Conservative per-step scan budget: four full passes over the window
(collect, update left, update right, return) and a constant for end-marker
expansion and turns. The constant is not claimed to be tight; it is only
used as a polynomial upper bound. -/
def simStepTime (S : ℕ) : ℕ := 4 * simStepCells S + 8

/-- Budget for `t` simulated steps that start in a window of size `startWindow`.
Each step is charged the later window `startWindow + t`. -/
def simTime (t startWindow : ℕ) : ℕ :=
  t * simStepTime (startWindow + t) + 2 * startWindow + 4

/-- Budget for the postamble that rewrites the used window of size `W` into
the official output word. -/
def simPostamble (W : ℕ) : ℕ := 4 * simStepCells W + 8

/-- Combined budget on an official input of length `n` and output of length
`m`, after at most `t` official steps. The starting window is `n + 1` so
that it covers the encoded input `[0, n+1]`; after `t` steps the used
region is charged as `n + t + m + 2`. -/
def simBound (t n m : ℕ) : ℕ :=
  simTime t (n + 1) + simPostamble (n + t + m + 2)

theorem simStepTime_eq (S : ℕ) : simStepTime S = 8 * S + 12 := by
  unfold simStepTime simStepCells
  omega

theorem simTime_eq (t S : ℕ) :
    simTime t S = t * (8 * (S + t) + 12) + 2 * S + 4 := by
  unfold simTime
  rw [simStepTime_eq]

/-- When the starting window is at most the running time, the scan budget
is at most `16 t² + 14 t + 4`. -/
theorem simTime_le_quadratic (t : ℕ) :
    simTime t t ≤ 16 * t * t + 14 * t + 4 := by
  rw [simTime_eq]
  have : t * (8 * (t + t) + 12) + 2 * t + 4 = 16 * t * t + 14 * t + 4 := by
    ring
  rw [this]

/-- If the official running time is bounded by `c * (n+1)^d`, the scan budget
is bounded by `(16 * c * c + 14 * c + 4) * (n+1)^{2d}`. This is the
quantitative form of polynomial closure; the named `PolynomiallyBounded`
wrapper is in `PCNPBridge/ToSingleTapeBound.lean`. -/
theorem simTime_le_of_pow_bound {t : ℕ → ℕ} {c d : ℕ}
    (ht : ∀ n, t n ≤ c * (n + 1) ^ d) (n : ℕ) :
    simTime (t n) (t n) ≤ (16 * c * c + 14 * c + 4) * (n + 1) ^ (2 * d) := by
  have ht' : t n ≤ c * (n + 1) ^ d := ht n
  have hquad := simTime_le_quadratic (t n)
  have hpow : t n * t n ≤ (c * (n + 1) ^ d) * (c * (n + 1) ^ d) :=
    Nat.mul_le_mul ht' ht'
  have h16sq : 16 * t n * t n ≤ 16 * (c * (n + 1) ^ d) * (c * (n + 1) ^ d) := by
    have := Nat.mul_le_mul_left 16 hpow
    have e1 : 16 * t n * t n = 16 * (t n * t n) := by ring
    have e2 : 16 * (c * (n + 1) ^ d) * (c * (n + 1) ^ d) =
        16 * ((c * (n + 1) ^ d) * (c * (n + 1) ^ d)) := by ring
    rwa [e1, e2]
  have h14lin : 14 * t n ≤ 14 * (c * (n + 1) ^ d) := Nat.mul_le_mul_left 14 ht'
  have hmid : 16 * t n * t n + 14 * t n + 4 ≤
      16 * (c * (n + 1) ^ d) * (c * (n + 1) ^ d) + 14 * (c * (n + 1) ^ d) + 4 := by
    omega
  have hpowle : (n + 1) ^ d ≤ (n + 1) ^ (2 * d) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hcc : 16 * (c * (n + 1) ^ d) * (c * (n + 1) ^ d) =
      16 * c * c * (n + 1) ^ (2 * d) := by
    have : (n + 1) ^ d * (n + 1) ^ d = (n + 1) ^ (2 * d) := by
      rw [← pow_add, Nat.two_mul]
    ring
  have hlin' : 14 * (c * (n + 1) ^ d) = 14 * c * (n + 1) ^ d := by ring
  have h4 : 4 ≤ 4 * (n + 1) ^ (2 * d) := by
    have : 1 ≤ (n + 1) ^ (2 * d) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  have hlinpow : 14 * c * (n + 1) ^ d ≤ 14 * c * (n + 1) ^ (2 * d) :=
    Nat.mul_le_mul_left _ hpowle
  have hclosed :
      16 * (c * (n + 1) ^ d) * (c * (n + 1) ^ d) + 14 * (c * (n + 1) ^ d) + 4 ≤
        (16 * c * c + 14 * c + 4) * (n + 1) ^ (2 * d) := by
    have hdistrib :
        (16 * c * c + 14 * c + 4) * (n + 1) ^ (2 * d) =
          16 * c * c * (n + 1) ^ (2 * d) + 14 * c * (n + 1) ^ (2 * d) +
            4 * (n + 1) ^ (2 * d) := by
      ring
    rw [hcc, hlin', hdistrib]
    omega
  exact le_trans (le_trans hquad hmid) hclosed

end Env.MultiToSingle
