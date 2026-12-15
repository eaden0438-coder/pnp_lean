/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.Environment
import PCNP.Lemmas
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Polynomial-bound arithmetic for Cook's `n^k + k`

Lemmas that convert between Cook's literal bound `n^k + k` (required for every
`n`, including small values) and looser polynomial majorants that appear when
simulating or composing machines. No Turing-machine construction lives here.
-/

namespace Env

/-- `2^n ≥ n` for every natural number. -/
theorem two_pow_ge_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        n + 1 ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left Nat.one_le_two_pow _
        _ = 2 ^ (n + 1) := by
            rw [← two_mul, pow_succ']

/-- A Cook bound plus an affine term is still majorized by a (larger) Cook bound,
at every input. -/
theorem exists_cookBound_ge_cookBound_add_affine (k a b : ℕ) :
    ∃ k' : ℕ, ∀ n : ℕ, n ^ k + k + a * n + b ≤ n ^ k' + k' := by
  -- `k' ≥ k+1` so that `n^k` and `a*n` both fit inside `n^{k'}` when `n ≥ 2`.
  let k' := k + a + b + 2
  refine ⟨k', fun n => ?_⟩
  have hk'k : k + 1 ≤ k' := by omega
  have hk'2 : 2 ≤ k' := by omega
  have hconst : k + b ≤ k' := by omega
  cases lt_or_ge n 2 with
  | inl hn =>
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · -- n = 0
        have : k + b ≤ k' := hconst
        cases k with
        | zero =>
            -- `0^0 + 0 + b = 1 + b ≤ k'`
            have : 1 + b ≤ k' := by omega
            simpa using this
        | succ k =>
            simpa [Nat.zero_pow (Nat.succ_pos k)] using this
      · -- n = 1: `1 + k + a + b ≤ 1 + k'`
        have : 1 + k + a + b ≤ 1 + k' := by omega
        simpa [one_pow] using this
  | inr hn =>
      have hn2 : 2 ≤ n := hn
      have hpow : n ^ k ≤ n ^ (k' - 1) :=
        pow_le_pow_right' (Nat.one_le_of_lt hn2) (by omega)
      have ha : a * n ≤ n ^ (k' - 1) := by
        -- `a ≤ k'-2 ≤ 2^{k'-2} ≤ n^{k'-2}`, hence `a * n ≤ n^{k'-1}`.
        have ha_le : a ≤ 2 ^ (k' - 2) :=
          (show a ≤ k' - 2 by omega).trans (two_pow_ge_self (k' - 2))
        have hnpow : 2 ^ (k' - 2) ≤ n ^ (k' - 2) :=
          pow_le_pow_left' hn2 _
        have : a ≤ n ^ (k' - 2) := ha_le.trans hnpow
        have hmul : a * n ≤ n ^ (k' - 2) * n :=
          Nat.mul_le_mul_right n this
        have hpow' : n ^ (k' - 2) * n = n ^ (k' - 1) := by
          rw [← pow_succ]
          exact congrArg (n ^ ·) (by omega : (k' - 2).succ = k' - 1)
        rwa [hpow'] at hmul
      have hsum : n ^ k + a * n ≤ n ^ k' := by
        have : n ^ k + a * n ≤ n ^ (k' - 1) + n ^ (k' - 1) :=
          Nat.add_le_add hpow ha
        have htwo : n ^ (k' - 1) + n ^ (k' - 1) = 2 * n ^ (k' - 1) := by ring
        have h2n : 2 * n ^ (k' - 1) ≤ n * n ^ (k' - 1) :=
          Nat.mul_le_mul_right _ hn2
        have hpow' : n * n ^ (k' - 1) = n ^ k' := by
          rw [Nat.mul_comm, ← pow_succ]
          exact congrArg (n ^ ·) (by omega : (k' - 1).succ = k')
        calc
          n ^ k + a * n ≤ n ^ (k' - 1) + n ^ (k' - 1) := this
          _ = 2 * n ^ (k' - 1) := htwo
          _ ≤ n * n ^ (k' - 1) := h2n
          _ = n ^ k' := hpow'
      calc
        n ^ k + k + a * n + b
            = (n ^ k + a * n) + (k + b) := by ring
        _ ≤ n ^ k' + (k + b) := Nat.add_le_add_right hsum _
        _ ≤ n ^ k' + k' := Nat.add_le_add_left hconst _

/-- If `T_M(n)` is bounded by a Cook bound plus an affine term, then `M` runs in
polynomial time in Cook's sense. -/
theorem runsInPolynomialTime_of_TM_le_cookBound_add_affine {σ : Type}
    [DecidableEq σ] [Fintype σ] {M : TuringMachine σ} {k a b : ℕ}
    (h : ∀ n : ℕ, TM M n ≤ ((n ^ k + k + a * n + b : ℕ) : ENat)) :
    RunsInPolynomialTime M := by
  obtain ⟨k', hk'⟩ := exists_cookBound_ge_cookBound_add_affine k a b
  refine ⟨k', fun n => (h n).trans ?_⟩
  exact_mod_cast hk' n

/-- A machine that runs in polynomial time halts on every input. -/
theorem tM_ne_top_of_runsInPolynomialTime {σ : Type} [DecidableEq σ] [Fintype σ]
    {M : TuringMachine σ} (h : RunsInPolynomialTime M) (w : List σ) :
    tM M w ≠ ⊤ := by
  obtain ⟨k, hk⟩ := (RunsInPolynomialTime_iff_forall_input M).1 h
  intro ht
  have : tM M w ≤ ((w.length ^ k + k : ℕ) : ENat) := hk w
  rw [ht] at this
  exact (not_le_of_gt (ENat.natCast_lt_top (w.length ^ k + k))) this

/-- Unfolding the witness of `RunsInPolynomialTime` onto each individual input. -/
theorem tM_le_cookBound_of_runsInPolynomialTime {σ : Type}
    [DecidableEq σ] [Fintype σ] {M : TuringMachine σ}
    (h : RunsInPolynomialTime M) :
    ∃ k : ℕ, ∀ w : List σ, tM M w ≤ ((w.length ^ k + k : ℕ) : ENat) :=
  (RunsInPolynomialTime_iff_forall_input M).1 h

end Env
