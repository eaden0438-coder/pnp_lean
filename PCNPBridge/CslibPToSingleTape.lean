/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import CslibFrontier.Computability.Complexity.Classes.P
import PCNP.ToSingleTapeCorrect
import PCNP.Encoding
import PCNPBridge.ToSingleTapeBound

/-!
# Frontier `P` deciders as official single-tape `OutputsWithinTime`

A `ComputableInPolyTime` Boolean decider on `encWord` is realized by a
binary multi-tape machine, which `toSingleTapeTM` simulates with an
explicit polynomial `OutputsWithinTime` bound, measured in `|w|`.

This is the official-output half of the converse membership
`L ∈ Cslib.Complexity.P (encWord σ) → L ∈ Env.P σ`. The remaining
work is a Cook machine over the input alphabet `σ` that writes
`simEncode (encWord σ w)`, simulates that single-tape machine, and
accepts iff the parked output is `simEncodeOutput [true]`.
-/

namespace Env

open Cslib
open Cslib.Encoding
open Turing
open MultiToSingle

variable {σ : Type} [Fintype σ]

theorem encBool_length (b : Bool) : (encBool b).length = 1 :=
  rfl

theorem simBound_le (t n m : ℕ) :
    simBound t n m ≤
      8 * t * t + 8 * t * n + 28 * t + 10 * n + 8 * m + 34 := by
  unfold simBound
  rw [simTime_eq]
  unfold simPostamble simStepCells
  ring_nf
  omega

/-- `simBound` of a polynomially bounded time function, evaluated at a
linear encoding length, is polynomially bounded. -/
theorem polynomiallyBounded_simBound_linear {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (c m0 : ℕ) :
    PolynomiallyBounded fun n => simBound (t (n * c)) (n * c) m0 := by
  obtain ⟨A, d, hA⟩ := polynomiallyBounded_iff_le.1 ht
  let K := A * (c + 1) ^ d
  refine polynomiallyBounded_iff_le.2
      ⟨8 * K * K + 8 * K * (c + 1) + 28 * K + 10 * (c + 1) + 8 * m0 + 34,
        2 * d + 1, fun n => ?_⟩
  have hlin : n * c + 1 ≤ (n + 1) * (c + 1) := by
    calc
      n * c + 1 ≤ n * c + n + c + 1 := by omega
      _ = (n + 1) * (c + 1) := by ring
  have hT : t (n * c) ≤ K * (n + 1) ^ d := by
    calc
      t (n * c) ≤ A * (n * c + 1) ^ d := hA (n * c)
      _ ≤ A * ((n + 1) * (c + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin d)
      _ = A * ((n + 1) ^ d * (c + 1) ^ d) := by rw [Nat.mul_pow]
      _ = K * (n + 1) ^ d := by
        dsimp [K]
        ring
  have hN : n * c ≤ (n + 1) * (c + 1) :=
    calc
      n * c ≤ (n + 1) * c := Nat.mul_le_mul_right _ (Nat.le_succ n)
      _ ≤ (n + 1) * (c + 1) := Nat.mul_le_mul_left _ (Nat.le_succ c)
  have hpow2d : (n + 1) ^ (2 * d) ≤ (n + 1) ^ (2 * d + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _)
  have hpowd : (n + 1) ^ d ≤ (n + 1) ^ (2 * d + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hpowd1 : (n + 1) ^ (d + 1) ≤ (n + 1) ^ (2 * d + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hpow1 : n + 1 ≤ (n + 1) ^ (2 * d + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero (2 * d)) (n + 1)
  have hone : 1 ≤ (n + 1) ^ (2 * d + 1) :=
    Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hTT : 8 * t (n * c) * t (n * c) ≤ 8 * K * K * (n + 1) ^ (2 * d + 1) := by
    have hsq : t (n * c) * t (n * c) ≤
        (K * (n + 1) ^ d) * (K * (n + 1) ^ d) :=
      Nat.mul_le_mul hT hT
    have hsq' : (K * (n + 1) ^ d) * (K * (n + 1) ^ d) =
        K * K * (n + 1) ^ (2 * d) := by ring
    have h8 : 8 * (K * K * (n + 1) ^ (2 * d)) ≤ 8 * (K * K * (n + 1) ^ (2 * d + 1)) :=
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (K * K) hpow2d)
    have := Nat.mul_le_mul_left 8 (hsq.trans_eq hsq')
    convert this.trans h8 using 1 <;> ring
  have hTN : 8 * t (n * c) * (n * c) ≤
      8 * K * (c + 1) * (n + 1) ^ (2 * d + 1) := by
    have : t (n * c) * (n * c) ≤ (K * (n + 1) ^ d) * ((n + 1) * (c + 1)) :=
      Nat.mul_le_mul hT hN
    have heq : (K * (n + 1) ^ d) * ((n + 1) * (c + 1)) =
        K * (c + 1) * (n + 1) ^ (d + 1) := by ring
    have h8 : 8 * (K * (c + 1) * (n + 1) ^ (d + 1)) ≤
        8 * (K * (c + 1) * (n + 1) ^ (2 * d + 1)) :=
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (K * (c + 1)) hpowd1)
    have := Nat.mul_le_mul_left 8 (‹t (n * c) * (n * c) ≤ _›.trans_eq heq)
    convert this.trans h8 using 1 <;> ring
  have hT28 : 28 * t (n * c) ≤ 28 * K * (n + 1) ^ (2 * d + 1) := by
    have := (Nat.mul_le_mul_left 28 hT).trans
      (Nat.mul_le_mul_left 28 (Nat.mul_le_mul_left K hpowd))
    convert this using 1 <;> ring
  have hN10 : 10 * (n * c) ≤ 10 * (c + 1) * (n + 1) ^ (2 * d + 1) :=
    (Nat.mul_le_mul_left 10 hN).trans
      (by
        have : 10 * ((n + 1) * (c + 1)) = 10 * (c + 1) * (n + 1) := by ring
        rw [this]
        exact Nat.mul_le_mul_left (10 * (c + 1)) hpow1)
  have hm : 8 * m0 + 34 ≤ (8 * m0 + 34) * (n + 1) ^ (2 * d + 1) :=
    Nat.le_mul_of_pos_right _ hone
  have hsum := simBound_le (t (n * c)) (n * c) m0
  refine hsum.trans ?_
  have hpush :
      8 * t (n * c) * t (n * c) + 8 * t (n * c) * (n * c) + 28 * t (n * c) +
          10 * (n * c) + 8 * m0 + 34 ≤
        8 * K * K * (n + 1) ^ (2 * d + 1) +
          8 * K * (c + 1) * (n + 1) ^ (2 * d + 1) +
          28 * K * (n + 1) ^ (2 * d + 1) +
          10 * (c + 1) * (n + 1) ^ (2 * d + 1) +
          (8 * m0 + 34) * (n + 1) ^ (2 * d + 1) := by
    have hrest : 8 * m0 + 34 ≤ (8 * m0 + 34) * (n + 1) ^ (2 * d + 1) := hm
    linarith
  refine hpush.trans_eq ?_
  ring

/-- A frontier polynomial-time Boolean decider on `encWord` is realized
by `toSingleTapeTM` with a polynomial official `OutputsWithinTime` bound
in the length of the original word. -/
theorem toSingleTape_encWord_outputs {f : List σ → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f (encWord σ) encBool) :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
      (tm : Turing.MultiTapeTM k Bool State) (bound : ℕ → ℕ),
      PolynomiallyBounded bound ∧
        ∀ w : List σ,
          (toSingleTapeTM tm).OutputsWithinTime
            (simEncode (k := k) (encWord σ w))
            (simEncodeOutput (k := k) (encBool (f w)))
            (bound w.length) := by
  obtain ⟨t, s, ht, _, hcomp⟩ := hf.exists_bounds
  obtain ⟨k, State, hfin, tm, htm⟩ := hcomp
  letI : Fintype State := Fintype.ofFinite State
  letI : DecidableEq State := Classical.decEq State
  refine ⟨k, State, inferInstance, inferInstance, tm,
      fun n => simBound (t (n * encWordWidth σ)) (n * encWordWidth σ) 1,
      polynomiallyBounded_simBound_linear ht (encWordWidth σ) 1, ?_⟩
  intro w
  have hrun := htm w
  have hout := toSingleTapeTM_outputsWithinTime tm hrun
  have htlen : t (encWord σ w).length = t (w.length * encWordWidth σ) := by
    rw [length_encWord]
  simpa [length_encWord, encBool_length, htlen] using hout

end Env
