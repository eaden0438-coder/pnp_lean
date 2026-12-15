/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Cslib.Foundations.Data.Nat.PolynomialBound
import PCNP.CslibTMOutLang
import PCNP.Encoding

/-!
# Polynomial bounds for the official Outputs postamble

`outBound` of a Cook bound `n^k + k` is polynomially bounded in `n`, and
therefore also as a function of `|encWord σ w|`.
-/

namespace Env

open Cslib

theorem polynomiallyBounded_cookTime (k : ℕ) :
    PolynomiallyBounded (fun n => n ^ k + k) := by
  refine polynomiallyBounded_iff_le.2 ⟨k + 1, k, fun n => ?_⟩
  have hpow : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
  have hone : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hk : k ≤ k * (n + 1) ^ k := Nat.le_mul_of_pos_right _ hone
  calc
    n ^ k + k ≤ (n + 1) ^ k + k * (n + 1) ^ k := Nat.add_le_add hpow hk
    _ = (1 + k) * (n + 1) ^ k := by ring
    _ = (k + 1) * (n + 1) ^ k := by ring

theorem outBound_eq (t n : ℕ) : outBound t n = 9 * t + 8 * n + 44 := by
  unfold outBound
  ring

theorem outBound_mono_right {t n n' : ℕ} (h : n ≤ n') :
    outBound t n ≤ outBound t n' := by
  rw [outBound_eq, outBound_eq]
  omega

/-- `outBound (n^k + k) n` is polynomially bounded in `n`. -/
theorem polynomiallyBounded_outBound_cook (k : ℕ) :
    PolynomiallyBounded (fun n => outBound (n ^ k + k) n) := by
  obtain ⟨c, d, hc⟩ := polynomiallyBounded_iff_le.1 (polynomiallyBounded_cookTime k)
  refine polynomiallyBounded_iff_le.2 ⟨9 * c + 8 + 44, d + 1, fun n => ?_⟩
  have hcook : n ^ k + k ≤ c * (n + 1) ^ d := hc n
  have hn : n ≤ (n + 1) ^ (d + 1) :=
    (Nat.le_succ n).trans (Nat.le_self_pow (Nat.succ_ne_zero d) (n + 1))
  have hpow : (n + 1) ^ d ≤ (n + 1) ^ (d + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ d)
  have h1' : 9 * (n ^ k + k) ≤ 9 * c * (n + 1) ^ (d + 1) :=
    (Nat.mul_le_mul_left 9 hcook).trans
      (by
        have : 9 * (c * (n + 1) ^ d) = 9 * c * (n + 1) ^ d := by ring
        rw [this]
        exact Nat.mul_le_mul_left (9 * c) hpow)
  have h2 : 8 * n ≤ 8 * (n + 1) ^ (d + 1) := Nat.mul_le_mul_left 8 hn
  have h3 : 44 ≤ 44 * (n + 1) ^ (d + 1) :=
    Nat.le_mul_of_pos_right 44 (by exact Nat.pow_pos (Nat.succ_pos n))
  have : outBound (n ^ k + k) n = 9 * (n ^ k + k) + 8 * n + 44 := outBound_eq _ _
  rw [this]
  calc
    9 * (n ^ k + k) + 8 * n + 44
        ≤ 9 * c * (n + 1) ^ (d + 1) + 8 * (n + 1) ^ (d + 1) + 44 * (n + 1) ^ (d + 1) :=
      Nat.add_le_add (Nat.add_le_add h1' h2) h3
    _ = (9 * c + 8 + 44) * (n + 1) ^ (d + 1) := by ring

/-- The official postamble time, measured in the length of `encWord σ w`,
is polynomially bounded. -/
theorem outBound_cook_le_encWord {σ : Type} [Fintype σ] (k : ℕ) (w : List σ) :
    outBound (w.length ^ k + k) w.length ≤
      outBound ((encWord σ w).length ^ k + k) (encWord σ w).length := by
  have hw := length_le_length_encWord (σ := σ) w
  exact (outBound_mono (Nat.add_le_add_right (Nat.pow_le_pow_left hw k) k)).trans
    (outBound_mono_right hw)

end Env
