/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Millennium.PVersusNP.Millennium
import Cslib.Computability.Encoding.Basic
import Cslib.Foundations.Data.Nat.PolynomialBound
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Encoding and polynomial-bound comparisons used by the TM2 ↔ cslib simulation

`finEncodingBoolBool.encode` is definitionally cslib `encBool`. A Mathlib
`Polynomial ℕ` time bound is a cslib `PolynomiallyBounded` function.
Millennium languages (`α → Prop`) are converted to the `Set α` form used
by frontier `P` / `NP`.
-/

open Cslib Computability
open scoped Polynomial

/-- Mathlib `encodeBool` is cslib `encBool`. -/
theorem encodeBool_eq_encBool (b : Bool) :
    encodeBool b = Cslib.Encoding.encBool b :=
  rfl

/-- `finEncodingBoolBool.encode` (the output encoding in
`Millennium.InPolynomialTime`) is cslib `encBool`. -/
theorem finEncodingBoolBool_encode_eq_encBool (b : Bool) :
    finEncodingBoolBool.encode b = Cslib.Encoding.encBool b :=
  rfl

/-- The identity string encoding used by `ClayPVersusNP` is the identity. -/
theorem fin_encoding_string_encode_id {alphabet : Type} [Fintype alphabet]
    (w : List alphabet) :
    (Millennium.fin_encoding_string alphabet).encode w = w :=
  rfl

/-- Convert a Millennium language to the `Set` form used by cslib `P` / `NP`. -/
def Millennium.languageSet {α : Type} (L : Millennium.Language α) : Set α :=
  {a | L a}

@[simp] theorem Millennium.mem_languageSet {α : Type}
    {L : Millennium.Language α} {a : α} :
    a ∈ Millennium.languageSet L ↔ L a :=
  Iff.rfl

/-- Evaluation of a polynomial with natural-number coefficients is bounded
by the sum of its coefficients times `(n + 1)` to the degree. -/
theorem Polynomial.eval_le_sum_coeff_mul_pow (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.sum (fun _ a => a) * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum]
  have hsum :
      ∑ i ∈ p.support, p.coeff i * n ^ i ≤
        ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi' : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp _ hi
    have hpow : n ^ i ≤ (n + 1) ^ p.natDegree :=
      (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) hi')
    exact Nat.mul_le_mul_left _ hpow
  have hfactor :
      ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree =
        (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ p.natDegree :=
    (Finset.sum_mul _ _ _).symm
  exact hsum.trans hfactor.le

/-- A Mathlib `Polynomial ℕ`, evaluated as a time bound, is polynomially
bounded in the cslib sense. -/
theorem polynomiallyBounded_eval (p : Polynomial ℕ) :
    Cslib.PolynomiallyBounded fun n => p.eval n := by
  refine Cslib.polynomiallyBounded_iff_le.mpr
    ⟨p.sum (fun _ a => a), p.natDegree, fun n => ?_⟩
  exact Polynomial.eval_le_sum_coeff_mul_pow p n

open Cslib.Encoding

/-- One-symbol width of `encList (encFintype α)`: the `encFintype` code, doubled
by `delimit`, plus the delimiter bit. This is the same constant as official
`Env.encWordWidth`, restated here so `MillenniumBridge` does not import `PCNP`. -/
def encWordWidth (α : Type) [Fintype α] : ℕ :=
  2 * Nat.clog 2 (Fintype.card α) + 1

theorem encWordWidth_pos (α : Type) [Fintype α] : 0 < encWordWidth α :=
  Nat.succ_pos _

/-- Delimited `encFintype` code of one alphabet symbol. -/
noncomputable def symbolCode (α : Type) [Fintype α] (a : α) : List Bool :=
  delimit (encFintype α a)

theorem length_symbolCode {α : Type} [Fintype α] (a : α) :
    (symbolCode α a).length = encWordWidth α := by
  simp [symbolCode, encWordWidth, length_delimit, length_encFintype]

/-- The `i`-th bit of `symbolCode α a`. -/
noncomputable def symbolCodeBit {α : Type} [Fintype α] (a : α)
    (i : Fin (encWordWidth α)) : Bool :=
  (symbolCode α a)[i.val]'(by rw [length_symbolCode]; exact i.isLt)

theorem encList_encFintype_eq_flatMap_symbolCode {α : Type} [Fintype α] (w : List α) :
    encList (encFintype α) w = w.flatMap (symbolCode α) :=
  rfl

theorem length_encList_encFintype {α : Type} [Fintype α] (w : List α) :
    (encList (encFintype α) w).length = w.length * encWordWidth α := by
  rw [encList_encFintype_eq_flatMap_symbolCode]
  induction w with
  | nil => simp
  | cons a w ih =>
      simp [symbolCode, length_delimit, length_encFintype, encWordWidth, ih,
        Nat.succ_mul]
      ring

theorem length_le_length_encList_encFintype {α : Type} [Fintype α] (w : List α) :
    w.length ≤ (encList (encFintype α) w).length := by
  rw [length_encList_encFintype]
  exact Nat.le_mul_of_pos_right _ (encWordWidth_pos α)

/-- Binary encoding of a word over a finite alphabet, via `encFintype`.
This is the same function as official `Env.encWord`, restated so
`MillenniumBridge` does not import `PCNP`. -/
noncomputable def encWord (σ : Type) [Fintype σ] : List σ ↪ List Bool :=
  encList (encFintype σ)

theorem encWord_apply {σ : Type} [Fintype σ] (w : List σ) :
    encWord σ w = encList (encFintype σ) w :=
  rfl

theorem length_encWord {σ : Type} [Fintype σ] (w : List σ) :
    (encWord σ w).length = w.length * encWordWidth σ :=
  length_encList_encFintype w

/-- `n ≤ 2^n`. Restated so this target does not import `PCNP`. -/
theorem two_pow_ge_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : n + 1 ≤ 2 ^ n + 1 := Nat.succ_le_succ ih
      have hone : 1 ≤ 2 ^ n := Nat.succ_le.mpr (Nat.two_pow_pos n)
      have h2 : 2 ^ n + 1 ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left hone _
      have h3 : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
        rw [← two_mul, pow_succ']
      exact h1.trans (h2.trans h3.le)

/-- Polynomial that bounds the encoded length of a Cook certificate of
length at most `|w|^k`, measured in the encoded length of `w`. This is
the same polynomial as official `Env.cookCertPoly`. -/
noncomputable def cookCertPoly (σ₁ : Type) [Fintype σ₁] (k : ℕ) : Polynomial ℕ :=
  Polynomial.C (encWordWidth σ₁) * Polynomial.X ^ k

theorem eval_cookCertPoly {σ₁ : Type} [Fintype σ₁] (k n : ℕ) :
    (cookCertPoly σ₁ k).eval n = encWordWidth σ₁ * n ^ k := by
  simp [cookCertPoly]

/-- Cook's bound `|y| ≤ |w|^k` upgrades, after `encWord`, to the exact
frontier budget `(cookCertPoly σ₁ k).eval (encWord σ w).length`. -/
theorem encWord_cert_length_le {σ σ₁ : Type} [Fintype σ] [Fintype σ₁]
    (w : List σ) (y : List σ₁) {k : ℕ} (hy : y.length ≤ w.length ^ k) :
    (encWord σ₁ y).length ≤ (cookCertPoly σ₁ k).eval (encWord σ w).length := by
  rw [eval_cookCertPoly, length_encWord, length_encWord]
  have hw : w.length ≤ w.length * encWordWidth σ :=
    Nat.le_mul_of_pos_right _ (encWordWidth_pos σ)
  have h1 : y.length * encWordWidth σ₁ ≤ w.length ^ k * encWordWidth σ₁ :=
    Nat.mul_le_mul_right _ hy
  have h2 : w.length ^ k * encWordWidth σ₁ ≤
      (w.length * encWordWidth σ) ^ k * encWordWidth σ₁ :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw k)
  have h3 : (w.length * encWordWidth σ) ^ k * encWordWidth σ₁ =
      encWordWidth σ₁ * (w.length * encWordWidth σ) ^ k := by
    ring
  exact h1.trans (h2.trans h3.le)

theorem padded_false_length (u : List Bool) {N : ℕ} (h : u.length ≤ N) :
    (u ++ List.replicate (N - u.length) false).length = N := by
  rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' h]
