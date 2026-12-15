/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Cslib.Computability.Encoding.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import PCNP.Environment

/-!
# Alphabet encoding and NP certificate-length alignment (Milestone D, module 1)

Cook/Clay languages are subsets of `List σ` for a finite alphabet `σ`. Frontier
`Cslib.Complexity.P` / `NP` are parameterized by an encoding `enc : α ↪ List Bool`.
The standard bridge on the alphabet side is to encode words by
`encWord σ := encList (encFintype σ)`. This is the encoding Cook alludes to
when he writes that strings over a finite alphabet “can be efficiently coded
by strings over a binary alphabet.”

`encFintype` (and therefore `encWord`) uses `Fintype.equivFin`, which is not
computable. The lemmas in this file are existence / length facts: they justify
polynomial bounds, not the construction of a concrete bit-encoder machine.
Concrete machines should use an explicit `σ ↪ Fin n` composed with `encFin n`,
as the cslib docstring on `encFintype` already recommends.

## Proved in this file

* Length of `encWord σ w` is `|w|` times the constant width
  `2 * Nat.clog 2 (Fintype.card σ) + 1`, and in particular `|w| ≤ |encWord σ w|`.
* The Cook certificate bound `|y| ≤ |w|^k` implies
  `|encWord σ₁ y| ≤ (cookCertPoly σ₁ k).eval (encWord σ w).length`.
* The exact-length padding witness used by `Cslib.Complexity.IsVerifier.of_padding`
  therefore exists, and the official `IsVerifier` condition (spelled out, without
  importing the class stack) follows from a sound exact-length Boolean test and
  a complete family of padded encoded Cook certificates.

## Not claimed in this file

* Computability of a Boolean verifier `V`, or `ComputableInPolyTime` of that
  `V` on `encPair (encWord σ) encBits`.
* Membership transfer `L ∈ Env.P σ ↔ L ∈ Cslib.Complexity.P (encWord σ)`
  (needs the still-missing machine-model and output-postamble lemmas).
* The class-equality `Env.PeqNP ↔ ∀ (α : Type) (enc : α ↪ List Bool),
  Cslib.Complexity.P enc = Cslib.Complexity.NP enc`. The right-hand side is
  not written as a Lean term here, because naming those classes would import
  the frontier polynomial-time stack into the `PCNP` target. The form, and
  the remaining gaps that block the equivalence, are recorded in
  `STEP1_REPORT.md`.
-/

namespace Env

open Cslib.Encoding

/-- One-symbol width of `encWord`: each symbol contributes its `encFintype`
code, doubled by the list delimiter, plus the delimiter bit itself. -/
def encWordWidth (σ : Type) [Fintype σ] : ℕ :=
  2 * Nat.clog 2 (Fintype.card σ) + 1

/-- Binary encoding of a word over a finite alphabet, via `encFintype`. -/
noncomputable def encWord (σ : Type) [Fintype σ] : List σ ↪ List Bool :=
  encList (encFintype σ)

theorem encWord_apply {σ : Type} [Fintype σ] (w : List σ) :
    encWord σ w = encList (encFintype σ) w :=
  rfl

theorem encWord_nil {σ : Type} [Fintype σ] : encWord σ [] = [] :=
  rfl

theorem length_encWord {σ : Type} [Fintype σ] (w : List σ) :
    (encWord σ w).length = w.length * encWordWidth σ := by
  unfold encWord encWordWidth
  rw [length_encList]
  have hsum :
      (w.map fun a => (encFintype σ a).length).sum =
        w.length * Nat.clog 2 (Fintype.card σ) := by
    induction w with
    | nil => simp
    | cons a w ih =>
        rw [List.map_cons, List.sum_cons, length_encFintype, ih, List.length_cons]
        ring
  rw [hsum]
  ring

theorem length_le_length_encWord {σ : Type} [Fintype σ] (w : List σ) :
    w.length ≤ (encWord σ w).length := by
  rw [length_encWord]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- Polynomial that bounds the encoded length of a Cook certificate of
length at most `|w|^k`, measured in the encoded length of `w`. -/
noncomputable def cookCertPoly (σ₁ : Type) [Fintype σ₁] (k : ℕ) : Polynomial ℕ :=
  Polynomial.C (encWordWidth σ₁) * Polynomial.X ^ k

theorem eval_cookCertPoly {σ₁ : Type} [Fintype σ₁] (k n : ℕ) :
    (cookCertPoly σ₁ k).eval n = encWordWidth σ₁ * n ^ k := by
  simp [cookCertPoly]

/-- Cook's bound `|y| ≤ |w|^k` upgrades, after `encWord`, to the official
exact-length budget `(cookCertPoly σ₁ k).eval (encWord σ w).length`. -/
theorem encWord_cert_length_le {σ σ₁ : Type} [Fintype σ] [Fintype σ₁]
    (w : List σ) (y : List σ₁) {k : ℕ} (hy : y.length ≤ w.length ^ k) :
    (encWord σ₁ y).length ≤ (cookCertPoly σ₁ k).eval (encWord σ w).length := by
  rw [eval_cookCertPoly, length_encWord, length_encWord]
  have hw : w.length ≤ w.length * encWordWidth σ :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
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

/-- A short Cook certificate, encoded and then padded with `false`, meets the
exact length required by a frontier verifier polynomial. This is the witness
constructed inside `Cslib.Complexity.IsVerifier.of_padding`. -/
theorem exists_padded_encWord_cert {σ σ₁ : Type} [Fintype σ] [Fintype σ₁]
    (w : List σ) (y : List σ₁) {k : ℕ} (hy : y.length ≤ w.length ^ k) :
    let N := (cookCertPoly σ₁ k).eval (encWord σ w).length
    (encWord σ₁ y ++ List.replicate (N - (encWord σ₁ y).length) false).length = N :=
  padded_false_length _ (encWord_cert_length_le w y hy)

/-- The official `IsVerifier` condition, specialized to `encWord` and
`cookCertPoly`, follows from a sound exact-length test and a complete family
of padded encodings of short Cook certificates.

This is the length-alignment half of the NP transfer. It does not claim that
`V` is computable in polynomial time, and it spells the condition out rather
than naming `Cslib.Complexity.IsVerifier`, so this file does not import the
complexity-class stack. Once a poly-time `V` exists, the same hypotheses feed
`IsVerifier.of_padding` directly. -/
theorem cookCert_padded_iff {σ σ₁ : Type} [Fintype σ] [Fintype σ₁]
    {L : Language σ} {k : ℕ} (V : List σ × List Bool → Bool)
    (sound : ∀ w cert,
      cert.length = (cookCertPoly σ₁ k).eval (encWord σ w).length →
        V (w, cert) = true → w ∈ L)
    (complete : ∀ w ∈ L, ∃ y : List σ₁, y.length ≤ w.length ^ k ∧
      ∀ pad, V (w, encWord σ₁ y ++ List.replicate pad false) = true) :
    ∀ w, w ∈ L ↔ ∃ cert : List Bool,
      cert.length = (cookCertPoly σ₁ k).eval (encWord σ w).length ∧
        V (w, cert) = true := by
  intro w
  constructor
  · intro hw
    obtain ⟨y, hy, hV⟩ := complete w hw
    set u := encWord σ₁ y
    set N := (cookCertPoly σ₁ k).eval (encWord σ w).length
    have hu : u.length ≤ N := encWord_cert_length_le w y hy
    refine ⟨u ++ List.replicate (N - u.length) false, ?_, hV _⟩
    exact padded_false_length u hu
  · intro ⟨cert, hlen, hV⟩
    exact sound w cert hlen hV

end Env
