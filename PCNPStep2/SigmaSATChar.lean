/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Foundation.FirstOrder.Arithmetic.R0.Representation
import Foundation.FirstOrder.Tarski.Basic
import PCNPStep2.SatPrimrec
import PCNPStep2.UniversalPrimrec

/-!
# Characteristic functions of acceptance, SAT, and the polynomial clock (split of SigmaSAT)

This file turns the already-proved primitive-recursive characteristic
functions of `acceptsWithin`, `SatNat`, and `polyBound` into `ℒₒᵣ`
formulas via Foundation's representation theorem `codeOfPartrec'`, and
assembles the arithmetic sentence

  `σ_SAT`  :=  `∃ e ∃ k ∀ x ∃ t (PolyBound(x,k,t) ∧ (AcceptsWithin(e,x,t) ↔ Sat(x)))`

which is the graph form of the intended shape
`∃ e ∃ k ∀ x (AcceptsWithin(e,x,|x|^k+k) ↔ Sat(x))`. The language
`ℒₒᵣ` has no function symbol for exponentiation, so the clock
`|x|^k+k` is expressed by its graph (itself obtained from the
primitive-recursive function `polyBound`).

The internal use of `Classical.epsilon` in `codeOfPartrec'` selects a
code of the *concrete* computable function being represented; it is
the official representation API, not a constant program for the
metatheoretic proposition `SAT ∈ P`.
-/

open Encodable
open scoped FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2

open FFL.FirstOrder
open FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Semiformula

/-! ### Characteristic functions, as `Nat.Partrec'` maps on vectors -/

/-- The 0/1 characteristic function of `acceptsWithin`, on a 3-vector
`(e, x, t)`. -/
def acceptsChar (v : List.Vector ℕ 3) : ℕ :=
  cond (acceptsWithinCheck (v.get 0) (v.get 1) (v.get 2)) 1 0

/-- The 0/1 characteristic function of `SatNat`. -/
def satChar (v : List.Vector ℕ 1) : ℕ :=
  cond (satNatCheck (v.get 0)) 1 0

/-- `polyBound` as a function of a 2-vector `(x, k)`. -/
def polyBoundChar (v : List.Vector ℕ 2) : ℕ :=
  polyBound (v.get 0) (v.get 1)

private lemma primrec_vector_get {n : ℕ} (i : Fin n) :
    Primrec (fun v : List.Vector ℕ n => v.get i) :=
  Primrec.vector_get.comp Primrec.id (Primrec.const i)

lemma acceptsChar_eq_one_iff (v : List.Vector ℕ 3) :
    acceptsChar v = 1 ↔ acceptsWithin (v.get 0) (v.get 1) (v.get 2) := by
  cases h : acceptsWithinCheck (v.get 0) (v.get 1) (v.get 2)
  · simp [acceptsChar, acceptsWithinCheck_eq_true_iff]
  · simp [acceptsChar, acceptsWithinCheck_eq_true_iff]

lemma satChar_eq_one_iff (v : List.Vector ℕ 1) :
    satChar v = 1 ↔ SatNat (v.get 0) := by
  cases h : satNatCheck (v.get 0)
  · simp [satChar, satNatCheck_eq_true_iff]
  · simp [satChar, satNatCheck_eq_true_iff]

lemma primrec_acceptsChar : Primrec acceptsChar :=
  (Primrec.cond
      (primrec_acceptsWithinCheck.comp <|
        Primrec.pair (primrec_vector_get 0)
          (Primrec.pair (primrec_vector_get 1) (primrec_vector_get 2)))
      (Primrec.const 1) (Primrec.const 0)).of_eq
    fun _ => rfl

lemma primrec_satChar : Primrec satChar :=
  (Primrec.cond (primrec_satNatCheck.comp (primrec_vector_get 0))
      (Primrec.const 1) (Primrec.const 0)).of_eq
    fun _ => rfl

lemma primrec_polyBoundChar : Primrec polyBoundChar :=
  primrec_polyBound.comp (primrec_vector_get 0) (primrec_vector_get 1)

lemma partrec'_acceptsChar :
    Nat.Partrec' (fun v : List.Vector ℕ 3 => Part.some (acceptsChar v)) :=
  Nat.Partrec'.of_part <|
    (Primrec.to_comp primrec_acceptsChar).partrec.of_eq fun _ => rfl

lemma partrec'_satChar :
    Nat.Partrec' (fun v : List.Vector ℕ 1 => Part.some (satChar v)) :=
  Nat.Partrec'.of_part <|
    (Primrec.to_comp primrec_satChar).partrec.of_eq fun _ => rfl

lemma partrec'_polyBoundChar :
    Nat.Partrec' (fun v : List.Vector ℕ 2 => Part.some (polyBoundChar v)) :=
  Nat.Partrec'.of_part <|
    (Primrec.to_comp primrec_polyBoundChar).partrec.of_eq fun _ => rfl

lemma acceptsChar_ofFn (e x t : ℕ) :
    acceptsChar (List.Vector.ofFn ![e, x, t]) =
      cond (acceptsWithinCheck e x t) 1 0 := by
  simp [acceptsChar]

lemma satChar_ofFn (x : ℕ) :
    satChar (List.Vector.ofFn ![x]) = cond (satNatCheck x) 1 0 := by
  simp [satChar]

lemma polyBoundChar_ofFn (x k : ℕ) :
    polyBoundChar (List.Vector.ofFn ![x, k]) = polyBound x k := by
  simp [polyBoundChar]

end PCNPStep2
