/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Foundation.FirstOrder.SetTheory.NaturalNumberRec

/-!
# Addition and multiplication on `ω`, by recursion in `𝗭`

The operations are the standard successor recurrences on the von Neumann
ordinals:

* `x + 0 = x`, `x + succ i = succ (x + i)`
* `x * 0 = 0`, `x * succ i = (x * i) + x`

They are introduced through Foundation's `NaturalNumberRec` infrastructure,
so their graphs are first-order `ℒₛₑₜ` formulas (`addGraph`, `mulGraph`)
that any later `𝗭𝗙𝗖 ⊢` development can treat as defined, total, and
functional on `ω`. This file proves no entailment statement.

In every model of `𝗭`, the operations commute with `ofNat`:
`add ↑m ↑n = ↑(m + n)` and `mul ↑m ↑n = ↑(m * n)`. Combined with the
von Neumann facts `↑m ∈ ↑n ↔ m < n` and injectivity of `ofNat`, this is
the algebraic side of the intended isomorphism `ω ≅ ℕ`.
-/

open FFL.FirstOrder
open FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Semiformula

namespace PCNPStep2

/-! ### Blueprints and graph formulas -/

/-- Recursion for addition in the second argument: `x + 0 = x`,
`x + succ i = succ (x + i)`. -/
def addBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := “y x. y = x”
  succ := “y z i x. !succ.dfn y z”

/-- Recursion for multiplication in the second argument: `x * 0 = 0`,
`x * succ i = (x * i) + x`. The step refers to `addBlueprint.resultDef`,
whose argument order is `(output, index, first summand)`. -/
def mulBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := “y x. !isEmpty y”
  succ := “y z i x. !addBlueprint.resultDef y x z”

/-- `addGraph z x y` means `z = x + y`. This reorders
`addBlueprint.resultDef` (which is `z = x + y` written `z, y, x`). -/
def addGraph : SetTheorySemisentence 3 :=
  “z x y. !addBlueprint.resultDef z y x”

/-- `mulGraph z x y` means `z = x * y`. -/
def mulGraph : SetTheorySemisentence 3 :=
  “z x y. !mulBlueprint.resultDef z y x”

/-- `oneGraph z` means `z = 1`, i.e. `z = succ ∅`. -/
def oneGraph : SetTheorySemisentence 1 :=
  “z. ∃ e, !isEmpty e ∧ !succ.dfn z e”

/-- `x` is a natural number: it is a member of the unique inductive
intersection `ω`. This is the domain formula of the syntactic
translation `toSet`. (`isω` defines the *set* `ω`, not the predicate
“is a natural”.) -/
def isNat : SetTheorySemisentence 1 := “x. ∃ w, !isω w ∧ x ∈ w”

/-! ### Semantic operations, in any model of `𝗭` -/

variable {V : Type*} [FFL.SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Evaluation of the addition zero clause. -/
lemma addBlueprint_zero_eval (v : Fin 2 → V) :
    addBlueprint.zero.Evalb v ↔ v 0 = v 1 := by
  simp [addBlueprint]

/-- Evaluation of the addition successor clause. -/
lemma addBlueprint_succ_eval (v : Fin 4 → V) :
    addBlueprint.succ.Evalb v ↔ v 0 = SetTheory.succ (v 1) := by
  simpa [addBlueprint] using (succ.defined (V := V)).iff ![v 0, v 1]

/-- The `NaturalNumberRec` construction for addition. -/
noncomputable def addConstruction : NaturalNumberRec.Construction V addBlueprint where
  zero := fun v => v 0
  succ := fun _ _ z => SetTheory.succ z
  zero_defined := ⟨addBlueprint_zero_eval⟩
  succ_defined := ⟨addBlueprint_succ_eval⟩

/-- Set-theoretic addition obtained from `addConstruction`. The recursion
runs on the second argument: `add x y` is `x + y`. -/
noncomputable def add (x y : V) : V := addConstruction.result ![x] y

lemma add_resultDef_eval (z y x : V) :
    addBlueprint.resultDef.Evalb ![z, y, x] ↔ z = add x y := by
  have h := (addConstruction (V := V)).result_defined.iff ![z, y, x]
  refine h.trans ?_
  have hvec : (fun i : Fin 1 => (![z, y, x] i.succ.succ)) = ![x] := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp
  have hy : (![z, y, x] 1) = y := by simp
  have hfun : (fun _ : Fin 1 => x) = (![x] : Fin 1 → V) := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  simp [hvec, hy, hfun, add]

/-- Evaluation of the multiplication zero clause. -/
lemma mulBlueprint_zero_eval (v : Fin 2 → V) :
    mulBlueprint.zero.Evalb v ↔ v 0 = (∅ : V) := by
  simp [mulBlueprint, isEmpty_iff_eq_empty]

/-- Evaluation of the multiplication successor clause. -/
lemma mulBlueprint_succ_eval (v : Fin 4 → V) :
    mulBlueprint.succ.Evalb v ↔ v 0 = add (v 1) (v 3) := by
  have h : mulBlueprint.succ.Evalb v ↔
      addBlueprint.resultDef.Evalb ![v 0, v 3, v 1] := by
    simp [mulBlueprint]
  exact h.trans (add_resultDef_eval (v 0) (v 3) (v 1))

/-- The `NaturalNumberRec` construction for multiplication. -/
noncomputable def mulConstruction : NaturalNumberRec.Construction V mulBlueprint where
  zero := fun _ => (∅ : V)
  succ := fun v _ z => add z (v 0)
  zero_defined := ⟨mulBlueprint_zero_eval⟩
  succ_defined := ⟨mulBlueprint_succ_eval⟩

/-- Set-theoretic multiplication: `mul x y` is `x * y`. -/
noncomputable def mul (x y : V) : V := mulConstruction.result ![x] y

lemma mul_resultDef_eval (z y x : V) :
    mulBlueprint.resultDef.Evalb ![z, y, x] ↔ z = mul x y := by
  have h := (mulConstruction (V := V)).result_defined.iff ![z, y, x]
  refine h.trans ?_
  have hvec : (fun i : Fin 1 => (![z, y, x] i.succ.succ)) = ![x] := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp
  have hy : (![z, y, x] 1) = y := by simp
  have hfun : (fun _ : Fin 1 => x) = (![x] : Fin 1 → V) := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  simp [hvec, hy, hfun, mul]

lemma add_zero (x : V) : add x 0 = x := by
  unfold add
  rw [NaturalNumberRec.Construction.result_zero]
  rfl

lemma add_succ {x n : V} (hn : n ∈ (ω : V)) :
    add x (SetTheory.succ n) = SetTheory.succ (add x n) := by
  unfold add
  rw [addConstruction.result_succ (v := ![x]) hn]
  rfl

lemma mul_zero (x : V) : mul x 0 = 0 := by
  unfold mul
  rw [NaturalNumberRec.Construction.result_zero]
  exact (zero_def (V := V)).symm

lemma mul_succ {x n : V} (hn : n ∈ (ω : V)) :
    mul x (SetTheory.succ n) = add (mul x n) x := by
  unfold mul
  rw [mulConstruction.result_succ (v := ![x]) hn]
  rfl

lemma add_graph_iff (v : Fin 3 → V) :
    addGraph.Evalb v ↔ v 0 = add (v 1) (v 2) := by
  have h : addGraph.Evalb v ↔
      addBlueprint.resultDef.Evalb ![v 0, v 2, v 1] := by
    simp [addGraph]
  exact h.trans (add_resultDef_eval (v 0) (v 2) (v 1))

lemma mul_graph_iff (v : Fin 3 → V) :
    mulGraph.Evalb v ↔ v 0 = mul (v 1) (v 2) := by
  have h : mulGraph.Evalb v ↔
      mulBlueprint.resultDef.Evalb ![v 0, v 2, v 1] := by
    simp [mulGraph]
  exact h.trans (mul_resultDef_eval (v 0) (v 2) (v 1))

lemma oneGraph_iff (z : V) : oneGraph.Evalb ![z] ↔ z = (1 : V) := by
  have h1 : (1 : V) = SetTheory.succ (∅ : V) := by
    simpa [zero_def] using (num_succ_def (V := V) 0)
  simp [oneGraph, succ.defined.iff, isEmpty_iff_eq_empty, h1]

/-! ### von Neumann numerals -/

lemma ofNat_injective : Function.Injective (Nat.cast : ℕ → V) := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      have h0 : (0 : V) = ((n + 1 : ℕ) : V) := h
      have hmem : (n : V) ∈ SetTheory.succ (n : V) := mem_succ_self _
      have hmem' : (n : V) ∈ ((n + 1 : ℕ) : V) := by
        rwa [← num_succ_def] at hmem
      have : (n : V) ∈ (∅ : V) := by
        rwa [← h0, zero_def] at hmem'
      exact (not_mem_empty this).elim
  | succ m ih =>
    cases n with
    | zero =>
      have h0 : ((m + 1 : ℕ) : V) = (0 : V) := h
      have hmem : (m : V) ∈ SetTheory.succ (m : V) := mem_succ_self _
      have hmem' : (m : V) ∈ ((m + 1 : ℕ) : V) := by
        rwa [← num_succ_def] at hmem
      have : (m : V) ∈ (∅ : V) := by
        rwa [h0, zero_def] at hmem'
      exact (not_mem_empty this).elim
    | succ n =>
      apply congrArg Nat.succ
      apply ih
      refine succ_inj.mp ?_
      simpa [num_succ_def] using h

lemma ofNat_mem_ofNat_iff {m n : ℕ} : (m : V) ∈ (n : V) ↔ m < n := by
  induction n generalizing m with
  | zero =>
    simp [zero_def, Nat.not_lt_zero]
  | succ n ih =>
    simp only [num_succ_def, mem_succ_iff, ih]
    rw [Function.Injective.eq_iff ofNat_injective]
    constructor
    · rintro (rfl | hm)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt hm
    · intro hm
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hm) with hm | rfl
      · exact Or.inr hm
      · exact Or.inl rfl

lemma add_ofNat (m n : ℕ) : add (m : V) (n : V) = ((m + n : ℕ) : V) := by
  induction n with
  | zero =>
    rw [cast_zero_def, add_zero, Nat.add_zero]
  | succ n ih =>
    calc
      add (m : V) ((n + 1 : ℕ) : V)
          = add (m : V) (SetTheory.succ (n : V)) := by rw [num_succ_def]
        _ = SetTheory.succ (add (m : V) (n : V)) := add_succ (ofNat_mem_ω n)
        _ = SetTheory.succ ((m + n : ℕ) : V) := by rw [ih]
        _ = ((m + n + 1 : ℕ) : V) := (num_succ_def (m + n)).symm
        _ = ((m + (n + 1) : ℕ) : V) :=
          congrArg Nat.cast (Nat.add_succ m n).symm

lemma mul_ofNat (m n : ℕ) : mul (m : V) (n : V) = ((m * n : ℕ) : V) := by
  induction n with
  | zero =>
    rw [cast_zero_def, mul_zero, Nat.mul_zero, cast_zero_def]
  | succ n ih =>
    rw [num_succ_def, mul_succ (ofNat_mem_ω n), ih, add_ofNat, Nat.mul_succ]

lemma isω_iff (w : V) : isω.Evalb ![w] ↔ w = (ω : V) := by
  have hw : isω.Evalb ![w] ↔
      ∀ x : V, x ∈ w ↔ ∀ I : V, IsInductive I → x ∈ I := by
    simp [isω, IsInductive.defined.iff]
  rw [hw]
  constructor
  · intro h
    refine mem_ext_iff.mpr fun x => ?_
    rw [h x, mem_ω_iff_mem_all_inductive]
  · rintro rfl x
    exact mem_ω_iff_mem_all_inductive

lemma isNat_iff (x : V) : isNat.Evalb ![x] ↔ x ∈ (ω : V) := by
  have hx' : isNat.Evalb ![x] ↔ ∃ w : V, isω.Evalb ![w] ∧ x ∈ w := by
    simp [isNat]
  rw [hx']
  constructor
  · rintro ⟨w, hw, hx⟩
    have hw' : w = (ω : V) := (isω_iff w).mp hw
    rwa [hw'] at hx
  · intro hx
    exact ⟨(ω : V), (isω_iff (ω : V)).mpr rfl, hx⟩

end PCNPStep2
