/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Foundation.FirstOrder.Arithmetic.Basic.Model
import PCNPStep2.ToSet
import PCNPStep2.UniverseIso
import PCNPStep2.SigmaSATModels

/-!
# Semantic lemma for `toSet`, and the sentence `φ_Clay`

The general fact proved here is that for every arithmetic formula `ψ`
and every assignment of its variables to `ℕ`,

  `Universe.{u} ⊧ toSet ψ [Universe.ofNat ∘ v]  ↔  ℕ ⊧ ψ [v]`.

It uses the identification of `ω` in `Universe` with `ℕ` via
`Universe.ofNat` (see `UniverseIso`). The Millennium correspondence

  `Universe.{u}↓[ℒₛₑₜ] ⊧ φ_Clay ↔ Millennium.ClayPVersusNP`

is the instance `φ_Clay := toSet σ_SAT` of that lemma, composed with
`nat_models_σ_SAT_iff`. The theorems are universe-polymorphic in `u`.

No entailment (`⊢`) statement is proved in this file.
-/

open FFL
open FFL.FirstOrder
open FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Semiformula
open FFL.FirstOrder.Tarski.Structure

universe u

namespace PCNPStep2

/-! ### Evaluation helpers -/

lemma applyGraph_eval {ξ : Type*} {n k : ℕ} (out : Fin (n + k + 1))
    (φ : SetTheorySemiformula ξ (n + 1))
    (b : Fin (n + k + 1) → Universe.{u}) (e : ξ → Universe.{u}) :
    (applyGraph k out φ).Eval b e ↔
      φ.Eval (fun i => (graphArgs k out i).val b e) e := by
  simp [applyGraph, eval_substs]
  rfl

lemma eval_and_univ {ξ : Type*} {n : ℕ} {φ ψ : SetTheorySemiformula ξ n}
    (b : Fin n → Universe.{u}) (e : ξ → Universe.{u}) :
    (φ ⋏ ψ).Eval b e ↔ φ.Eval b e ∧ ψ.Eval b e := by
  simp

lemma graphArgs_val {ξ : Type*} {n k : ℕ} (out : Fin (n + k + 1))
    (i : Fin (n + 1)) (b : Fin (n + k + 1) → Universe.{u})
    (e : ξ → Universe.{u}) :
    (graphArgs (ξ := ξ) k out i).val b e =
      if i.val = 0 then b out else b (shiftBound (k := k) i) := by
  simp [graphArgs]
  split_ifs <;> simp

/-- The unique predecessor of a nonzero `Fin (n+1)`. -/
def finPred {n : ℕ} (i : Fin (n + 1)) (hi : i.val ≠ 0) : Fin n :=
  ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero hi) (by
    have := i.isLt
    omega)⟩

lemma finPred_succ {n : ℕ} (i : Fin (n + 1)) (hi : i.val ≠ 0) :
    (finPred i hi).succ = i := by
  ext
  simp [finPred]
  omega

lemma isEmptyOp_val (z : Universe.{u}) :
    isEmptyOp.val ![z] ↔ z = Universe.ofNat 0 := by
  have hz' : isEmptyOp.val ![z] ↔ ∀ x : Universe.{u}, x ∉ z := by
    simp [isEmptyOp, Semiformula.Operator.val, isEmpty]
    refine forall_congr' fun x => not_congr ?_
    simpa [Semiformula.Operator.val] using
      (Tarski.Structure.Mem.mem (L := ℒₛₑₜ) (M := Universe.{u}) x z)
  rw [hz']
  constructor
  · intro h
    refine Universe.ext (fun x => ?_)
    simp [h, Universe.ofNat, Universe.mem_empty_iff]
  · intro h x
    subst h
    exact Universe.mem_empty_iff

lemma oneGraphOp_val (z : Universe.{u}) :
    oneGraphOp.val ![z] ↔ z = Universe.ofNat 1 := by
  have h : oneGraphOp.val ![z] ↔ z = (1 : Universe.{u}) := by
    simpa [oneGraphOp, Semiformula.Operator.val] using
      oneGraph_iff (V := Universe.{u}) z
  have h1 : (1 : Universe.{u}) = Universe.ofNat 1 := by
    rw [← cast_one_def, ← universe_ofNat_eq_cast]
  rw [h, h1]

lemma addGraphOp_val (z a b : Universe.{u}) :
    addGraphOp.val ![z, a, b] ↔ z = add a b := by
  simpa [addGraphOp, Semiformula.Operator.val] using
    add_graph_iff (V := Universe.{u}) ![z, a, b]

lemma mulGraphOp_val (z a b : Universe.{u}) :
    mulGraphOp.val ![z, a, b] ↔ z = mul a b := by
  simpa [mulGraphOp, Semiformula.Operator.val] using
    mul_graph_iff (V := Universe.{u}) ![z, a, b]

lemma isNatOp_val (x : Universe.{u}) :
    isNatOp.val ![x] ↔ x ∈ (ω : Universe.{u}) := by
  simpa [isNatOp, Semiformula.Operator.val] using
    isNat_iff (V := Universe.{u}) x

/-- Evaluation of `graphArgs 2 1` on the context of the `+`/`×`
translation (two extra existentials around an output `z`). -/
lemma eval_eq_cons {ξ : Type*} {n : ℕ}
    (x y : Universe.{u}) (b : Fin n → Universe.{u}) (e : ξ → Universe.{u}) :
    (Semiformula.rel (L := ℒₛₑₜ) Language.Eq.eq ![#1, #0]).Eval (y :> x :> b) e ↔
      x = y := by
  change EvalAux (standardStructure Universe.{u}) e (y :> x :> b)
      (Semiformula.rel (L := ℒₛₑₜ) Language.Eq.eq ![#1, #0]) ↔ x = y
  simp [EvalAux, standardStructure, Semiterm.val]

lemma eval_mem_cons {ξ : Type*} {n : ℕ}
    (x y : Universe.{u}) (b : Fin n → Universe.{u}) (e : ξ → Universe.{u}) :
    (Semiformula.rel (L := ℒₛₑₜ) Language.Mem.mem ![#1, #0]).Eval (y :> x :> b) e ↔
      x ∈ y := by
  change EvalAux (standardStructure Universe.{u}) e (y :> x :> b)
      (Semiformula.rel (L := ℒₛₑₜ) Language.Mem.mem ![#1, #0]) ↔ x ∈ y
  simp [EvalAux, standardStructure, Semiterm.val]

lemma graphArgs2_out1_val_cons {ξ : Type*} {n : ℕ}
    (x y z : Universe.{u}) (v : Fin n → ℕ) (e : ξ → Universe.{u}) :
    (fun i => (graphArgs (n := n) (ξ := ξ) 2 1 i).val
      (x :> y :> z :> (Universe.ofNat.{u} ∘ v)) e) =
      y :> (Universe.ofNat.{u} ∘ v) := by
  funext i
  rw [graphArgs_val]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    simp [hi, hi0]
  · rw [if_neg hi]
    have hid : shiftBound (n := n) (k := 2) i = (finPred i hi).succ.succ.succ := by
      ext
      simp [shiftBound, finPred]
      omega
    rw [hid, Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ]
    conv_rhs => rw [← finPred_succ i hi]
    simp only [Matrix.cons_val_succ]

lemma graphArgs2_out0_val_cons {ξ : Type*} {n : ℕ}
    (x y z : Universe.{u}) (v : Fin n → ℕ) (e : ξ → Universe.{u}) :
    (fun i => (graphArgs (n := n) (ξ := ξ) 2 0 i).val
      (x :> y :> z :> (Universe.ofNat.{u} ∘ v)) e) =
      x :> (Universe.ofNat.{u} ∘ v) := by
  funext i
  rw [graphArgs_val]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    simp [hi, hi0]
  · rw [if_neg hi]
    have hid : shiftBound (n := n) (k := 2) i = (finPred i hi).succ.succ.succ := by
      ext
      simp [shiftBound, finPred]
      omega
    rw [hid, Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ]
    conv_rhs => rw [← finPred_succ i hi]
    simp only [Matrix.cons_val_succ]

lemma graphArgs1_out1_val_cons {ξ : Type*} {n : ℕ}
    (x y : Universe.{u}) (v : Fin n → ℕ) (e : ξ → Universe.{u}) :
    (fun i => (graphArgs (n := n) (ξ := ξ) 1 1 i).val
      (x :> y :> (Universe.ofNat.{u} ∘ v)) e) =
      y :> (Universe.ofNat.{u} ∘ v) := by
  funext i
  rw [graphArgs_val]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    simp [hi, hi0]
  · rw [if_neg hi]
    have hid : shiftBound (n := n) (k := 1) i = (finPred i hi).succ.succ := by
      ext
      simp [shiftBound, finPred]
      omega
    rw [hid, Matrix.cons_val_succ, Matrix.cons_val_succ]
    conv_rhs => rw [← finPred_succ i hi]
    simp only [Matrix.cons_val_succ]

lemma graphArgs1_out0_val_cons {ξ : Type*} {n : ℕ}
    (x y : Universe.{u}) (v : Fin n → ℕ) (e : ξ → Universe.{u}) :
    (fun i => (graphArgs (n := n) (ξ := ξ) 1 0 i).val
      (x :> y :> (Universe.ofNat.{u} ∘ v)) e) =
      x :> (Universe.ofNat.{u} ∘ v) := by
  funext i
  rw [graphArgs_val]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    simp [hi, hi0]
  · rw [if_neg hi]
    have hid : shiftBound (n := n) (k := 1) i = (finPred i hi).succ.succ := by
      ext
      simp [shiftBound, finPred]
      omega
    rw [hid, Matrix.cons_val_succ, Matrix.cons_val_succ]
    conv_rhs => rw [← finPred_succ i hi]
    simp only [Matrix.cons_val_succ]

lemma oring_val_zero {ξ : Type*} {n : ℕ} (ws : Fin 0 → ArithmeticSemiterm ξ n)
    (v : Fin n → ℕ) (e : ξ → ℕ) :
    Semiterm.val (s := Arithmetic.standardModel ℕ) v e
      (@Semiterm.func ℒₒᵣ ξ n 0 Language.ORing.Func.zero ws) = 0 :=
  rfl

lemma oring_val_one {ξ : Type*} {n : ℕ} (ws : Fin 0 → ArithmeticSemiterm ξ n)
    (v : Fin n → ℕ) (e : ξ → ℕ) :
    Semiterm.val (s := Arithmetic.standardModel ℕ) v e
      (@Semiterm.func ℒₒᵣ ξ n 0 Language.ORing.Func.one ws) = 1 :=
  rfl

lemma oring_val_add {ξ : Type*} {n : ℕ} (ws : Fin 2 → ArithmeticSemiterm ξ n)
    (v : Fin n → ℕ) (e : ξ → ℕ) :
    Semiterm.val (s := Arithmetic.standardModel ℕ) v e
      (@Semiterm.func ℒₒᵣ ξ n 2 Language.ORing.Func.add ws) =
      Semiterm.val (s := Arithmetic.standardModel ℕ) v e (ws 0) +
      Semiterm.val (s := Arithmetic.standardModel ℕ) v e (ws 1) :=
  rfl

lemma oring_val_mul {ξ : Type*} {n : ℕ} (ws : Fin 2 → ArithmeticSemiterm ξ n)
    (v : Fin n → ℕ) (e : ξ → ℕ) :
    Semiterm.val (s := Arithmetic.standardModel ℕ) v e
      (@Semiterm.func ℒₒᵣ ξ n 2 Language.ORing.Func.mul ws) =
      Semiterm.val (s := Arithmetic.standardModel ℕ) v e (ws 0) *
      Semiterm.val (s := Arithmetic.standardModel ℕ) v e (ws 1) :=
  rfl

/-! ### Term graphs realize `ofNat` of the arithmetic value -/

lemma termGraph_eval {ξ : Type*} {n : ℕ} (t : ArithmeticSemiterm ξ n)
    (z : Universe.{u}) (v : Fin n → ℕ) (e : ξ → ℕ) :
    (termGraph t).Eval (z :> (Universe.ofNat.{u} ∘ v)) (Universe.ofNat.{u} ∘ e) ↔
      z = Universe.ofNat (Semiterm.val (s := Arithmetic.standardModel ℕ) v e t) := by
  induction t generalizing z with
  | bvar x =>
    simp [termGraph, eval_rel, Semiterm.val, Matrix.cons_val_succ]
  | fvar x =>
    simp [termGraph, eval_rel, Semiterm.val]
  | func f ws ih =>
    cases f with
    | zero =>
      have hz0 : Tarski.Structure.func (L := ℒₒᵣ) Language.ORing.Func.zero
          (Semiterm.val (M := ℕ) v e ∘ ws) = 0 :=
        zero_eq_of_lang (L := ℒₒᵣ) (M := ℕ) _
      simp [termGraph, eval_operator, isEmptyOp_val, Semiterm.val_func, hz0]
    | one =>
      have hz1 : Tarski.Structure.func (L := ℒₒᵣ) Language.ORing.Func.one
          (Semiterm.val (M := ℕ) v e ∘ ws) = 1 :=
        one_eq_of_lang (L := ℒₒᵣ) (M := ℕ) _
      simp [termGraph, eval_operator, oneGraphOp_val, Semiterm.val_func, hz1]
    | add =>
      have hs := ih 0
      have ht := ih 1
      constructor
      · intro h
        rcases (eval_ex).mp h with ⟨xb, h1⟩
        rcases (eval_ex).mp h1 with ⟨ya, hbody⟩
        have hbody' := (eval_and_univ _ _).mp hbody
        obtain ⟨hs', hrest⟩ := hbody'
        have hrest' := (eval_and_univ _ _).mp hrest
        obtain ⟨ht', hz⟩ := hrest'
        have hs'' : (termGraph (ws 0)).Eval (xb :> (Universe.ofNat.{u} ∘ v))
            (Universe.ofNat.{u} ∘ e) := by
          rw [applyGraph_eval, graphArgs2_out1_val_cons] at hs'
          exact hs'
        have ht'' : (termGraph (ws 1)).Eval (ya :> (Universe.ofNat.{u} ∘ v))
            (Universe.ofNat.{u} ∘ e) := by
          rw [applyGraph_eval, graphArgs2_out0_val_cons] at ht'
          exact ht'
        have ha : xb = Universe.ofNat (Semiterm.val (M := ℕ) v e (ws 0)) := (hs xb).mp hs''
        have hb : ya = Universe.ofNat (Semiterm.val (M := ℕ) v e (ws 1)) := (ht ya).mp ht''
        have hz' : z = add xb ya := by
          simpa [eval_operator, addGraphOp_val, Semiterm.val] using hz
        rw [oring_val_add ws v e]
        simp [ha, hb, hz', universe_add_ofNat]
      · intro hz
        refine (eval_ex).mpr ⟨Universe.ofNat (Semiterm.val (M := ℕ) v e (ws 0)),
          (eval_ex).mpr ⟨Universe.ofNat (Semiterm.val (M := ℕ) v e (ws 1)), ?_⟩⟩
        refine (eval_and_univ _ _).mpr ⟨?_, (eval_and_univ _ _).mpr ⟨?_, ?_⟩⟩
        · rw [applyGraph_eval, graphArgs2_out1_val_cons]
          exact (hs _).mpr rfl
        · rw [applyGraph_eval, graphArgs2_out0_val_cons]
          exact (ht _).mpr rfl
        · rw [oring_val_add ws v e] at hz
          simpa [eval_operator, addGraphOp_val, Semiterm.val, universe_add_ofNat] using hz
    | mul =>
      have hs := ih 0
      have ht := ih 1
      constructor
      · intro h
        rcases (eval_ex).mp h with ⟨xb, h1⟩
        rcases (eval_ex).mp h1 with ⟨ya, hbody⟩
        have hbody' := (eval_and_univ _ _).mp hbody
        obtain ⟨hs', hrest⟩ := hbody'
        have hrest' := (eval_and_univ _ _).mp hrest
        obtain ⟨ht', hz⟩ := hrest'
        have hs'' : (termGraph (ws 0)).Eval (xb :> (Universe.ofNat.{u} ∘ v))
            (Universe.ofNat.{u} ∘ e) := by
          rw [applyGraph_eval, graphArgs2_out1_val_cons] at hs'
          exact hs'
        have ht'' : (termGraph (ws 1)).Eval (ya :> (Universe.ofNat.{u} ∘ v))
            (Universe.ofNat.{u} ∘ e) := by
          rw [applyGraph_eval, graphArgs2_out0_val_cons] at ht'
          exact ht'
        have ha : xb = Universe.ofNat (Semiterm.val (M := ℕ) v e (ws 0)) := (hs xb).mp hs''
        have hb : ya = Universe.ofNat (Semiterm.val (M := ℕ) v e (ws 1)) := (ht ya).mp ht''
        have hz' : z = mul xb ya := by
          simpa [eval_operator, mulGraphOp_val, Semiterm.val] using hz
        rw [oring_val_mul ws v e]
        simp [ha, hb, hz', universe_mul_ofNat]
      · intro hz
        refine (eval_ex).mpr ⟨Universe.ofNat (Semiterm.val (M := ℕ) v e (ws 0)),
          (eval_ex).mpr ⟨Universe.ofNat (Semiterm.val (M := ℕ) v e (ws 1)), ?_⟩⟩
        refine (eval_and_univ _ _).mpr ⟨?_, (eval_and_univ _ _).mpr ⟨?_, ?_⟩⟩
        · rw [applyGraph_eval, graphArgs2_out1_val_cons]
          exact (hs _).mpr rfl
        · rw [applyGraph_eval, graphArgs2_out0_val_cons]
          exact (ht _).mpr rfl
        · rw [oring_val_mul ws v e] at hz
          simpa [eval_operator, mulGraphOp_val, Semiterm.val, universe_mul_ofNat] using hz

/-! ### Atomic and formula evaluation -/

lemma toSetRel_eval {ξ : Type*} {n : ℕ} {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (ts : Fin k → ArithmeticSemiterm ξ n) (v : Fin n → ℕ) (e : ξ → ℕ) :
    (toSetRel r ts).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) ↔
      Semiformula.Eval (M := ℕ) v e (rel r ts) := by
  match k, r with
  | 2, Language.ORing.Rel.eq =>
    constructor
    · intro h
      rcases (eval_ex).mp h with ⟨xb, h'⟩
      rcases (eval_ex).mp h' with ⟨ya, hbody⟩
      have h1 := (eval_and_univ (ya :> xb :> (Universe.ofNat.{u} ∘ v))
        (Universe.ofNat.{u} ∘ e)).mp hbody
      obtain ⟨hs, hrest⟩ := h1
      have h2 := (eval_and_univ (ya :> xb :> (Universe.ofNat.{u} ∘ v))
        (Universe.ofNat.{u} ∘ e)).mp hrest
      obtain ⟨ht, heq⟩ := h2
      have hs' : (termGraph (ts 0)).Eval (xb :> (Universe.ofNat.{u} ∘ v))
          (Universe.ofNat.{u} ∘ e) := by
        rw [applyGraph_eval, graphArgs1_out1_val_cons] at hs
        exact hs
      have ht' : (termGraph (ts 1)).Eval (ya :> (Universe.ofNat.{u} ∘ v))
          (Universe.ofNat.{u} ∘ e) := by
        rw [applyGraph_eval, graphArgs1_out0_val_cons] at ht
        exact ht
      have ha : xb = Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 0)) :=
        (termGraph_eval (ts 0) xb v e).mp hs'
      have hb : ya = Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 1)) :=
        (termGraph_eval (ts 1) ya v e).mp ht'
      have heq' : xb = ya := by
        simpa [eval_eq_cons] using heq
      exact universe_ofNat_injective (ha.symm.trans (heq'.trans hb))
    · intro h
      have h' : Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 0)) = Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 1)) :=
        congrArg Universe.ofNat h
      refine (eval_ex).mpr ⟨Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 0)), (eval_ex).mpr
        ⟨Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 1)), ?_⟩⟩
      refine (eval_and_univ _ _).mpr ⟨?_, (eval_and_univ _ _).mpr ⟨?_, ?_⟩⟩
      · rw [applyGraph_eval, graphArgs1_out1_val_cons]
        exact (termGraph_eval (ts 0) _ v e).mpr rfl
      · rw [applyGraph_eval, graphArgs1_out0_val_cons]
        exact (termGraph_eval (ts 1) _ v e).mpr rfl
      · simpa [eval_eq_cons] using h'
  | 2, Language.ORing.Rel.lt =>
    constructor
    · intro h
      rcases (eval_ex).mp h with ⟨xb, h'⟩
      rcases (eval_ex).mp h' with ⟨ya, hbody⟩
      have h1 := (eval_and_univ (ya :> xb :> (Universe.ofNat.{u} ∘ v))
        (Universe.ofNat.{u} ∘ e)).mp hbody
      obtain ⟨hs, hrest⟩ := h1
      have h2 := (eval_and_univ (ya :> xb :> (Universe.ofNat.{u} ∘ v))
        (Universe.ofNat.{u} ∘ e)).mp hrest
      obtain ⟨ht, hmem⟩ := h2
      have hs' : (termGraph (ts 0)).Eval (xb :> (Universe.ofNat.{u} ∘ v))
          (Universe.ofNat.{u} ∘ e) := by
        rw [applyGraph_eval, graphArgs1_out1_val_cons] at hs
        exact hs
      have ht' : (termGraph (ts 1)).Eval (ya :> (Universe.ofNat.{u} ∘ v))
          (Universe.ofNat.{u} ∘ e) := by
        rw [applyGraph_eval, graphArgs1_out0_val_cons] at ht
        exact ht
      have ha : xb = Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 0)) :=
        (termGraph_eval (ts 0) xb v e).mp hs'
      have hb : ya = Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 1)) :=
        (termGraph_eval (ts 1) ya v e).mp ht'
      have hmem' : xb ∈ ya := by
        simpa [eval_mem_cons] using hmem
      subst ha; subst hb
      exact universe_ofNat_mem_iff.mp hmem'
    · intro h
      refine (eval_ex).mpr ⟨Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 0)), (eval_ex).mpr
        ⟨Universe.ofNat (Semiterm.val (M := ℕ) v e (ts 1)), ?_⟩⟩
      refine (eval_and_univ _ _).mpr ⟨?_, (eval_and_univ _ _).mpr ⟨?_, ?_⟩⟩
      · rw [applyGraph_eval, graphArgs1_out1_val_cons]
        exact (termGraph_eval (ts 0) _ v e).mpr rfl
      · rw [applyGraph_eval, graphArgs1_out0_val_cons]
        exact (termGraph_eval (ts 1) _ v e).mpr rfl
      · simpa [eval_mem_cons] using universe_ofNat_mem_iff.mpr h
  | 0, r =>
    cases r
  | 1, r =>
    cases r
  | k+3, r =>
    cases r

/-- General semantic lemma: `toSet` preserves satisfaction along the
isomorphism `ℕ ≅ ω` in `Universe.{u}`. The universe level is the
parameter `u` of `Universe.{u}`. -/
theorem toSet_eval {ξ : Type*} {n : ℕ} (ψ : ArithmeticSemiformula ξ n)
    (v : Fin n → ℕ) (e : ξ → ℕ) :
    (toSet ψ).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) ↔
      ψ.Eval v e := by
  induction ψ with
  | verum =>
    constructor <;> intro <;> trivial
  | falsum =>
    constructor <;> intro h <;> exact h.elim
  | rel r ts =>
    simpa [toSet] using toSetRel_eval r ts v e
  | nrel r ts =>
    simpa [toSet, eval_nrel, eval_rel] using
      (toSetRel_eval r ts v e).not
  | and φ ψ ihφ ihψ =>
    have hU : (toSet φ ⋏ toSet ψ).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) ↔
        (toSet φ).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) ∧
        (toSet ψ).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) := by
      simp
    have hN : (φ ⋏ ψ).Eval v e ↔ φ.Eval v e ∧ ψ.Eval v e := by
      simp
    change (toSet φ ⋏ toSet ψ).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) ↔
      (φ ⋏ ψ).Eval v e
    rw [hU, hN, ihφ v, ihψ v]
  | or φ ψ ihφ ihψ =>
    have hU : (toSet φ ⋎ toSet ψ).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) ↔
        (toSet φ).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) ∨
        (toSet ψ).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) := by
      simp
    have hN : (φ ⋎ ψ).Eval v e ↔ φ.Eval v e ∨ ψ.Eval v e := by
      simp
    change (toSet φ ⋎ toSet ψ).Eval (Universe.ofNat.{u} ∘ v) (Universe.ofNat.{u} ∘ e) ↔
      (φ ⋎ ψ).Eval v e
    rw [hU, hN, ihφ v, ihψ v]
  | all φ ih =>
    simp only [toSet, eval_ball, eval_operator]
    constructor
    · intro h m
      have := h (Universe.ofNat m)
      have hm : Universe.ofNat m ∈ (ω : Universe.{u}) :=
        (mem_ω_iff_exists_universe_ofNat _).mpr ⟨m, rfl⟩
      have hφ : (toSet φ).Eval (Universe.ofNat m :> (Universe.ofNat.{u} ∘ v))
          (Universe.ofNat.{u} ∘ e) := by
        simpa [isNatOp_val, Semiterm.val, hm] using this
      have hv : Universe.ofNat.{u} ∘ (m :> v) =
          Universe.ofNat m :> (Universe.ofNat.{u} ∘ v) := by
        funext i; cases i using Fin.cases <;> simp
      rw [← hv] at hφ
      exact (ih (m :> v)).mp hφ
    · intro h x hx
      have hxω : x ∈ (ω : Universe.{u}) := by
        simpa [isNatOp_val, Semiterm.val] using hx
      obtain ⟨m, rfl⟩ := (mem_ω_iff_exists_universe_ofNat x).mp hxω
      have hv : Universe.ofNat.{u} ∘ (m :> v) =
          Universe.ofNat m :> (Universe.ofNat.{u} ∘ v) := by
        funext i; cases i using Fin.cases <;> simp
      have hφ := (ih (m :> v)).mpr (h m)
      rw [hv] at hφ
      exact hφ
  | exs φ ih =>
    simp only [toSet, eval_bexs, eval_operator]
    constructor
    · rintro ⟨x, hx, hφ⟩
      have hxω : x ∈ (ω : Universe.{u}) := by
        simpa [isNatOp_val, Semiterm.val] using hx
      obtain ⟨m, rfl⟩ := (mem_ω_iff_exists_universe_ofNat x).mp hxω
      refine ⟨m, ?_⟩
      have hv : Universe.ofNat.{u} ∘ (m :> v) =
          Universe.ofNat m :> (Universe.ofNat.{u} ∘ v) := by
        funext i; cases i using Fin.cases <;> simp
      rw [← hv] at hφ
      exact (ih (m :> v)).mp hφ
    · rintro ⟨m, hφ⟩
      refine ⟨Universe.ofNat m, ?_, ?_⟩
      · simp [isNatOp_val, Semiterm.val, mem_ω_iff_exists_universe_ofNat]
      · have hv : Universe.ofNat.{u} ∘ (m :> v) =
          Universe.ofNat m :> (Universe.ofNat.{u} ∘ v) := by
          funext i; cases i using Fin.cases <;> simp
        simpa [hv] using (ih (m :> v)).mpr hφ

lemma toSet_neg {ξ : Type*} {n : ℕ} (ψ : ArithmeticSemiformula ξ n) :
    toSet (∼ψ) = ∼ toSet ψ := by
  induction ψ with
  | verum => rfl
  | falsum => rfl
  | rel => rfl
  | nrel => simp [toSet, neg_nrel, neg_rel]
  | and φ ψ ihφ ihψ =>
    change toSet (∼φ ⋎ ∼ψ) = ∼(toSet φ ⋏ toSet ψ)
    simp only [toSet, ihφ, ihψ]
    rfl
  | or φ ψ ihφ ihψ =>
    change toSet (∼φ ⋏ ∼ψ) = ∼(toSet φ ⋎ toSet ψ)
    simp only [toSet, ihφ, ihψ]
    rfl
  | all φ ih =>
    change toSet (∃¹ (∼φ)) = ∃¹[isNatOp.operator ![#0]] (∼ toSet φ)
    simp only [toSet, ih]
  | exs φ ih =>
    change toSet (∀¹ (∼φ)) = ∀¹[isNatOp.operator ![#0]] (∼ toSet φ)
    simp only [toSet, ih]

lemma toSet_eval_sentence (σ : ArithmeticSentence) :
    (toSet σ).Realize (Universe.{u}) ↔ σ.Realize ℕ := by
  have hv : (Universe.ofNat.{u} ∘ ![]) = (![ ] : Fin 0 → Universe.{u}) :=
    funext fun i => i.elim0
  have he : (Universe.ofNat.{u} ∘ Empty.elim : Empty → Universe.{u}) = Empty.elim :=
    funext fun x => nomatch x
  have h := toSet_eval (ξ := Empty) (n := 0) σ ![] Empty.elim
  rw [hv, he] at h
  simpa [Realize] using h

/-- The Clay sentence in the language of set theory is the image of
`σ_SAT` under the general syntactic translation `toSet`. It is not
hand-written. -/
noncomputable def φ_Clay : SetTheorySentence := toSet σ_SAT

/-- Satisfaction of `φ_Clay` in `Universe.{u}` is the Clay Millennium
statement. The universe level is the parameter `u` of `Universe.{u}`
(the same polymorphism as `Universe` itself). -/
theorem universe_models_φ_Clay_iff :
    Universe.{u}↓[ℒₛₑₜ] ⊧ φ_Clay ↔ Millennium.ClayPVersusNP := by
  simpa [φ_Clay, models_iff, toSet_eval_sentence] using
    nat_models_σ_SAT_iff

lemma universe_models_neg_iff {σ : Sentence ℒₛₑₜ} :
    Universe.{u}↓[ℒₛₑₜ] ⊧ ∼σ ↔ ¬ (Universe.{u}↓[ℒₛₑₜ] ⊧ σ) := by
  simp [models_iff, Realize, EvalAux_neg]

/-- Negation side of `universe_models_φ_Clay_iff`. -/
theorem universe_models_neg_φ_Clay_iff :
    Universe.{u}↓[ℒₛₑₜ] ⊧ ∼φ_Clay ↔ ¬ Millennium.ClayPVersusNP :=
  universe_models_neg_iff.trans universe_models_φ_Clay_iff.not

end PCNPStep2

#print axioms PCNPStep2.universe_models_φ_Clay_iff
#print axioms PCNPStep2.universe_models_neg_φ_Clay_iff
#print axioms PCNPStep2.toSet_eval
#print axioms PCNPStep2.nat_models_σ_SAT_iff
