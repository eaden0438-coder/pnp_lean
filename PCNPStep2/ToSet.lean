/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Foundation.FirstOrder.Arithmetic.Basic.Misc
import PCNPStep2.OmegaArith

/-!
# Syntactic translation of `ℒₒᵣ` formulas into `ℒₛₑₜ`

`toSet` is a purely syntactic map
`ArithmeticSemiformula ξ n → SetTheorySemiformula ξ n`. It

* relativizes every quantifier to `isNat` (membership in the unique
  set defined by Foundation's `isω`), and
* replaces the function symbols `0, 1, +, ×` and the relations `=`, `<`
  of `ℒₒᵣ` by `ℒₛₑₜ` graphs: emptiness, successor of emptiness, the
  `NaturalNumberRec` graphs `addGraph`/`mulGraph`, equality, and
  membership (the von Neumann order on `ω`).

Because `ℒₛₑₜ` is relational, terms are translated through their
graphs (`termGraph`). The construction does not use
`DirectTranslation` (whose structure fields would require
`𝗭𝗙𝗖 ⊢` totality and functionality). Those proofs, once available,
can instantiate `DirectTranslation 𝗭𝗙𝗖 ℒₒᵣ` with the same defining
formulas; this file does not prove any entailment statement.

`φ_Clay` is defined as `toSet σ_SAT` in `PCNPStep2.PhiClay`.
-/

open FFL
open FFL.FirstOrder
open FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Semiformula

namespace PCNPStep2

/-- Shift a bound index of a term-graph (output at `#0`, original
variables at `#1, …`) by `k` extra binders. -/
def shiftBound {n k : ℕ} (i : Fin (n + 1)) : Fin (n + k + 1) :=
  ⟨i.val + k, by
    convert Nat.add_lt_add_right i.isLt k using 1
    ac_rfl⟩

/-- Arguments for substituting a term-graph of arity `n + 1` into a
context of arity `n + k + 1`: the graph's output slot is sent to
`out`, and the original bound variables are shifted by `k`. -/
def graphArgs {ξ : Type*} {n : ℕ} (k : ℕ) (out : Fin (n + k + 1)) :
    Fin (n + 1) → Semiterm ℒₛₑₜ ξ (n + k + 1) :=
  fun i => if i.val = 0 then #out else #(shiftBound (k := k) i)

/-- Apply a term-graph formula in a larger context. -/
def applyGraph {ξ : Type*} {n : ℕ} (k : ℕ) (out : Fin (n + k + 1))
    (φ : SetTheorySemiformula ξ (n + 1)) : SetTheorySemiformula ξ (n + k + 1) :=
  Rew.subst (graphArgs k out) ▹ φ

def isEmptyOp : Semiformula.Operator ℒₛₑₜ 1 := ⟨isEmpty⟩
def oneGraphOp : Semiformula.Operator ℒₛₑₜ 1 := ⟨oneGraph⟩
def addGraphOp : Semiformula.Operator ℒₛₑₜ 3 := ⟨addGraph⟩
def mulGraphOp : Semiformula.Operator ℒₛₑₜ 3 := ⟨mulGraph⟩
def isNatOp : Semiformula.Operator ℒₛₑₜ 1 := ⟨isNat⟩

/-- Graph of an `ℒₒᵣ` term: `termGraph t` at assignment `z :> b` means
`z` is the value of `t` under `b`. -/
def termGraph {ξ : Type*} {n : ℕ} (t : ArithmeticSemiterm ξ n) :
    SetTheorySemiformula ξ (n + 1) :=
  match t with
  | Semiterm.bvar x => rel Language.Eq.eq ![#0, #(x.succ)]
  | Semiterm.fvar x => rel Language.Eq.eq ![#0, &x]
  | Semiterm.func f v =>
    match f with
    | Language.ORing.Func.zero => isEmptyOp.operator ![#0]
    | Language.ORing.Func.one => oneGraphOp.operator ![#0]
    | Language.ORing.Func.add =>
        ∃¹ ∃¹ (
          applyGraph (n := n) 2 1 (termGraph (v 0)) ⋏
          applyGraph (n := n) 2 0 (termGraph (v 1)) ⋏
          addGraphOp.operator ![#2, #1, #0])
    | Language.ORing.Func.mul =>
        ∃¹ ∃¹ (
          applyGraph (n := n) 2 1 (termGraph (v 0)) ⋏
          applyGraph (n := n) 2 0 (termGraph (v 1)) ⋏
          mulGraphOp.operator ![#2, #1, #0])

/-- Atomic translation of an `ℒₒᵣ` relation applied to terms. Equality
becomes equality of the term graphs; `<` becomes membership (von
Neumann order). -/
def toSetRel {ξ : Type*} {n : ℕ} :
    {k : ℕ} → (ℒₒᵣ).Rel k → (Fin k → ArithmeticSemiterm ξ n) →
      SetTheorySemiformula ξ n
  | 2, Language.ORing.Rel.eq, v =>
      ∃¹ ∃¹ (
        applyGraph (n := n) 1 1 (termGraph (v 0)) ⋏
        applyGraph (n := n) 1 0 (termGraph (v 1)) ⋏
        rel Language.Eq.eq ![#1, #0])
  | 2, Language.ORing.Rel.lt, v =>
      ∃¹ ∃¹ (
        applyGraph (n := n) 1 1 (termGraph (v 0)) ⋏
        applyGraph (n := n) 1 0 (termGraph (v 1)) ⋏
        rel Language.Mem.mem ![#1, #0])
  | _, _, _ => ⊥

/-- Syntactic translation of arithmetic formulas into the language of
set theory, by relativization to `isNat` and replacement of the
arithmetic primitives by their `ℒₛₑₜ` graphs. -/
def toSet {ξ : Type*} {n : ℕ} :
    ArithmeticSemiformula ξ n → SetTheorySemiformula ξ n
  | ⊤ => ⊤
  | ⊥ => ⊥
  | rel r v => toSetRel r v
  | nrel r v => ∼ toSetRel r v
  | φ ⋏ ψ => toSet φ ⋏ toSet ψ
  | φ ⋎ ψ => toSet φ ⋎ toSet ψ
  | ∀¹ φ => ∀¹[isNatOp.operator ![#0]] (toSet φ)
  | ∃¹ φ => ∃¹[isNatOp.operator ![#0]] (toSet φ)

end PCNPStep2
