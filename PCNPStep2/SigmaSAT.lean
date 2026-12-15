/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPStep2.SigmaSATChar
import PCNPStep2.PinnedAcc

/-!
# Arithmetic formulas for acceptance, SAT, and the polynomial clock

AUDIT (audit repo only): the clock graph `polyBoundGraph` and the acceptance
graph `acceptsWithinGraph` are now spelled with the explicit standard codes `Pin.c_poly` / `Pin.c_acc`
through Foundation's `code`, instead of the `Classical.epsilon`-chosen `codeOfPartrec'`. The previous
ε-chosen formulas are kept as `polyBoundGraphEps` / `acceptsWithinGraphEps` / `acceptsWithinFormulaEps`,
and the `_agree_eps` lemmas below prove on ℕ that the new components define exactly the same relations
(`t = |x|^k + k`, resp. `y = [acceptsWithin e x t]`), so the meaning is unchanged. `satGraph` is unchanged.

  `σ_SAT`  :=  `∃ e ∃ k ∀ x ∃ t (PolyBound(x,k,t) ∧ (AcceptsWithin(e,x,t) ↔ Sat(x)))`
-/

open Encodable
open scoped FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2

open FFL.FirstOrder
open FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Semiformula

/-! ### Representing formulas -/

/-- (previous ε-chosen spelling, kept for the agreement lemmas) -/
noncomputable def acceptsWithinGraphEps : ArithmeticSemisentence 4 :=
  codeOfPartrec' (fun v => Part.some (acceptsChar v))

/-- (previous ε-chosen spelling, kept for the agreement lemmas) -/
noncomputable def acceptsWithinFormulaEps : ArithmeticSemisentence 3 :=
  acceptsWithinGraphEps /[‘1’, #0, #1, #2]

/-- (previous ε-chosen spelling, kept for the agreement lemmas) -/
noncomputable def polyBoundGraphEps : ArithmeticSemisentence 3 :=
  codeOfPartrec' (fun v => Part.some (polyBoundChar v))

/-- Graph of the characteristic function of `acceptsWithin`, spelled with the explicit code `c_acc`:
`Evalb (y :> ![e, x, t])` iff `y` is `1` or `0` according as the
decoded machine `e` accepts the decoded input `x` within `t` steps. -/
noncomputable def acceptsWithinGraph : ArithmeticSemisentence 4 := code Pin.c_acc

/-- The formula `AcceptsWithin(e,x,t)`, obtained by substituting the
output value `1` into the graph. -/
noncomputable def acceptsWithinFormula : ArithmeticSemisentence 3 :=
  acceptsWithinGraph /[‘1’, #0, #1, #2]

/-- Graph of the characteristic function of `SatNat`. -/
noncomputable def satGraph : ArithmeticSemisentence 2 :=
  codeOfPartrec' (fun v => Part.some (satChar v))

/-- The formula `Sat(x)`. -/
noncomputable def satFormula : ArithmeticSemisentence 1 :=
  satGraph /[‘1’, #0]

/-- Graph of the clock, spelled with the explicit code `c_poly`: `Evalb (t :> ![x, k])` iff `t = |x|^k + k`. -/
noncomputable def polyBoundGraph : ArithmeticSemisentence 3 := code Pin.c_poly

lemma acceptsWithinGraph_spec (y e x t : ℕ) :
    acceptsWithinGraph.Evalb (y :> ![e, x, t]) ↔
      y = acceptsChar (List.Vector.ofFn ![e, x, t]) := by
  rw [acceptsWithinGraph, models_code Pin.c_acc_eval y ![e, x, t]]
  simp [eq_comm]

lemma acceptsWithinGraphEps_spec (y e x t : ℕ) :
    acceptsWithinGraphEps.Evalb (y :> ![e, x, t]) ↔
      y = acceptsChar (List.Vector.ofFn ![e, x, t]) := by
  simpa [acceptsWithinGraphEps] using
    codeOfPartrec'_spec partrec'_acceptsChar (y := y) (v := ![e, x, t])

lemma satGraph_spec (y x : ℕ) :
    satGraph.Evalb (y :> ![x]) ↔ y = satChar (List.Vector.ofFn ![x]) := by
  simpa [satGraph] using
    codeOfPartrec'_spec partrec'_satChar (y := y) (v := ![x])

lemma polyBoundGraph_spec (t x k : ℕ) :
    polyBoundGraph.Evalb (t :> ![x, k]) ↔
      t = polyBoundChar (List.Vector.ofFn ![x, k]) := by
  rw [polyBoundGraph, models_code Pin.c_poly_eval t ![x, k]]
  simp [eq_comm]

lemma polyBoundGraphEps_spec (t x k : ℕ) :
    polyBoundGraphEps.Evalb (t :> ![x, k]) ↔
      t = polyBoundChar (List.Vector.ofFn ![x, k]) := by
  simpa [polyBoundGraphEps] using
    codeOfPartrec'_spec partrec'_polyBoundChar (y := t) (v := ![x, k])

/-- **ℕ-agreement (clock)**: the new `polyBoundGraph` and the previous ε-spelling define the same relation. -/
theorem polyBoundGraph_agree_eps (t x k : ℕ) :
    polyBoundGraph.Evalb (t :> ![x, k]) ↔ polyBoundGraphEps.Evalb (t :> ![x, k]) := by
  rw [polyBoundGraph_spec, polyBoundGraphEps_spec]

/-- **ℕ-agreement (acceptance graph)**. -/
theorem acceptsWithinGraph_agree_eps (y e x t : ℕ) :
    acceptsWithinGraph.Evalb (y :> ![e, x, t]) ↔ acceptsWithinGraphEps.Evalb (y :> ![e, x, t]) := by
  rw [acceptsWithinGraph_spec, acceptsWithinGraphEps_spec]

lemma acceptsWithinFormula_spec (e x t : ℕ) :
    acceptsWithinFormula.Evalb ![e, x, t] ↔ acceptsWithin e x t := by
  have hgraph : acceptsWithinFormula.Evalb ![e, x, t] ↔
      acceptsWithinGraph.Evalb (1 :> ![e, x, t]) := by
    simp [acceptsWithinFormula, Semiformula.eval_substs]
  refine hgraph.trans ?_
  rw [acceptsWithinGraph_spec, acceptsChar_ofFn, ← acceptsWithinCheck_eq_true_iff]
  cases acceptsWithinCheck e x t <;> simp

lemma satFormula_spec (x : ℕ) :
    satFormula.Evalb ![x] ↔ SatNat x := by
  have hgraph : satFormula.Evalb ![x] ↔ satGraph.Evalb (1 :> ![x]) := by
    simp [satFormula, Semiformula.eval_substs]
  refine hgraph.trans ?_
  rw [satGraph_spec, satChar_ofFn, ← satNatCheck_eq_true_iff]
  cases satNatCheck x <;> simp

lemma polyBoundGraph_eq (t x k : ℕ) :
    polyBoundGraph.Evalb (t :> ![x, k]) ↔ t = polyBound x k := by
  rw [polyBoundGraph_spec, polyBoundChar_ofFn]

lemma acceptsWithinFormulaEps_spec (e x t : ℕ) :
    acceptsWithinFormulaEps.Evalb ![e, x, t] ↔ acceptsWithin e x t := by
  have hgraph : acceptsWithinFormulaEps.Evalb ![e, x, t] ↔
      acceptsWithinGraphEps.Evalb (1 :> ![e, x, t]) := by
    simp [acceptsWithinFormulaEps, Semiformula.eval_substs]
  refine hgraph.trans ?_
  rw [acceptsWithinGraphEps_spec, acceptsChar_ofFn, ← acceptsWithinCheck_eq_true_iff]
  cases acceptsWithinCheck e x t <;> simp

/-- **ℕ-agreement (acceptance formula)**: both say `acceptsWithin e x t`. -/
theorem acceptsWithinFormula_agree_eps (e x t : ℕ) :
    acceptsWithinFormula.Evalb ![e, x, t] ↔ acceptsWithinFormulaEps.Evalb ![e, x, t] := by
  rw [acceptsWithinFormula_spec, acceptsWithinFormulaEps_spec]

/-- **ℕ-agreement (clock, as a function)**: the new clock graph is the graph of `polyBound`. -/
theorem polyBoundGraph_function (x k : ℕ) :
    polyBoundGraph.Evalb (polyBound x k :> ![x, k]) ∧ ∀ t, polyBoundGraph.Evalb (t :> ![x, k]) → t = polyBound x k :=
  ⟨(polyBoundGraph_eq _ x k).mpr rfl, fun t h => (polyBoundGraph_eq t x k).mp h⟩

/-! ### The sentence `σ_SAT` -/

/-- The matrix of `σ_SAT`:
`PolyBound(t,x,k) ∧ (AcceptsWithin(e,x,t) ↔ Sat(x))`,
with free variables in de Bruijn order `#0 = t`, `#1 = x`, `#2 = k`, `#3 = e`. -/
noncomputable def σ_SAT_matrix : ArithmeticSemisentence 4 :=
  polyBoundGraph /[#0, #1, #2] ⋏
    ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1]))

/-- The arithmetic sentence
`∃ e ∃ k ∀ x ∃ t (PolyBound(x,k,t) ∧ (AcceptsWithin(e,x,t) ↔ Sat(x)))`,
the graph form of `∃ e ∃ k ∀ x (AcceptsWithin(e,x,|x|^k+k) ↔ Sat(x))`. -/
noncomputable def σ_SAT : ArithmeticSentence :=
  ∃¹ ∃¹ ∀¹ ∃¹ σ_SAT_matrix

/-- Informal spelling `ℕ ⊧ₘ σ_SAT` is recorded as the Foundation form
`ℕ↓[ℒₒᵣ] ⊧ σ_SAT`, which is definitionally `σ_SAT.Realize ℕ`
(`FFL.FirstOrder.Tarski.models_iff`). -/
lemma σ_SAT_realize_iff_models : σ_SAT.Realize ℕ ↔ ℕ↓[ℒₒᵣ] ⊧ σ_SAT :=
  models_iff.symm

private lemma eval_substs_vec3 {φ : ArithmeticSemisentence 3}
    {t₀ t₁ t₂ : Semiterm ℒₒᵣ Empty 4} {b : Fin 4 → ℕ} :
    (φ /[t₀, t₁, t₂]).Evalb b ↔
      φ.Evalb ![(t₀.val b Empty.elim), (t₁.val b Empty.elim), (t₂.val b Empty.elim)] := by
  have hvec :
      (fun i : Fin 3 => Semiterm.val b Empty.elim (![t₀, t₁, t₂] i)) =
        ![t₀.val b Empty.elim, t₁.val b Empty.elim, t₂.val b Empty.elim] := by
    ext i
    fin_cases i <;> simp
  simp [Semiformula.eval_substs, Function.comp_def, hvec]

private lemma eval_substs_vec1 {φ : ArithmeticSemisentence 1}
    {t₀ : Semiterm ℒₒᵣ Empty 4} {b : Fin 4 → ℕ} :
    (φ /[t₀]).Evalb b ↔ φ.Evalb ![(t₀.val b Empty.elim)] := by
  have hvec : (fun _ : Fin 1 => Semiterm.val b Empty.elim t₀) = ![t₀.val b Empty.elim] := by
    ext i
    fin_cases i
    simp
  simp [Semiformula.eval_substs, Function.comp_def, hvec]

private lemma evalb_and {n} {φ ψ : ArithmeticSemisentence n} {b : Fin n → ℕ} :
    Evalb b (φ ⋏ ψ) ↔ Evalb b φ ∧ Evalb b ψ :=
  Iff.of_eq (FFL.LogicalConnective.HomClass.map_and (Evalb b) φ ψ)

private lemma evalb_iff {n} {φ ψ : ArithmeticSemisentence n} {b : Fin n → ℕ} :
    Evalb b (φ 🡘 ψ) ↔ (Evalb b φ ↔ Evalb b ψ) := by
  unfold FFL.LogicalConnective.iff
  rw [evalb_and]
  have himp {α β : ArithmeticSemisentence n} :
      Evalb b (α 🡒 β) = (Evalb b α → Evalb b β) :=
    FFL.LogicalConnective.HomClass.map_imply (Evalb b) α β
  simp [himp]
  exact iff_iff_implies_and_implies.symm

lemma σ_SAT_matrix_spec (t x k e : ℕ) :
    σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x t ↔ SatNat x) := by
  unfold σ_SAT_matrix
  have hbound :
      (polyBoundGraph /[#0, #1, #2]).Evalb (t :> x :> k :> e :> finZeroElim) ↔
        t = polyBound x k := by
    rw [eval_substs_vec3]
    simp [polyBoundGraph_eq]
  have hacc :
      (acceptsWithinFormula /[#3, #1, #0]).Evalb (t :> x :> k :> e :> finZeroElim) ↔
        acceptsWithin e x t := by
    rw [eval_substs_vec3]
    simp [acceptsWithinFormula_spec]
  have hsat :
      (satFormula /[#1]).Evalb (t :> x :> k :> e :> finZeroElim) ↔
        SatNat x := by
    rw [eval_substs_vec1]
    simp [satFormula_spec]
  rw [evalb_and, evalb_iff, hbound, hacc, hsat]

/-- Standard-model satisfaction of `σ_SAT` is the Lean arithmetic
characterization: some machine code `e` and degree `k` decide
`SatNat` within the clock `|x|^k+k`. -/
theorem nat_models_σ_SAT_iff_exists :
    ℕ↓[ℒₒᵣ] ⊧ σ_SAT ↔
      ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x := by
  rw [models_iff]
  unfold σ_SAT
  simp only [eval_ex, eval_all]
  refine exists_congr fun e => exists_congr fun k => forall_congr' fun x => ?_
  constructor
  · rintro ⟨t, ht⟩
    have h := (σ_SAT_matrix_spec t x k e).mp ht
    exact h.1 ▸ h.2
  · intro h
    exact ⟨polyBound x k, (σ_SAT_matrix_spec (polyBound x k) x k e).mpr ⟨rfl, h⟩⟩

end PCNPStep2
