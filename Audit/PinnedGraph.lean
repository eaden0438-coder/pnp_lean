import PCNPStep2.PinnedAcc
import Audit.Diag

/-! # the pinned `acceptsWithin` graph, the pinned endpoint `σOfPinned`, `ρDiagPinned`

All formulas here are built from the explicit codes `c_poly` and `c_acc` through Foundation's
`code` (no `codeOfPartrec'`, no `Classical.epsilon` in the definitions). Their ℕ-meaning is read off
with Foundation's public `models_code` (semantic-agreement lemmas only; nothing here is a PA
derivation). -/

set_option linter.all false

open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Semiformula

namespace PCNPStep2.Pin

/-- On ℕ the pinned graph and the official `polyBoundGraph` define the same relation. -/
theorem polyBoundGraphPinned_agree (t x k : ℕ) :
    polyBoundGraphPinned.Evalb (t :> ![x, k]) ↔ polyBoundGraph.Evalb (t :> ![x, k]) := by
  rw [polyBoundGraphPinned_spec, polyBoundGraph_eq]

/-- The graph of `acceptsChar`, written with the explicit code `c_acc`. -/
def acceptsWithinGraphPinned : ArithmeticSemisentence 4 := code c_acc

theorem acceptsWithinGraphPinned_sigma1 :
    FFL.FirstOrder.Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 acceptsWithinGraphPinned := code_sigma_one c_acc

theorem acceptsWithinGraphPinned_spec (y e x t : ℕ) :
    acceptsWithinGraphPinned.Evalb (y :> ![e, x, t]) ↔ y = acceptsChar (List.Vector.ofFn ![e, x, t]) := by
  rw [acceptsWithinGraphPinned, models_code c_acc_eval y ![e, x, t]]
  simp [eq_comm]

/-- On ℕ the pinned graph and the official `acceptsWithinGraph` define the same relation. -/
theorem acceptsWithinGraphPinned_agree (y e x t : ℕ) :
    acceptsWithinGraphPinned.Evalb (y :> ![e, x, t]) ↔ acceptsWithinGraph.Evalb (y :> ![e, x, t]) := by
  rw [acceptsWithinGraphPinned_spec, acceptsWithinGraph_spec]

/-- `AcceptsWithin(e,x,t)` from the pinned graph (output value `1`), same shape as the official one. -/
def acceptsWithinFormulaPinned : ArithmeticSemisentence 3 := acceptsWithinGraphPinned /[‘1’, #0, #1, #2]

theorem acceptsWithinFormulaPinned_spec (e x t : ℕ) :
    acceptsWithinFormulaPinned.Evalb ![e, x, t] ↔ acceptsWithin e x t := by
  have hgraph : acceptsWithinFormulaPinned.Evalb ![e, x, t] ↔
      acceptsWithinGraphPinned.Evalb (1 :> ![e, x, t]) := by
    simp [acceptsWithinFormulaPinned, Semiformula.eval_substs]
  refine hgraph.trans ?_
  rw [acceptsWithinGraphPinned_spec, acceptsChar_ofFn, ← acceptsWithinCheck_eq_true_iff]
  cases acceptsWithinCheck e x t <;> simp

theorem acceptsWithinFormulaPinned_agree (e x t : ℕ) :
    acceptsWithinFormulaPinned.Evalb ![e, x, t] ↔ acceptsWithinFormula.Evalb ![e, x, t] := by
  rw [acceptsWithinFormulaPinned_spec, acceptsWithinFormula_spec]

/-- The window matrix with the pinned components: literally `accessMatrix` (see `matOfPinned_access`),
written out so that the definition stays computable data (`accessMatrix` is only marked noncomputable). -/
def matOfPinned (ρ : ArithmeticSemisentence 1) : ArithmeticSemisentence 4 :=
  polyBoundGraphPinned /[#0, #1, #2] ⋏ ((acceptsWithinFormulaPinned /[#3, #1, #0]) 🡘 (ρ /[#1]))

theorem matOfPinned_access (ρ : ArithmeticSemisentence 1) :
    matOfPinned ρ = accessMatrix polyBoundGraphPinned acceptsWithinFormulaPinned ρ := rfl

/-- `∃e ∃k ∀x ∃t (t = |x|^k+k ∧ (acceptsWithin e x t ↔ ρ x))`, pinned components. -/
def σOfPinned (ρ : ArithmeticSemisentence 1) : ArithmeticSentence := ∃¹ ∃¹ ∀¹ ∃¹ matOfPinned ρ

/-- The diagonal predicate with the pinned components (same shape as `ρDiag`). -/
def ρDiagPinned : ArithmeticSemisentence 1 :=
  ∃¹ (polyBoundGraphPinned /[#0, #1, #1] ⋏ ∼(acceptsWithinFormulaPinned /[#1, #1, #0]))

theorem ρDiagPinned_spec (x : ℕ) : ρDiagPinned.Evalb ![x] ↔ ¬ acceptsWithin x x (polyBound x x) := by
  unfold ρDiagPinned
  have hb : ∀ t : ℕ, (polyBoundGraphPinned /[#0, #1, #1]).Evalb (t :> ![x]) ↔ t = polyBound x x := by
    intro t
    rw [← polyBoundGraphPinned_spec]
    simp [Semiformula.eval_substs]
  have ha : ∀ t : ℕ, (acceptsWithinFormulaPinned /[#1, #1, #0]).Evalb (t :> ![x]) ↔ acceptsWithin x x t := by
    intro t
    rw [← acceptsWithinFormulaPinned_spec]
    simp [Semiformula.eval_substs]
  simp [hb, ha]

theorem ρDiagPinned_agree (x : ℕ) : ρDiagPinned.Evalb ![x] ↔ ρDiag.Evalb ![x] := by
  rw [ρDiagPinned_spec, ρDiag_spec]

lemma matOfPinned_spec (ρ : ArithmeticSemisentence 1) (t x k e : ℕ) :
    (matOfPinned ρ).Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x t ↔ ρ.Evalb ![x]) := by
  rw [matOfPinned_access]; unfold accessMatrix
  simp [Semiformula.eval_substs]
  exact and_congr (polyBoundGraphPinned_spec t x k) (iff_congr (acceptsWithinFormulaPinned_spec e x t) Iff.rfl)

theorem models_σOfPinned (ρ : ArithmeticSemisentence 1) :
    ℕ↓[ℒₒᵣ] ⊧ σOfPinned ρ ↔ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ ρ.Evalb ![x] := by
  rw [models_iff]
  unfold σOfPinned
  simp only [eval_ex, eval_all]
  refine exists_congr fun e => exists_congr fun k => forall_congr' fun x => ?_
  constructor
  · rintro ⟨t, ht⟩
    have h := (matOfPinned_spec ρ t x k e).mp ht
    exact h.1 ▸ h.2
  · intro h
    exact ⟨polyBound x k, (matOfPinned_spec ρ (polyBound x k) x k e).mpr ⟨rfl, h⟩⟩

/-- ℕ-agreement of the pinned endpoint with the official-component endpoint, for every ρ. -/
theorem σOfPinned_agree (ρ : ArithmeticSemisentence 1) :
    ℕ↓[ℒₒᵣ] ⊧ σOfPinned ρ ↔ ℕ↓[ℒₒᵣ] ⊧ σOf ρ := by
  rw [models_σOfPinned, models_σOf]

/-- ℕ-agreement of the pinned diagonal endpoint with `σOf ρDiag`. -/
theorem σOfPinned_diag_agree : ℕ↓[ℒₒᵣ] ⊧ σOfPinned ρDiagPinned ↔ ℕ↓[ℒₒᵣ] ⊧ σOf ρDiag := by
  rw [models_σOfPinned, models_σOf]
  simp only [ρDiagPinned_agree]

theorem diagPinned_models : ℕ↓[ℒₒᵣ] ⊧ σOfPinned ρDiagPinned ↔
    ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ ¬ acceptsWithin x x (polyBound x x) := by
  rw [models_σOfPinned]; simp only [ρDiagPinned_spec]

end PCNPStep2.Pin
