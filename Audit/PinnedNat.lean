import Audit.PinnedGraph

/-! # the ℕ-side conclusion `ℕ ⊧ ∼σOfPinned ρDiagPinned`

Finding: no clocking is needed for this ℕ theorem. The code `7` decodes to no bit string
(`decode7`), so `acceptsWithin e 7 t` is false for every machine `e` and time `t`, while
`ρDiagPinned 7` is true. So at `x = 7` no candidate `(e, k)` satisfies the clause. The diagonal predicate
is therefore already undecided on an input that is not well formed. -/

set_option linter.all false

open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Semiformula

namespace PCNPStep2.Pin

theorem not_acceptsWithin_seven (e t : ℕ) : ¬ acceptsWithin e 7 t := by
  unfold acceptsWithin
  rw [decode7]
  cases decode (α := Turing.MultiTapeTM.Universal.Desc) e <;> simp

theorem ρDiagPinned_seven : ρDiagPinned.Evalb ![7] := by
  rw [ρDiagPinned_spec]; exact not_acceptsWithin_seven _ _

/-- No `(e, k)` decides `ρDiagPinned` within `|x|^k+k`: the witness is `x = 7`. -/
theorem not_decides_ρDiagPinned :
    ¬ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ ρDiagPinned.Evalb ![x] := by
  rintro ⟨e, k, h⟩
  exact not_acceptsWithin_seven e _ ((h 7).mpr ρDiagPinned_seven)

theorem nat_not_models_σOfPinned_ρDiagPinned : ¬ ℕ↓[ℒₒᵣ] ⊧ σOfPinned ρDiagPinned := by
  rw [models_σOfPinned]; exact not_decides_ρDiagPinned

/-- **The ℕ-side conclusion.** -/
theorem nat_models_not_σOfPinned_ρDiagPinned : ℕ↓[ℒₒᵣ] ⊧ ∼σOfPinned ρDiagPinned := by
  have := nat_not_models_σOfPinned_ρDiagPinned
  rw [models_iff] at this ⊢
  simpa using this

/-- The same for the official-component sentence (via the ℕ-agreement lemma). -/
theorem nat_models_not_σOf_ρDiag : ℕ↓[ℒₒᵣ] ⊧ ∼σOf ρDiag := by
  have : ¬ ℕ↓[ℒₒᵣ] ⊧ σOf ρDiag := fun h => nat_not_models_σOfPinned_ρDiagPinned (σOfPinned_diag_agree.mpr h)
  rw [models_iff] at this ⊢
  simpa using this

end PCNPStep2.Pin
