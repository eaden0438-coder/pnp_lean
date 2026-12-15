import Audit.Diag
/-! the second compression (material).: every declaration resting on the old count
  (`readCount`, `FitOpen`, `SecondCompressionTaskR`, `TaskHanded`, `handed_*`) was archived to
  `archive-detours/old_rules/SecondCompression.lean.txt` (not built, not main line); the one rule set of the main
  line is `Audit/RulesM.lean`. What remains is the environment-side material (retention, absorption). -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2

section SecondCompression

/-! ### why the second compression is needed — a TASK the target hands, independent of the answer -/

/-! ### `FoldsLoss`, `six_fold`, `absorbs_folds`, `only_not_folds` moved (unchanged) to Audit/Defs.lean
  section Fold, so that the retention is derived from them. -/

/-- (2) ENVIRONMENT STRUCTURE: every operation closed under σ_SAT's environment (what the sentence itself offers),
  of every arity, is a projection (derived from the sentence: every presentation contains all 3-clause relations,
  Pol(3-SAT) = projections). This describes the environment; it says nothing about machines. -/
theorem envOfSat_structure_only_projections :
    ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS envOfSat f → ∃ i : Fin m, f = fun t => t i :=
  envOfSat_only

/-- (alias, historical name kept for Challenge stability) = `envOfSat_structure_only_projections`; the operations
  meant are the environment's closed operations, not a shortcut's. -/
theorem every_shortcut_op_is_projection :
    ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS envOfSat f → ∃ i : Fin m, f = fun t => t i :=
  envOfSat_structure_only_projections

/-- ENVIRONMENT STRUCTURE: no operation of σ_SAT's environment settles or combines readings. -/
theorem envOfSat_structure_not_folds : ¬ FoldsLoss envOfSat := only_not_folds envOfSat_only

/-- (alias) = `envOfSat_structure_not_folds`. -/
theorem envOfSat_not_folds : ¬ FoldsLoss envOfSat := envOfSat_structure_not_folds

/-- the derived retention of σ_SAT's environment is 1 (from its structure). -/
theorem envOfSat_retention : retention97 envOfSat = 1 := retention97_only envOfSat_only

/-! ### remaining looseness, moved from definition to theorem -/

theorem retention97_nonneg (Γ : LangS) : 0 ≤ retention97 Γ := by
  unfold retention97 retentionAt; positivity

open Classical in
/-- consequence (not a definition): the derived retention is 0 on absorbing environments and 1 otherwise; proved
  from `retention97_absorbs` / `retention97_noSchaefer`, i.e. from what the closed operations do. -/
theorem retention97_eq (Γ : LangS) : retention97 Γ = if AbsorbsLoss Γ then 0 else 1 := by
  by_cases h : AbsorbsLoss Γ
  · rw [if_pos h]; exact retention97_absorbs h
  · rw [if_neg h]
    have hN : NoSchaefer Γ := by unfold AbsorbsLoss at h; exact not_not.1 h
    exact retention97_noSchaefer hN

end SecondCompression

end PCNPStep2
