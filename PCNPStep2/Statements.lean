/-
  Core statements for the Step-2 ZFC-side bridge (definitions and abbreviations only).
  States the syntactic derivability statements for φ_Clay and ∼φ_Clay
  in the Foundation ZFC formalization.

  E = 𝗭𝗙𝗖 (Foundation `ZermeloFraenkelChoice`, unchanged).
  φ_Clay = toSet σ_SAT (PCNPStep2/PhiClay.lean), proved faithful.
    universe_models_φ_Clay_iff     : Universe ⊧ φ_Clay  ↔ Millennium.ClayPVersusNP
    universe_models_neg_φ_Clay_iff : Universe ⊧ ∼φ_Clay ↔ ¬ Millennium.ClayPVersusNP
  Layer (1): ClayPVersusNP itself remains bivalent; this statement never writes ¬A ∧ ¬¬A.
  Layer (2): neither answer is delivered as a proof in E.
  Abbreviations for the core and bridge statements.
  This file contains only abbreviations and Iff.rfl; no sorry, no axioms, no proofs.
-/
import PCNPStep2.PhiClay

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- Core syntactic statement in 𝗭𝗙𝗖: neither φ_Clay (=) nor ∼φ_Clay (≠) is provable in 𝗭𝗙𝗖. -/
abbrev P_C_NP_Core : Prop := ¬ (𝗭𝗙𝗖 ⊢ φ_Clay) ∧ ¬ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)

/-- The abbreviation unfolds verbatim to Foundation's `Independent`. -/
theorem P_C_NP_Core_iff_Independent :
    P_C_NP_Core ↔ Entailment.Independent 𝗭𝗙𝗖 φ_Clay := Iff.rfl

/-- Bridge 8.2:
  any derivation in E towards = (φ_Clay) reaches the delivery step delivering a shortcut
  — a machine M and ∃k ∀n T_M(n) ≤ n^k+k (against U);
  stated using only Foundation's `⊢`, `𝗭𝗙𝗖`, and the proved faithful φ_Clay. -/
abbrev Bridge_8_2 : Prop := ¬ (𝗭𝗙𝗖 ⊢ φ_Clay)

/-- Bridge 8.3:
  any derivation in E towards ≠ (∼φ_Clay) reaches the final-judgement step asserting for all n that no such M exists,
  still bounded by U, with the contrasted polynomial-time machine falling under Proposition A;
  no such derivation exists. -/
abbrev Bridge_8_3 : Prop := ¬ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)

/-- The conjunction of both bridges is literally the core statement. -/
theorem P_C_NP_Core_iff_bridges : P_C_NP_Core ↔ Bridge_8_2 ∧ Bridge_8_3 := Iff.rfl

end PCNPStep2
