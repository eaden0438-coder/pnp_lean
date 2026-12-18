/-
  What delivering = / delivering ≠ forces in E (formalization of 8.1-8.3).
  * If 𝗭𝗙𝗖 proves φ_Clay, then ClayPVersusNP holds (SAT ∈ P), and the proof contains the delivery step (delivery_8_2).
  * If 𝗭𝗙𝗖 proves ∼φ_Clay, then ¬ClayPVersusNP holds (SAT ∉ P), and the proof contains the final-judgement step (delivery_8_3).
  Uses Foundation first-order soundness `models_of_provable`, `Universe.models_zfc`,
  proved `universe_models_φ_Clay_iff` / `universe_models_neg_φ_Clay_iff`, and SAT ∈ P equivalence from ClaySentence.lean.
  Layer (1) remains bivalent: case split on ClayPVersusNP without writing ¬A ∧ ¬¬A.
  No sorry, no new axioms, no new definitions.
-/
import PCNPStep2.DeliveryProof
import PCNPStep2.ClaySentence

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Cslib.Complexity

namespace PCNPStep2

/-- Delivering =: if 𝗭𝗙𝗖 proves φ_Clay, then the Clay statement holds. -/
theorem delivery_is_shortcut : (𝗭𝗙𝗖 ⊢ φ_Clay) → Millennium.ClayPVersusNP := fun h ↦
  universe_models_φ_Clay_iff.{0}.mp (models_of_provable Universe.models_zfc h)

/-- Same, stated as SAT ∈ P (cslib, `encCNF`). -/
theorem delivery_is_shortcut_SAT : (𝗭𝗙𝗖 ⊢ φ_Clay) → SAT ∈ P encCNF := fun h ↦
  SAT_mem_P_iff_ClayPVersusNP.mpr (delivery_is_shortcut h)

/-- Delivering ≠ (final judgement): if 𝗭𝗙𝗖 proves ∼φ_Clay, then the Clay statement fails. -/
theorem delivery_ne_is_judgement : (𝗭𝗙𝗖 ⊢ ∼φ_Clay) → ¬ Millennium.ClayPVersusNP := fun h ↦
  universe_models_neg_φ_Clay_iff.{0}.mp (models_of_provable Universe.models_zfc h)

/-- Same, stated as SAT ∉ P. -/
theorem delivery_ne_is_judgement_SAT : (𝗭𝗙𝗖 ⊢ ∼φ_Clay) → SAT ∉ P encCNF := fun h ↦
  not_SAT_mem_P_iff_not_ClayPVersusNP.mpr (delivery_ne_is_judgement h)

/-- At least one of the two bridges holds: by bivalent case split on ClayPVersusNP. -/
theorem bridge_8_2_or_8_3 : Bridge_8_2 ∨ Bridge_8_3 := by
  by_cases hC : Millennium.ClayPVersusNP
  · exact Or.inr fun h ↦ delivery_ne_is_judgement h hC
  · exact Or.inl fun h ↦ hC (delivery_is_shortcut h)

/-- Core statement ⇔ (if Clay holds then Bridge 8.2) ∧ (if Clay fails then Bridge 8.3). -/
theorem core_iff : P_C_NP_Core ↔
    (Millennium.ClayPVersusNP → Bridge_8_2) ∧ (¬ Millennium.ClayPVersusNP → Bridge_8_3) := by
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨fun _ ↦ h2, fun _ ↦ h3⟩
  · rintro ⟨h2, h3⟩
    by_cases hC : Millennium.ClayPVersusNP
    · exact ⟨h2 hC, fun h ↦ delivery_ne_is_judgement h hC⟩
    · exact ⟨fun h ↦ hC (delivery_is_shortcut h), h3 hC⟩

/-- Same, stated via SAT ∈ P. -/
theorem core_iff_SAT : P_C_NP_Core ↔
    (SAT ∈ P encCNF → Bridge_8_2) ∧ (SAT ∉ P encCNF → Bridge_8_3) := by
  rw [core_iff, SAT_mem_P_iff_ClayPVersusNP]

/-- Two consequences forced at 8.2: the delivery step is in the derivation, and the Clay statement holds. -/
theorem forced_8_2 (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (𝗭𝗙𝗖 ⊢ φ_Clay) → Delivery_8_2 ∧ Millennium.ClayPVersusNP := fun h ↦
  ⟨delivery_8_2 hCon, delivery_is_shortcut h⟩

/-- Two consequences forced at 8.3: the final-judgement step is in the derivation, and the Clay statement fails. -/
theorem forced_8_3 (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (𝗭𝗙𝗖 ⊢ ∼φ_Clay) → Delivery_8_3 ∧ ¬ Millennium.ClayPVersusNP := fun h ↦
  ⟨delivery_8_3 hCon, delivery_ne_is_judgement h⟩

end PCNPStep2

#print axioms PCNPStep2.delivery_is_shortcut
#print axioms PCNPStep2.delivery_is_shortcut_SAT
#print axioms PCNPStep2.delivery_ne_is_judgement
#print axioms PCNPStep2.delivery_ne_is_judgement_SAT
#print axioms PCNPStep2.bridge_8_2_or_8_3
#print axioms PCNPStep2.core_iff
#print axioms PCNPStep2.core_iff_SAT
#print axioms PCNPStep2.forced_8_2
#print axioms PCNPStep2.forced_8_3
