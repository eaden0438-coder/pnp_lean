/-
  Proving 8.2 and 8.3 bounce-back along chain (a)-(c): the part that closes in E.
  Statements (Delivery.lean, Statements.lean) are unchanged. No sorry, no new axioms, no new definitions.
  * (a) The delivery step must exist (delivery_8_2 / delivery_8_3); delivering = makes the Clay statement hold (delivery_is_shortcut).
  * Bounce 8.2 and Bridge 8.2 are equivalent in E (cut elimination via Hauptsatz, then delivery_8_2); likewise for 8.3.
  * Consequently: when the Clay statement fails, Bounce 8.2 holds; when it holds, Bounce 8.3 holds; at least one holds.
  This file records the exact equivalence between bounce-back and bridge statements.
-/
import PCNPStep2.Forcing
import Foundation.FirstOrder.LK.Hauptsatz

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- Whenever 𝗭𝗙𝗖 ⊢ σ, there is a cut-free 𝗭𝗙𝗖 proof (Foundation `hauptsatz`, same axioms). -/
theorem exists_cutFree_proof {σ : Sentence ℒₛₑₜ} (h : 𝗭𝗙𝗖 ⊢ σ) :
    ∃ p : 𝗭𝗙𝗖.Proof σ, LK.Derivation.IsCutFree p.derivation := by
  obtain ⟨p⟩ := h
  exact ⟨⟨p.axioms, p.axioms_mem, (LK.Derivation.Canonical.hauptsatz p.derivation).val⟩,
    (LK.Derivation.Canonical.hauptsatz p.derivation).property⟩

/-- Bridge 8.2 implies Bounce 8.2 (no premises needed). -/
theorem bounce_8_2_of_bridge (hBr : Bridge_8_2) : Bounce_8_2 := by
  intro p _ _ _ _ _ _ _
  exact hBr ⟨p⟩

/-- Bridge 8.3 implies Bounce 8.3 (no premises needed). -/
theorem bounce_8_3_of_bridge (hBr : Bridge_8_3) : Bounce_8_3 := by
  intro p _ _ _ _ _ _
  exact hBr ⟨p⟩

/-- Under hCon (consistency of the rules), Bounce 8.2 is equivalent to Bridge 8.2. -/
theorem bounce_8_2_iff_bridge (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_2 ↔ Bridge_8_2 := by
  constructor
  · intro hB h
    obtain ⟨p, hp⟩ := exists_cutFree_proof h
    obtain ⟨Γ, ψ, t, s, hψ, hs⟩ := delivery_8_2 hCon p hp
    exact hB p hp Γ ψ t s hψ hs
  · exact bounce_8_2_of_bridge

/-- Under hCon, Bounce 8.3 is equivalent to Bridge 8.3. -/
theorem bounce_8_3_iff_bridge (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 ↔ Bridge_8_3 := by
  constructor
  · intro hB h
    obtain ⟨p, hp⟩ := exists_cutFree_proof h
    obtain ⟨Γ, ψ, s, hψ, hs⟩ := delivery_8_3 hCon p hp
    exact hB p hp Γ ψ s hψ hs
  · exact bounce_8_3_of_bridge

/-- When the Clay statement fails, Bounce 8.2 holds (delivering = would force the Clay statement). -/
theorem bounce_8_2_of_not_clay (hC : ¬ Millennium.ClayPVersusNP) : Bounce_8_2 :=
  bounce_8_2_of_bridge fun h ↦ hC (delivery_is_shortcut h)

/-- When the Clay statement holds, Bounce 8.3 holds (a final negative judgement would force its negation). -/
theorem bounce_8_3_of_clay (hC : Millennium.ClayPVersusNP) : Bounce_8_3 :=
  bounce_8_3_of_bridge fun h ↦ delivery_ne_is_judgement h hC

/-- At least one of the two bounce-back statements holds (by classical case split). -/
theorem bounce_8_2_or_8_3 : Bounce_8_2 ∨ Bounce_8_3 := by
  by_cases hC : Millennium.ClayPVersusNP
  · exact Or.inr (bounce_8_3_of_clay hC)
  · exact Or.inl (bounce_8_2_of_not_clay hC)

/-- The core statement is equivalent to both bounce-back statements holding simultaneously. -/
theorem core_iff_bounces (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    P_C_NP_Core ↔ Bounce_8_2 ∧ Bounce_8_3 := by
  rw [bounce_8_2_iff_bridge hCon, bounce_8_3_iff_bridge hCon]

/-- Bounce 8.2 ⇔ (Clay statement holds → Bridge 8.2); likewise for 8.3. -/
theorem bounce_8_2_iff_clay_imp (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    Bounce_8_2 ↔ (Millennium.ClayPVersusNP → Bridge_8_2) := by
  rw [bounce_8_2_iff_bridge hCon]
  constructor
  · exact fun h _ ↦ h
  · intro h hp
    exact h (delivery_is_shortcut hp) hp

theorem bounce_8_3_iff_not_clay_imp (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    Bounce_8_3 ↔ (¬ Millennium.ClayPVersusNP → Bridge_8_3) := by
  rw [bounce_8_3_iff_bridge hCon]
  constructor
  · exact fun h _ ↦ h
  · intro h hp
    exact h (delivery_ne_is_judgement hp) hp

end PCNPStep2

#print axioms PCNPStep2.exists_cutFree_proof
#print axioms PCNPStep2.bounce_8_2_of_bridge
#print axioms PCNPStep2.bounce_8_3_of_bridge
#print axioms PCNPStep2.bounce_8_2_iff_bridge
#print axioms PCNPStep2.bounce_8_3_iff_bridge
#print axioms PCNPStep2.bounce_8_2_of_not_clay
#print axioms PCNPStep2.bounce_8_3_of_clay
#print axioms PCNPStep2.bounce_8_2_or_8_3
#print axioms PCNPStep2.core_iff_bounces
#print axioms PCNPStep2.bounce_8_2_iff_clay_imp
#print axioms PCNPStep2.bounce_8_3_iff_not_clay_imp
