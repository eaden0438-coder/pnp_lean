/-
  Mutual lock of both ends,
  stated purely at the derivation level under Entailment.Consistent 𝗭𝗙𝗖:
  if the = end is derived (𝗭𝗙𝗖 ⊢ φ_Clay), no judgement step occurs in any cut-free proof of ∼φ_Clay (Bounce_8_3); and vice versa.
  Uses only Foundation's inconsistent_of_provable_of_unprovable and bounce_8_x_of_bridge; no extra defs/premises/axioms/models; φ_Clay unchanged.
-/
import PCNPStep2.BounceAttempt
import Foundation.Propositional.Entailment.Int

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- Under consistency, both ends cannot be derived simultaneously. -/
theorem not_both_ends_Con (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ¬ ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)) := by
  rintro ⟨h1, h2⟩
  exact hCon.not_inc (Entailment.inconsistent_of_provable_of_unprovable h1 h2)

/-- Mutual lock (reaching = blocks ≠): under consistency and 𝗭𝗙𝗖 ⊢ φ_Clay, Bounce_8_3 holds. -/
theorem bounce_8_3_of_eq_end_Con (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (h : 𝗭𝗙𝗖 ⊢ φ_Clay) : Bounce_8_3 :=
  bounce_8_3_of_bridge fun h' => not_both_ends_Con hCon ⟨h, h'⟩

/-- Mutual lock (reaching ≠ blocks =): under consistency and 𝗭𝗙𝗖 ⊢ ∼φ_Clay, Bounce_8_2 holds. -/
theorem bounce_8_2_of_ne_end_Con (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (h : 𝗭𝗙𝗖 ⊢ ∼φ_Clay) : Bounce_8_2 :=
  bounce_8_2_of_bridge fun h' => not_both_ends_Con hCon ⟨h', h⟩

end PCNPStep2

#print axioms PCNPStep2.not_both_ends_Con
#print axioms PCNPStep2.bounce_8_3_of_eq_end_Con
#print axioms PCNPStep2.bounce_8_2_of_ne_end_Con
