/-
   两端互锁，
  在路线 A 的前提（Entailment.Consistent 𝗭𝗙𝗖）下，纯推导层面写出：
  = 端走到（𝗭𝗙𝗖 ⊢ φ_Clay）时，≠ 端的判定步在任何不含切的 ∼φ_Clay 证明里都不出现（Bounce_8_3）；反过来同样。
  只用 Foundation 的 inconsistent_of_provable_of_unprovable 与 bounce_8_x_of_bridge；不加定义、前提、公理；不用模型/可靠性；φ_Clay 不动。
-/
import PCNPStep2.BounceAttempt
import Foundation.Propositional.Entailment.Int

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- 规则合法时，两端不能都被推出。 -/
theorem not_both_ends_Con (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ¬ ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)) := by
  rintro ⟨h1, h2⟩
  exact hCon.not_inc (Entailment.inconsistent_of_provable_of_unprovable h1 h2)

/-- 互锁（= 端走到则 ≠ 端被撞回）：规则合法且 𝗭𝗙𝗖 ⊢ φ_Clay 时，Bounce_8_3。 -/
theorem bounce_8_3_of_eq_end_Con (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (h : 𝗭𝗙𝗖 ⊢ φ_Clay) : Bounce_8_3 :=
  bounce_8_3_of_bridge fun h' => not_both_ends_Con hCon ⟨h, h'⟩

/-- 互锁（≠ 端走到则 = 端被撞回）：规则合法且 𝗭𝗙𝗖 ⊢ ∼φ_Clay 时，Bounce_8_2。 -/
theorem bounce_8_2_of_ne_end_Con (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (h : 𝗭𝗙𝗖 ⊢ ∼φ_Clay) : Bounce_8_2 :=
  bounce_8_2_of_bridge fun h' => not_both_ends_Con hCon ⟨h', h⟩

end PCNPStep2

#print axioms PCNPStep2.not_both_ends_Con
#print axioms PCNPStep2.bounce_8_3_of_eq_end_Con
#print axioms PCNPStep2.bounce_8_2_of_ne_end_Con
