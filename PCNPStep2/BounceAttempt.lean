/-
  按 的链 (a)–(c) 去证 8.2、8.3 撞回：能在 E 里合上的部分。
  陈述（Delivery.lean、Statements.lean）一字未动（Compression 已移入 attic/）。无 sorry、无新公理、无新定义。
  * (a) 交出那一步一定在（delivery_8_2 / delivery_8_3），交出 = 则 Clay 陈述成立（delivery_is_shortcut）。
  * 撞回 8.2 与桥 8.2 在 E 里是同一句（借 Hauptsatz 去掉切，再用 delivery_8_2）；8.3 同样。
  * 由此：Clay 陈述不成立时 8.2 撞回成立；Clay 陈述成立时 8.3 撞回成立；两条至少一条成立。
  两条同时成立时 Lean 停在哪里，见 STEP2_FI_DESIGN.md §30。
-/
import PCNPStep2.Forcing
import Foundation.FirstOrder.LK.Hauptsatz

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- 𝗭𝗙𝗖 ⊢ σ 时，有一个不含切的 𝗭𝗙𝗖 证明（Foundation `hauptsatz`，所用公理不变）。 -/
theorem exists_cutFree_proof {σ : Sentence ℒₛₑₜ} (h : 𝗭𝗙𝗖 ⊢ σ) :
    ∃ p : 𝗭𝗙𝗖.Proof σ, LK.Derivation.IsCutFree p.derivation := by
  obtain ⟨p⟩ := h
  exact ⟨⟨p.axioms, p.axioms_mem, (LK.Derivation.Canonical.hauptsatz p.derivation).val⟩,
    (LK.Derivation.Canonical.hauptsatz p.derivation).property⟩

/-- 桥 8.2 给出撞回 8.2（不需要任何前提）。 -/
theorem bounce_8_2_of_bridge (hBr : Bridge_8_2) : Bounce_8_2 := by
  intro p _ _ _ _ _ _ _
  exact hBr ⟨p⟩

/-- 桥 8.3 给出撞回 8.3（不需要任何前提）。 -/
theorem bounce_8_3_of_bridge (hBr : Bridge_8_3) : Bounce_8_3 := by
  intro p _ _ _ _ _ _
  exact hBr ⟨p⟩

/-- 路线 A（hCon：这道题的规则本身合法）下，撞回 8.2 就是桥 8.2。 -/
theorem bounce_8_2_iff_bridge (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_2 ↔ Bridge_8_2 := by
  constructor
  · intro hB h
    obtain ⟨p, hp⟩ := exists_cutFree_proof h
    obtain ⟨Γ, ψ, t, s, hψ, hs⟩ := delivery_8_2 hCon p hp
    exact hB p hp Γ ψ t s hψ hs
  · exact bounce_8_2_of_bridge

/-- 路线 A 下，撞回 8.3 就是桥 8.3。 -/
theorem bounce_8_3_iff_bridge (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 ↔ Bridge_8_3 := by
  constructor
  · intro hB h
    obtain ⟨p, hp⟩ := exists_cutFree_proof h
    obtain ⟨Γ, ψ, s, hψ, hs⟩ := delivery_8_3 hCon p hp
    exact hB p hp Γ ψ s hψ hs
  · exact bounce_8_3_of_bridge

/-- Clay 陈述不成立时，8.2 撞回成立（交出 = 会逼出 Clay 陈述成立）。 -/
theorem bounce_8_2_of_not_clay (hC : ¬ Millennium.ClayPVersusNP) : Bounce_8_2 :=
  bounce_8_2_of_bridge fun h ↦ hC (delivery_is_shortcut h)

/-- Clay 陈述成立时，8.3 撞回成立（最后判定会逼出 Clay 陈述不成立）。 -/
theorem bounce_8_3_of_clay (hC : Millennium.ClayPVersusNP) : Bounce_8_3 :=
  bounce_8_3_of_bridge fun h ↦ delivery_ne_is_judgement h hC

/-- 两条撞回至少一条成立（层 (1) 二值分情形）。 -/
theorem bounce_8_2_or_8_3 : Bounce_8_2 ∨ Bounce_8_3 := by
  by_cases hC : Millennium.ClayPVersusNP
  · exact Or.inr (bounce_8_3_of_clay hC)
  · exact Or.inl (bounce_8_2_of_not_clay hC)

/-- 总定理核心就是两条撞回同时成立。 -/
theorem core_iff_bounces (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    P_C_NP_Core ↔ Bounce_8_2 ∧ Bounce_8_3 := by
  rw [bounce_8_2_iff_bridge hCon, bounce_8_3_iff_bridge hCon]

/-- 8.2 撞回 ⇔ “Clay 陈述成立 → 桥 8.2”；8.3 同样。 -/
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
