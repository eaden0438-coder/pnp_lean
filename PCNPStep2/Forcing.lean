/-
  交出 = / 交出 ≠ 在 E 里各自逼出什么(的 8.1–8.3；本文件只做形式化与验算）。
  * 𝗭𝗙𝗖 若证出 φ_Clay，则 ClayPVersusNP 成立（SAT ∈ P），并且证明里有交出那一步（delivery_8_2）。
  * 𝗭𝗙𝗖 若证出 ∼φ_Clay，则 ClayPVersusNP 不成立（SAT ∉ P），并且证明里有最后判定那一步（delivery_8_3）。
  用到：Foundation 一阶逻辑可靠性 `models_of_provable`、`Universe.models_zfc`、
  已证 `universe_models_φ_Clay_iff` / `universe_models_neg_φ_Clay_iff`、ClaySentence.lean 的 SAT ∈ P 等价。
  层 (1) 照样二值：这里只按 ClayPVersusNP 的真假分情形，不写 ¬A ∧ ¬¬A。
  无 sorry、无新公理、无新定义。
-/
import PCNPStep2.DeliveryProof
import PCNPStep2.ClaySentence

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Cslib.Complexity

namespace PCNPStep2

/-- 交出 =：𝗭𝗙𝗖 证出 φ_Clay，则 Clay 陈述成立。 -/
theorem delivery_is_shortcut : (𝗭𝗙𝗖 ⊢ φ_Clay) → Millennium.ClayPVersusNP := fun h ↦
  universe_models_φ_Clay_iff.{0}.mp (models_of_provable Universe.models_zfc h)

/-- 同上，写成 SAT ∈ P（cslib，`encCNF`）。 -/
theorem delivery_is_shortcut_SAT : (𝗭𝗙𝗖 ⊢ φ_Clay) → SAT ∈ P encCNF := fun h ↦
  SAT_mem_P_iff_ClayPVersusNP.mpr (delivery_is_shortcut h)

/-- 交出 ≠（最后判定）：𝗭𝗙𝗖 证出 ∼φ_Clay，则 Clay 陈述不成立。 -/
theorem delivery_ne_is_judgement : (𝗭𝗙𝗖 ⊢ ∼φ_Clay) → ¬ Millennium.ClayPVersusNP := fun h ↦
  universe_models_neg_φ_Clay_iff.{0}.mp (models_of_provable Universe.models_zfc h)

/-- 同上，写成 SAT ∉ P。 -/
theorem delivery_ne_is_judgement_SAT : (𝗭𝗙𝗖 ⊢ ∼φ_Clay) → SAT ∉ P encCNF := fun h ↦
  not_SAT_mem_P_iff_not_ClayPVersusNP.mpr (delivery_ne_is_judgement h)

/-- 两条桥至少一条成立：按 ClayPVersusNP 的真假（层 (1) 二值）分情形。 -/
theorem bridge_8_2_or_8_3 : Bridge_8_2 ∨ Bridge_8_3 := by
  by_cases hC : Millennium.ClayPVersusNP
  · exact Or.inr fun h ↦ delivery_ne_is_judgement h hC
  · exact Or.inl fun h ↦ hC (delivery_is_shortcut h)

/-- 总定理核心 ⇔ “若成立则桥 8.2”且“若不成立则桥 8.3”。 -/
theorem core_iff : P_C_NP_Core ↔
    (Millennium.ClayPVersusNP → Bridge_8_2) ∧ (¬ Millennium.ClayPVersusNP → Bridge_8_3) := by
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨fun _ ↦ h2, fun _ ↦ h3⟩
  · rintro ⟨h2, h3⟩
    by_cases hC : Millennium.ClayPVersusNP
    · exact ⟨h2 hC, fun h ↦ delivery_ne_is_judgement h hC⟩
    · exact ⟨fun h ↦ hC (delivery_is_shortcut h), h3 hC⟩

/-- 同上，写成 SAT ∈ P。 -/
theorem core_iff_SAT : P_C_NP_Core ↔
    (SAT ∈ P encCNF → Bridge_8_2) ∧ (SAT ∉ P encCNF → Bridge_8_3) := by
  rw [core_iff, SAT_mem_P_iff_ClayPVersusNP]

/-- 8.2 被逼出的两件事：交出那一步在推导里，且 Clay 陈述成立。 -/
theorem forced_8_2 (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (𝗭𝗙𝗖 ⊢ φ_Clay) → Delivery_8_2 ∧ Millennium.ClayPVersusNP := fun h ↦
  ⟨delivery_8_2 hCon, delivery_is_shortcut h⟩

/-- 8.3 被逼出的两件事：最后判定那一步在推导里，且 Clay 陈述不成立。 -/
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
