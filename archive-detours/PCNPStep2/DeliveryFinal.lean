/-
  交出那一步的链接（只写陈述，不证）。
  8.2 L823：交出 Delivered M k = “交出最后的 T_M，满足 U”；由已证 propA_run，每个 w 上
  t_M(w) 是一个已经数出来的计算量 m ≤ U（命题 G 第一层 L619：E 对已经在做的计算数出步数）。
  命题 G 第二层 L623：不把任何一次已经数出来的计算量当成最后的 T_M。
  两者对这一交出步不能同时成立 ⇒ ¬ StepOf（= Bounce_8_2）。无新 def/abbrev/编码，无 sorry。
-/
import PCNPStep2.PropFGDelivery

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 组装：链接 hlink（陈述，待证）+ 已证 satDeciderOfClay 之外的 propA_run ⇒ Bounce_8_2。
  hlink：交出那一步给出的 M、k（判定 SAT、Delivered M k）上，命题 G 第二层成立：
  对任何 w，没有一个已经数出来的计算量 m（m = t_M(w)，m ≤ U）被当成最后的 T_M。 -/
theorem bounce_8_2_of_deliveryFinal
    (hlink : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          -- 8.2 L823：交出的机器仍在 E 里，是神奇捷径（判定 SAT）
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          -- 8.2 L823：交出最后的 T_M，满足 U
          Delivered M k ∧
          -- 命题 G 第二层 L621/L623：不把任何一次已经数出来的计算量当成最后的 T_M
          ∀ w : List Bool, ¬ ∃ m : ℕ,
            (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) :
    Bounce_8_2 := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, -, hk, hG⟩ := hlink p hp Γ ψ t d hψ hs
  exact hG [] (propA_run M k hk [])

end PCNPStep2

#print axioms PCNPStep2.bounce_8_2_of_deliveryFinal
