import PCNPStep2.HybridStop
import PCNPStep2.BounceAttempt

/-!
  总定理“第 2 类”(按现写法开证）：两端都百分之百卡在交出那一步。
  无 sorry、无新 def/abbrev/编码。

  明确说明：
  · 这是交出那一步上已证的一条；从这里接到最强结论 P_C_NP_Core（经 Bounce_8_2 ∧ Bounce_8_3）是正在形式化的下一步。
  · 2.2.1 八步、碰撞、命题 F、命题 G 在 Lean 里没有定理，这里也不声称它们。
  · 它只把已证的 exists_cutFree_proof、delivery_8_2、delivery_two_halves、delivery_8_3、
    delivery_ne_is_judgement 拼在一起：每个 ZFC 证明都被逼到交出那一步，并写出那一步交出的是什么。
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- `stuck_at_delivery`。 -/
theorem stuck_at_delivery (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (
    -- （= 端）
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay,
      -- 8.1 L817–819：有一个不含切的证明（exists_cutFree_proof），
      ∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧
        -- 8.2 L821–823：里面有一步 exs 交出项 t（delivery_8_2）
        ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
          (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
          (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs d) q.derivation ∧
          -- 由这一步（delivery_two_halves）：L823“给出它就是给出神奇捷径”
          ∃ (M : TuringMachine Bool) (k : ℕ),
            (∀ φ : Cslib.Logic.PL.CNF ℕ,
              Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
            -- L823“交出最后的 T_M，满足 U”
            Delivered M k ∧
            -- 数学一半
            (∀ w : List Bool, ∃ m : ℕ,
              (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
            -- 引擎一半落不到 run 上（L623“不是计算永不终止”、L829“不是把循环改写成机器不停机”；
            -- 停点即所求）
            (∀ φ : Cslib.Logic.PL.CNF ℕ, φ ∈ Cslib.Complexity.SAT →
              ∃ n : ℕ, (run M (Cslib.Complexity.encCNF φ) n).IsHalting)) ∧
    -- （≠ 端）
    (∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),
      -- 8.1 L817–819：有一个不含切的证明（exists_cutFree_proof），
      ∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧
        -- 8.3 L825–827：里面有一步 all，对任意机器作“没有这样的 k”的最后判定（delivery_8_3）
        (∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
          (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
          (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) q.derivation) ∧
        -- 这一判定的内容是 Clay P=NP 陈述不成立（delivery_ne_is_judgement；L827“最后判定”，
        -- L829“不是改写成已经证明不存在这样的机器”——这里只写出交出的内容，不声称它成立）
        (𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP))
    ) := by
  constructor
  · intro p
    obtain ⟨q, hq⟩ := exists_cutFree_proof (⟨p⟩ : 𝗭𝗙𝗖 ⊢ φ_Clay)
    obtain ⟨Γ, ψ, t, d, hψ, hs⟩ := delivery_8_2 hCon q hq
    refine ⟨q, hq, Γ, ψ, t, d, hψ, hs, ?_⟩
    exact delivery_two_halves q hq Γ ψ t d hψ hs
  · intro p
    obtain ⟨q, hq⟩ := exists_cutFree_proof (⟨p⟩ : 𝗭𝗙𝗖 ⊢ ∼φ_Clay)
    obtain ⟨Γ, ψ, s, hψ, hs⟩ := delivery_8_3 hCon q hq
    exact ⟨q, hq, ⟨Γ, ψ, s, hψ, hs⟩, delivery_ne_is_judgement⟩

end PCNPStep2

#print axioms PCNPStep2.stuck_at_delivery
