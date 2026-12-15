import PCNPStep2.ClayBound
import PCNPStep2.Delivery

/-!
  交出那一步上的两半（混合环境 E）。只由交出得出，复用已证的
  delivery_is_shortcut、satDeciderOfClay、propA_run 与 fcda932 形式 1 的证明。
  不声称它推出 Bounce_8_2。
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 交出那一步给出的 M、k 上，两半各自成立：
  数学一半（1.3）把这次计算写死在 U 内；引擎一半（1.1/1.2）的“没有最后一轮”落不到 run 上。 -/
theorem delivery_two_halves :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          -- 8.2 L823：交出的机器仍在 E 里，给出它就是给出神奇捷径（判定 SAT）
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          -- 8.2 L823：交出最后的 T_M，满足 U
          Delivered M k ∧
          -- 数学一半（1.3；L544）：
          -- 每个 w 上，格局序列本身在 ≤ U 步停机
          (∀ w : List Bool, ∃ m : ℕ,
            (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          -- 引擎一半落不到 run 上（L623“第二层不是计算永不终止”、L829“不是把循环改写成机器不停机”、
          -- fcda932 形式 1）：只由 1.1/1.2 的定义与 hdec，可满足实例上 run 停机
          (∀ φ : Cslib.Logic.PL.CNF ℕ, φ ∈ Cslib.Complexity.SAT →
            ∃ n : ℕ, (run M (Cslib.Complexity.encCNF φ) n).IsHalting) := by
  intro p _ Γ ψ t d _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, propA_run M k hk, fun φ hφ => ?_⟩
  obtain ⟨n, hn⟩ := (hdec φ).mpr hφ
  exact ⟨n, Or.inl hn⟩

/- 这条定理与 Bounce_8_2 之间剩下的目标（逐字，intro p hp Γ ψ t d hψ hs 并取出
   delivery_two_halves 的 M k hdec hk hmath hengine 之后）：

p : Theory.Proof 𝗭𝗙𝗖 φ_Clay
hp : LK.Derivation.IsCutFree p.derivation
Γ : LK.Sequent ℒₛₑₜ
ψ : Semiproposition ℒₛₑₜ 1
t : SyntacticTerm ℒₛₑₜ
d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄
hψ : ∃¹ ψ = Rewriting.emb φ_Clay
hs : StepOf d.exs p.derivation
M : TuringMachine Bool
k : ℕ
hdec : ∀ (φ : Cslib.Logic.PL.CNF ℕ), Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT
hk : Delivered M k
hmath : ∀ (w : List Bool), ∃ m, (run M w m).IsHalting ∧ ↑m ≤ U k w.length
hengine : ∀ φ ∈ Cslib.Complexity.SAT, ∃ n, (run M (Cslib.Complexity.encCNF φ) n).IsHalting
⊢ False
-/

end PCNPStep2

#print axioms PCNPStep2.delivery_two_halves
