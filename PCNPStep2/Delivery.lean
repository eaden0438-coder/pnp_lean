/-
  8.1“交出的那一步”在 E 的推导里的位置（陈述稿，过目前不动证明）。
  原稿 8.1（L817–819）：一个仍在 E 里的证明，走到要交出 = 或 ≠ 的那一步，都必须对着 U 说话。
  8.2（L821–823）：导向 = 的证明在“交出最后的 T_M”那一步被撞回；给出它就是给出神奇捷径。
  8.3（L825–829）：导向 ≠ 的证明在“最后判定不存在这样的机器”那一步被撞回。
   推导树就是克莱这道题的环境 E 本身的产物（E 的证明规则），不另立对象。
  本文件：`StepOf` 只说“s 是推导 D 里的一步”，由 Foundation 的九条 LK 规则逐条构成；
  其余全是 Prop 缩写。无 sorry、无公理、无证明。
-/
import PCNPStep2.Statements

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

universe u

/-- “s 是推导 D 里的一步”：沿 Foundation `LK.Derivation` 的九条规则，从 D 走到它的某个前提。
  只用 E 的证明规则本身，不引入证明以外的对象。 -/
inductive StepOf {L : Language.{u}} {Θ : LK.Sequent L} (s : ⊢ᴸᴷ¹ Θ) :
    {Γ : LK.Sequent L} → ⊢ᴸᴷ¹ Γ → Prop
  | refl : StepOf s s
  | cutL {Γ Δ : LK.Sequent L} {φ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (e : ⊢ᴸᴷ¹ Δ + ⦃∼φ⦄) :
      StepOf s d → StepOf s (LK.Derivation.cut d e)
  | cutR {Γ Δ : LK.Sequent L} {φ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (e : ⊢ᴸᴷ¹ Δ + ⦃∼φ⦄) :
      StepOf s e → StepOf s (LK.Derivation.cut d e)
  | contraction {Γ : LK.Sequent L} {φ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ, φ⦄) :
      StepOf s d → StepOf s (LK.Derivation.contraction d)
  | weakening {Γ : LK.Sequent L} {φ : Proposition L} (d : ⊢ᴸᴷ¹ Γ) :
      StepOf s d → StepOf s (LK.Derivation.weakening (φ := φ) d)
  | or {Γ : LK.Sequent L} {φ ψ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ, ψ⦄) :
      StepOf s d → StepOf s (LK.Derivation.or d)
  | andL {Γ : LK.Sequent L} {φ ψ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (e : ⊢ᴸᴷ¹ Γ + ⦃ψ⦄) :
      StepOf s d → StepOf s (LK.Derivation.and d e)
  | andR {Γ : LK.Sequent L} {φ ψ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (e : ⊢ᴸᴷ¹ Γ + ⦃ψ⦄) :
      StepOf s e → StepOf s (LK.Derivation.and d e)
  | all {Γ : LK.Sequent L} {φ : Semiproposition L 1} (d : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free φ⦄) :
      StepOf s d → StepOf s (LK.Derivation.all d)
  | exs {Γ : LK.Sequent L} {φ : Semiproposition L 1} {t : SyntacticTerm L}
      (d : ⊢ᴸᴷ¹ Γ + ⦃φ/[t]⦄) :
      StepOf s d → StepOf s (LK.Derivation.exs d)

/-- 8.1/8.2 交出的那一步（导向 =）：E 里任何一个不含切的 φ_Clay 证明，里面都有一步
  用 exs 规则引入 φ_Clay 开头的“存在一台机器”，带着交出的项 t（那台机器）。 -/
abbrev Delivery_8_2 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
    ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
      (s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs s) p.derivation

/-- 8.2 撞回：这样一步不可能出现。交出的 t 连同它的前提，就是在 E 里交出神奇捷径
  （命题 A/A′、B、F、I 所说的那个位置）。 -/
abbrev Bounce_8_2 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
    ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
      (s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      ∃¹ ψ = Rewriting.emb φ_Clay → ¬ StepOf (LK.Derivation.exs s) p.derivation

/-- 8.1/8.3 最后判定的那一步（导向 ≠）：E 里任何一个不含切的 ∼φ_Clay 证明，里面都有一步
  用 all 规则对任意一台机器作出“没有这样的 k”的最后判定。 -/
abbrev Delivery_8_3 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →
    ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
      (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
      (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) p.derivation

/-- 8.3 撞回：这样一步不可能出现（仍以 U 为界、对照的机器仍落在命题 A，命题 G 第二层、H）。 -/
abbrev Bounce_8_3 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →
    ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
      (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
      ∀¹ ψ = Rewriting.emb (∼φ_Clay) → ¬ StepOf (LK.Derivation.all s) p.derivation

end PCNPStep2
