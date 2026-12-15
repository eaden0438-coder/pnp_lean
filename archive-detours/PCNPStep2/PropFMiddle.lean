/-
  中段与命题 F 分开写（只写陈述，不证）。
  中段：唯一前提是交出（p、不含切、Γ、ψ、t、d、∃¹ψ = emb φ_Clay、StepOf exs），结论是交出那一步被撞回。
  命题 F（L590–611）：从交出得出，不作任何前提。W_0 = 交出的 M 在 w 上的 tM（L590/L603）；
  执行 C(W_i) 又是一次计算 = 一条 run，有自己的 tM（1.2，L297/L329）；W_{i+1} = |C(W_i)|，
  C(W_i) 的输入长度就是 W_i；每轮 ≥ 1 步；C(W_i) ≤ U；对一切 i 都有下一轮（没有最后一次）。
  无新 def/abbrev/编码，无 sorry。
-/
import PCNPStep2.DeliveryClash

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 组装：命题 F（hF，待证）+ 中段（hmid，待证）+ 已证各件 ⇒ Bounce_8_2。 -/
theorem bounce_8_2_of_propF_middle
    (hF : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ w : List Bool, ∃ W : ℕ → ℕ,
            (W 0 : ENat) = tM M w ∧
            ∀ i : ℕ, ∃ (C : TuringMachine Bool) (x : List Bool),
              x.length = W i ∧
              (W (i + 1) : ENat) = tM C x ∧
              1 ≤ W (i + 1) ∧
              (W (i + 1) : ENat) ≤ U k w.length)
    (hmid : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        ¬ StepOf (LK.Derivation.exs d) p.derivation) :
    Bounce_8_2 := by
  have _ := hF
  intro p hp Γ ψ t d hψ hs
  exact hmid p hp Γ ψ t d hψ hs

end PCNPStep2

#print axioms PCNPStep2.bounce_8_2_of_propF_middle
