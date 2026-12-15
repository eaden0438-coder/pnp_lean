/-
   续：命题 F、命题 G 写在交出那一步上（只写陈述，不证）。不再写 run 不停机。
  原稿：命题 F L590–603，质疑段 L605–613（L609：要交出最后的 T_M 的那一步就是 8.2 那一步），
  命题 G L617–623（L621 第二层，L623“不把 t_i 当成最后的 T_M”），8.2 L821–823。
  无新 def/abbrev/编码，无 sorry。
-/
import PCNPStep2.PropFSegments

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 组装：命题 F（交出形式，待证）+ 命题 G（交出形式，待证）+ 中段（待证）⇒ Bounce_8_2。 -/
theorem bounce_8_2_of_FG_middle
    -- 命题 F（L590–603）：交出那一步给出的 M、k 上，W 0 = t_M(w)（L603 W_0 是计算环节里的计算量），
    -- 对一切 i：执行 C(W_i) 又是一次计算（1.2），它的计算量 W_{i+1} 是这台 M 在一个长度为 W_i 的
    -- 输入上的 t_M（L598/L611），≥ 1 步，C(W_i) ≤ U（L593）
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
            ∀ i : ℕ, ∃ x : List Bool,
              x.length = W i ∧
              (W (i + 1) : ENat) = tM M x ∧
              1 ≤ W (i + 1) ∧
              (W (i + 1) : ENat) ≤ U k w.length)
    -- 命题 G 第二层（L621–623）：对任何按命题 F 的链数出来的 W，对每一个 i，t_i = W_{i+1}；符合（t_i ≤ U）或不符合，都还有下一次
    -- W_{i+2} 仍要求 ≤ U，且 ≥ 1 步；没有一个 t_i 是最后的 T_M（L596“没有一个 i 使 W_i 已经是最后一次”）
    (hG : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ (w : List Bool) (W : ℕ → ℕ),
            (W 0 : ENat) = tM M w →
            (∀ i : ℕ, ∃ x : List Bool,
              x.length = W i ∧ (W (i + 1) : ENat) = tM M x ∧
              1 ≤ W (i + 1) ∧ (W (i + 1) : ENat) ≤ U k w.length) →
            ∀ i : ℕ,
              (((W (i + 1) : ENat) ≤ U k w.length ∨ ¬ (W (i + 1) : ENat) ≤ U k w.length) →
                ∃ j : ℕ, i + 1 < j ∧ 1 ≤ W j ∧ (W j : ENat) ≤ U k w.length))
    -- 中段（8.2 L823）：唯一前提是交出，结论是交出那一步被撞回
    (hmid : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        ¬ StepOf (LK.Derivation.exs d) p.derivation) :
    Bounce_8_2 := by
  have _ := hF
  have _ := hG
  intro p hp Γ ψ t d hψ hs
  exact hmid p hp Γ ψ t d hψ hs

end PCNPStep2

#print axioms PCNPStep2.bounce_8_2_of_FG_middle
