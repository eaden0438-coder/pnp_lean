/-
  中段(/ 命题 G 第二层 L609 / 命题 F L590–611 / 8.2 L821–823）：
  撞回在交出那一步。交出那一步的内容 = 一个最终的 T_M（对每个实例宣告了最后一轮：在 ≤ U 步停机，
  `propA_run`）；题目这件事（第 (2) 层，SAT 实例的长度）没有最后一次（`encCNF_length_unbounded`）；
  ⇒ 交出那一步被撞回（¬ StepOf d.exs p.derivation）。
  这里只写中段陈述（作为前提 hclash 出现），不证明；并证：中段 + 已证各件 ⇒ Bounce_8_2。
  无新 def/abbrev/编码，无 sorry。
-/
import PCNPStep2.SegmentsAssembly

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 引理 2–3（L520–526）、推理 3（L415–427）：SAT 实例长度没有最大的。 -/
theorem encCNF_length_unbounded :
    ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length := by
  intro N
  by_contra h
  push Not at h
  have hfin : {x : List Bool | x.length ≤ N}.Finite := List.finite_length_le Bool N
  have hinj : Set.InjOn (Cslib.Complexity.encCNF : Cslib.Logic.PL.CNF ℕ → List Bool) Set.univ :=
    fun a _ b _ hab => Cslib.Complexity.encCNF.injective hab
  have : (Set.univ : Set (Cslib.Logic.PL.CNF ℕ)).Finite :=
    Set.Finite.of_finite_image (hfin.subset (by rintro _ ⟨φ, -, rfl⟩; exact h φ)) hinj
  exact Set.infinite_univ (α := Cslib.Logic.PL.CNF ℕ) this

/-- 组装：中段 hclash（陈述，逐字见下）+ 前段 satDeciderOfClay + propA_run + encCNF_length_unbounded
  ⇒ Bounce_8_2。 -/
theorem bounce_8_2_of_delivery_clash
    (hclash : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
      ∀ (M : TuringMachine Bool) (k : ℕ),
        (∀ φ : Cslib.Logic.PL.CNF ℕ,
          Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) →
        Delivered M k →
        -- 交出那一步的内容：最终的 T_M，每个实例都宣告了最后一轮（≤ U 步停机）
        (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) →
        -- 题目这件事没有最后一次（命题 F）
        (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) →
        -- ⇒ 交出那一步被撞回
        ¬ StepOf (LK.Derivation.exs d) p.derivation) :
    Bounce_8_2 := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  exact hclash p hp Γ ψ t d hψ M k hdec hk (propA_run M k hk) encCNF_length_unbounded hs

/-- 反向：Bounce_8_2 ⇒ 中段（结论本来就是 ¬ StepOf）。所以中段 ⇔ Bounce_8_2。 -/
theorem delivery_clash_of_bounce_8_2 (hB : Bounce_8_2) :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
      ∀ (M : TuringMachine Bool) (k : ℕ),
        (∀ φ : Cslib.Logic.PL.CNF ℕ,
          Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) →
        Delivered M k →
        (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) →
        (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) →
        ¬ StepOf (LK.Derivation.exs d) p.derivation :=
  fun p hp Γ ψ t d hψ _ _ _ _ _ _ => hB p hp Γ ψ t d hψ

end PCNPStep2

#print axioms PCNPStep2.encCNF_length_unbounded
#print axioms PCNPStep2.bounce_8_2_of_delivery_clash
#print axioms PCNPStep2.delivery_clash_of_bounce_8_2
