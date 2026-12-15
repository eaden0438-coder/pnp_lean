/-
   对库里不含切的 LK 的一条一般事实（证明，不是公理；不加定义；φ_Clay 不动）。
  任何不含切的 𝗭𝗙𝗖 证明里交出步 / 判定步不出现（Bounce_8_2 / Bounce_8_3），都先要 𝗭𝗙𝗖 自己不矛盾：
  𝗭𝗙𝗖 若矛盾，它什么都推得出，Hauptsatz 给出不含切的 φ_Clay（∼φ_Clay）证明，delivery_8_2（8_3）给出那一步。
  所以纯语法地（只看推导结构）合上 8.2 或 8.3，就一并在 Lean 里证出了 𝗭𝗙𝗖 的一致性。
-/
import PCNPStep2.BounceAttempt

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- 8.2 撞回要求 𝗭𝗙𝗖 一致。 -/
theorem consistent_of_bounce_8_2 (h : Bounce_8_2) : Entailment.Consistent 𝗭𝗙𝗖 := by
  refine ⟨fun hinc => ?_⟩
  exact (bounce_8_2_iff_bridge.mp h) (hinc φ_Clay)

/-- 8.3 撞回要求 𝗭𝗙𝗖 一致。 -/
theorem consistent_of_bounce_8_3 (h : Bounce_8_3) : Entailment.Consistent 𝗭𝗙𝗖 := by
  refine ⟨fun hinc => ?_⟩
  exact (bounce_8_3_iff_bridge.mp h) (hinc (∼φ_Clay))

/-- 𝗭𝗙𝗖 不一致时，存在一个不含切的 φ_Clay 证明，里面确有交出步（exs，前提 ψ[t]，∃¹ψ = φ_Clay）。 -/
theorem delivery_step_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :
    ∃ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation ∧
      ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
        (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs s) p.derivation := by
  obtain ⟨p, hp⟩ := exists_cutFree_proof (hinc φ_Clay)
  exact ⟨p, hp, delivery_8_2 p hp⟩

end PCNPStep2

#print axioms PCNPStep2.consistent_of_bounce_8_2
#print axioms PCNPStep2.consistent_of_bounce_8_3
#print axioms PCNPStep2.delivery_step_of_inconsistent
