/-
   8.2（L823）、8.3（L827）在推导符号上的形状（只用 φ_Clay 本身的写法 emb_φ_Clay_eq，
  不用 delivery_is_shortcut，不加定义、前提、公理）。Bounce_8_2 / Bounce_8_3 逐字等价于：
  交出步 / 判定步的前提就是 φ_Clay / ∼φ_Clay 开头量词下面那一截，这样一步不出现在不含切的证明里。
  这是撞回要落下的那一步本身；撞回本身（命题 A → A′、B → 被撞回）还没有在 Lean 里合上。
-/
import PCNPStep2.DeliveryProof

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

theorem bounce_8_2_iff_symbols :
    Bounce_8_2 ↔
      ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
        ∀ (Γ : LK.Sequent ℒₛₑₜ) (t : SyntacticTerm ℒₛₑₜ)
          (s : ⊢ᴸᴷ¹ Γ + ⦃(Rewriting.emb (isNatOp.operator ![#0] ⋏
              toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)))/[t]⦄),
          ¬ StepOf (LK.Derivation.exs s) p.derivation := by
  constructor
  · intro h p hp Γ t s
    exact h p hp Γ _ t s (by rw [emb_φ_Clay_eq])
  · intro h p hp Γ ψ t s hψ
    rw [emb_φ_Clay_eq] at hψ
    have hψ' : ψ = Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) := by
      simpa using hψ
    subst hψ'
    exact h p hp Γ t s

theorem bounce_8_3_iff_symbols :
    Bounce_8_3 ↔
      ∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →
        ∀ (Γ : LK.Sequent ℒₛₑₜ)
          (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏
              toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))))⦄),
          ¬ StepOf (LK.Derivation.all s) p.derivation := by
  constructor
  · intro h p hp Γ s
    exact h p hp Γ _ s (by rw [emb_neg_φ_Clay_eq])
  · intro h p hp Γ ψ s hψ
    rw [emb_neg_φ_Clay_eq] at hψ
    have hψ' : ψ = Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) := by
      simpa using hψ
    subst hψ'
    exact h p hp Γ s

/-- 第 5 点：交出步前提 ψ[t] 的字面内容，只按 φ_Clay 自己的子句（toSet）展开：
  isNat(t) ⋏ ∃k∈ℕ ∀x∈ℕ ∃t∈ℕ (PolyBound(x,k,t) ⋏ (AcceptsWithin(t-机器,x,t) ↔ Sat(x)))，
  也就是“t 对一切 n 在 n^k+k 之内做完 3-SAT”这份任务本身。不加定义。 -/
theorem delivered_content (t : SyntacticTerm ℒₛₑₜ) :
    (Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)/[t] =
      (Rewriting.emb (isNatOp.operator ![#0] : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[t] ⋏
      (Rewriting.emb ((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
          ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[t] := by
  simp [toSet]

/-- 8.3（L827）对称：判定步前提的字面内容：∼isNat(e) ⋎ ∼(∃k∈ℕ ∀x∈ℕ ∃t∈ℕ (…))。 -/
theorem judged_content :
    Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) =
      Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] : SetTheorySemiformula Empty 1)) :
        Semiproposition ℒₛₑₜ 1) ⋎
      Rewriting.free (Rewriting.emb (∼((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
          ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1)) :
        Semiproposition ℒₛₑₜ 1) := by
  simp [toSet]

end PCNPStep2

#print axioms PCNPStep2.bounce_8_2_iff_symbols
#print axioms PCNPStep2.bounce_8_3_iff_symbols
#print axioms PCNPStep2.delivered_content
#print axioms PCNPStep2.judged_content
