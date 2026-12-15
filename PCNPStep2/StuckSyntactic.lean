/-
   （ii）：stuck_at_delivery / forced_8_2 / forced_8_3 里借了模型的那一半
  （delivery_is_shortcut / delivery_ne_is_judgement：经 Universe.models_zfc + models_of_provable 从证明取出机器 M、
  或取出 Clay 陈述的真假）换成推导里那一步自己交出的字面内容（delivered_content / judged_content）。
  只用 hCon（路线 A 前提）、Hauptsatz、principal_or_drop、φ_Clay 自己的写法；不取机器、不用模型、不加定义。
-/
import PCNPStep2.CutFreeConsistency
import PCNPStep2.BounceSymbols
import PCNPStep2.StepT

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- = 端：每个 φ_Clay 证明都被逼到交出那一步，交出的前提就是我们式子 ψ[t] 本身（字面）。 -/
theorem forced_8_2_syn (hCon : Entailment.Consistent 𝗭𝗙𝗖) (h : 𝗭𝗙𝗖 ⊢ φ_Clay) :
    ∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧
      ∃ (Γ : LK.Sequent ℒₛₑₜ) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(Rewriting.emb (isNatOp.operator ![#0] ⋏
              toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) : Semiproposition ℒₛₑₜ 1)/[t]⦄),
        StepOf (LK.Derivation.exs d) q.derivation ∧
        (Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
            SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)/[t] =
          (Rewriting.emb (isNatOp.operator ![#0] : SetTheorySemiformula Empty 1) :
            Semiproposition ℒₛₑₜ 1)/[t] ⋏
          (Rewriting.emb ((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
              ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1) :
            Semiproposition ℒₛₑₜ 1)/[t] := by
  obtain ⟨q, hq⟩ := exists_cutFree_proof h
  obtain ⟨Γ, ψ, t, d, hψ, hs⟩ := delivery_8_2 hCon q hq
  rw [emb_φ_Clay_eq] at hψ
  have hψ' : ψ = Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) := by
    simpa using hψ
  subst hψ'
  exact ⟨q, hq, Γ, t, d, hs, delivered_content t⟩

/-- ≠ 端：每个 ∼φ_Clay 证明都被逼到最后判定那一步，判定的前提就是我们式子取反的字面内容。 -/
theorem forced_8_3_syn (hCon : Entailment.Consistent 𝗭𝗙𝗖) (h : 𝗭𝗙𝗖 ⊢ ∼φ_Clay) :
    ∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧
      ∃ (Γ : LK.Sequent ℒₛₑₜ)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏
              toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) : Semiproposition ℒₛₑₜ 1)⦄),
        StepOf (LK.Derivation.all s) q.derivation ∧
        Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
            SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) =
          Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] : SetTheorySemiformula Empty 1)) :
            Semiproposition ℒₛₑₜ 1) ⋎
          Rewriting.free (Rewriting.emb (∼((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
              ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1)) :
            Semiproposition ℒₛₑₜ 1) := by
  obtain ⟨q, hq⟩ := exists_cutFree_proof h
  obtain ⟨Γ, ψ, s, hψ, hs⟩ := delivery_8_3 hCon q hq
  rw [emb_neg_φ_Clay_eq] at hψ
  have hψ' : ψ = Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) := by
    simpa using hψ
  subst hψ'
  exact ⟨q, hq, Γ, s, hs, judged_content⟩

/-- formula_step_t_is_goal 去掉借模型取出机器 M 的第 (3) 部分(归为 C）：
  (1) 这一步 t 的前提 = 任务内容本身；(2) 一切写法都必须完成的目标（命题 A、A′、B）。 -/
theorem formula_step_t_is_goal_syn :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (t : SyntacticTerm ℒₛₑₜ)
        (s : ⊢ᴸᴷ¹ Γ + ⦃(Rewriting.emb (isNatOp.operator ![#0] ⋏
            toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)))/[t]⦄),
        StepOf (LK.Derivation.exs s) p.derivation →
        ((Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
            SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)/[t] =
          (Rewriting.emb (isNatOp.operator ![#0] : SetTheorySemiformula Empty 1) :
            Semiproposition ℒₛₑₜ 1)/[t] ⋏
          (Rewriting.emb ((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
              ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1) :
            Semiproposition ℒₛₑₜ 1)/[t]) ∧
        (∀ k : ℕ,
          (∀ N : ℕ, ∃ x, N ≤ inputLen x) ∧
          (∀ x W : ℕ, ∃ r : ℚ, 0 < r ∧ r * (W : ℚ) ≤ (polyBound x k : ℚ)) ∧
          (∀ r : ℚ, 0 < r → ∀ N : ℕ, ∃ x W : ℕ, N ≤ inputLen x ∧
            (polyBound x k : ℚ) < r * (W : ℚ))) := by
  intro _ _ _ t _ _
  exact ⟨delivered_content t, propA_compression⟩

end PCNPStep2

#print axioms PCNPStep2.forced_8_2_syn
#print axioms PCNPStep2.forced_8_3_syn
#print axioms PCNPStep2.formula_step_t_is_goal_syn
