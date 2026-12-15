/-
   ≠ 端按 的推理链逐环写出，已证的环在这里（3 条公理、无模型、无新定义）。
  第 5 环（嵌套子假设下推出矛盾）与第 7 环（据此卸下得 Bounce_8_3_Con）的 Lean 停点见 checks/ne_chain.lean。
-/
import PCNPStep2.StepT
import PCNPStep2.MutualLock

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- 第 1 环：框架里规则合法，两端不能同时被推出。 -/
theorem link1_frame (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ¬ ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)) :=
  not_both_ends_Con hCon

/-- 第 2 环：
  目标 T 的字面内容只由规则子句组成：isNat(e) ⋏ ∃k∀x∃t σ_SAT_matrix，σ_SAT_matrix = PolyBound ⋏ (AcceptsWithin 🡘 Sat)，
  而这一截在 (t,x,k,e) 上就是 t = U 且在同一个 t 上对着 SAT。 -/
theorem link2_target_from_rules (u : SyntacticTerm ℒₛₑₜ) :
    ((Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)/[u] =
      (Rewriting.emb (isNatOp.operator ![#0] : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[u] ⋏
      (Rewriting.emb ((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
          ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[u]) ∧
    σ_SAT_matrix = polyBoundGraph /[#0, #1, #2] ⋏
      ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1])) ∧
    (∀ t x k e, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) :=
  endpoint_8_2_is_step_t u

/-- 第 3 环：
  T 就是规则自己的目标——Clay 句 φ_Clay 逐字是 ∃e T(e)，即朝 P=NP 那一端交出步要引入的公式。 -/
theorem link3_target_is_rules_target :
    Rewriting.emb φ_Clay =
      (∃¹ Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
        Proposition ℒₛₑₜ) :=
  emb_φ_Clay_eq

/-- 第 4 环：
  任何引入 ∼φ_Clay 的 all 判定步，它所判定的公式逐字就是 ∼T——T 原样作为子式被放在里面（判定以 T 被提出为前提）。 -/
theorem link4_judged_is_negT {ψ : Semiproposition ℒₛₑₜ 1}
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay)) :
    ψ = ∼(Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) := by
  rw [emb_neg_φ_Clay_eq] at hψ
  have : ψ = Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) := by
    simpa using hψ
  rw [this]; simp

/-- 第 6 环：框架里已证的目标成立——每个 n 都压得进 U(stmtF_task (i)），
  时钟子句在 t = U 处成立，σ_SAT_matrix 的子句就是这一步 t 的目标。 -/
theorem link6_target_holds :
    (∀ k, ∀ x W : ℕ, ∃ r : ℚ, 0 < r ∧ r * (W : ℚ) ≤ (polyBound x k : ℚ)) ∧
    (∀ k x : ℕ, ∃ t, t = polyBound x k ∧ polyBoundGraph.Evalb (t :> ![x, k])) ∧
    (∀ t x k e, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) :=
  ⟨fun k => (stmtF_task_holds k).1, target_requirement_holds, formula_step_t_is_target⟩

/-- 第 6 环改写：“目标成立”= T 作为框架自己的目标公式立在那里——
  T 的字面内容只由克莱规则子句组成（第 2 环），φ_Clay 逐字就是 ∃e T(e)（第 3 环）。这是公式层面的“被提出的目标立着”，
  不是对 T(e) 的语义求值，也不是 ∃e T(e) 成立。 -/
theorem link6_target_stands :
    (∀ u : SyntacticTerm ℒₛₑₜ,
      ((Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
          SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)/[u] =
        (Rewriting.emb (isNatOp.operator ![#0] : SetTheorySemiformula Empty 1) :
          Semiproposition ℒₛₑₜ 1)/[u] ⋏
        (Rewriting.emb ((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
            ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1) :
          Semiproposition ℒₛₑₜ 1)/[u])) ∧
    σ_SAT_matrix = polyBoundGraph /[#0, #1, #2] ⋏
      ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1])) ∧
    Rewriting.emb φ_Clay =
      (∃¹ Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
        Proposition ℒₛₑₜ) :=
  ⟨fun u => (link2_target_from_rules u).1, rfl, link3_target_is_rules_target⟩

end PCNPStep2

#print axioms PCNPStep2.link1_frame
#print axioms PCNPStep2.link2_target_from_rules
#print axioms PCNPStep2.link3_target_is_rules_target
#print axioms PCNPStep2.link4_judged_is_negT
#print axioms PCNPStep2.link6_target_holds
#print axioms PCNPStep2.link6_target_stands
