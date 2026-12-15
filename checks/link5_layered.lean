/- draft (not in build): link 5 with layers separated.
   Hypotheses: ONLY hCon (frame) and the ≠ sub-assumption (p, hp, Γ, ψ, s, hψ, hSub).
   Layer-1 results (RuleTheorems.lean / layer1_rules) are invoked as theorems inside the proof. -/
import PCNPStep2.CompleteLayered
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

theorem link5_layered (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  -- 第 1 层（定理，不是假设）
  have L1 := layer1_rules hCon
  have hT2 := rule_target_from_rules
  have hT3 := rule_target_is_rules_target
  have hT6 := rule_target_stands
  have hNW := @rule_step_t_not_written_out
  -- 第 1 层 第 1 环 用在 ≠ 端：= 端推不出
  have hNoEq : ¬ (𝗭𝗙𝗖 ⊢ φ_Clay) := fun h => rule_frame hCon ⟨h, ⟨p⟩⟩
  -- 第 3 层（≠ 子假设下）：s 判定的就是 ∼T
  have h4 := link4_judged_is_negT hψ
  -- s 是不含切的完成步
  have hsCF := isCutFree_of_stepOf hSub hp
  trace_state
  sorry
end PCNPStep2
