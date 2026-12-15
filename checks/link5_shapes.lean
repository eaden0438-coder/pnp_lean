/- further distinct encoding shapes of step 5 (not in build). -/
import PCNPStep2.CompleteLayered
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

variable (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation)

-- B1 “all 规则没有环境可推”: structural induction on where s sits in p (the environment the all step stands in).
include hCon p hp Γ ψ s hψ hSub in
theorem b1 : False := by
  have h4 := link4_judged_is_negT hψ
  have hsCF := isCutFree_of_stepOf hSub hp
  have key : ∀ {Δ : LK.Sequent ℒₛₑₜ} (D : ⊢ᴸᴷ¹ Δ), StepOf (LK.Derivation.all s) D →
      LK.Derivation.IsCutFree D → False := by
    intro Δ D h hD
    induction h with
    | refl => trace_state; sorry
    | _ => sorry
  exact key p.derivation hSub hp

-- B2 “T 本身被否定 → 题目没有目标” at formula level: ∀¹ψ is literally ∼(∃¹T), T stands (link6) ⇒ compare formulas.
include hCon p hp Γ ψ s hψ hSub in
theorem b2 : False := by
  have h4 := link4_judged_is_negT hψ
  have h6 := rule_target_stands
  have h3 := rule_target_is_rules_target
  have hEq : (∀¹ ψ : Proposition ℒₛₑₜ) = ∼(Rewriting.emb φ_Clay) := by rw [hψ]; simp
  rw [h3] at hEq
  -- formula-level: ∀¹ψ = ∼∃¹T ; T stands ; look for a syntactic clash
  trace_state
  sorry

-- B3 decompose ∼T via link2 into ∼isNat(&0) ⋎ ∼(∃k∀x∃t σ) inside s's sequent.
include hCon p hp Γ ψ s hψ hSub in
theorem b3 : False := by
  have h4 := link4_judged_is_negT hψ
  subst h4
  have h2 := (rule_target_from_rules &0).1
  trace_state
  sorry

-- B4 frame route via mutual lock: ≠ derived ⇒ Bounce_8_2; need a clash with layer 1.
include hCon p hp Γ ψ s hψ hSub in
theorem b4 : False := by
  have hB82 : Bounce_8_2 := bounce_8_2_of_ne_end_Con hCon ⟨p⟩
  trace_state
  sorry

-- B5 eigenvariable shape: s judges ∼T(&0) for a free variable (setTerm_is_fvar); try step-t facts (layer 1) at that variable.
include hCon p hp Γ ψ s hψ hSub in
theorem b5 : False := by
  have h4 := link4_judged_is_negT hψ
  have hNW := rule_step_t_not_written_out
  have hHold := rule_target_holds
  -- s's formula is Rewriting.free ψ, the eigen-position is &0, not a number
  trace_state
  sorry

-- B6 “≠ 预设 T”: the judged formula contains T as subformula; T stands ⇒ ...
include hCon p hp Γ ψ s hψ hSub in
theorem b6 : False := by
  have h4 := link4_judged_is_negT hψ
  have hsub : ∃ T : Semiproposition ℒₛₑₜ 1, ψ = ∼T ∧
      T = (Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) := ⟨_, h4, rfl⟩
  obtain ⟨T, hT, rfl⟩ := hsub
  trace_state
  sorry

-- B7 contrapositive of judgement_step_of_inconsistent shape: s completed ⇒ ?inconsistency; clash with hCon.
include hCon p hp Γ ψ s hψ hSub in
theorem b7 : False := by
  apply hCon.not_inc
  trace_state
  sorry

-- B8 cut-free subformula shape: p is cut-free with end-sequent ∼φ_Clay ∪ ∼(ZFC axioms); s's ∼T(&0) must come from a ZFC axiom side.
include hCon p hp Γ ψ s hψ hSub in
theorem b8 : False := by
  have hsCF := isCutFree_of_stepOf hSub hp
  have h4 := link4_judged_is_negT hψ
  subst h4
  -- the all step's own premise must itself be derived; generalize its end-sequent and split on the last rule
  have key : ∀ {Θ : LK.Sequent ℒₛₑₜ} (d : ⊢ᴸᴷ¹ Θ), LK.Derivation.IsCutFree d →
      Θ = Γ⁺ + ⦃Rewriting.free (∼Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) : Semiproposition ℒₛₑₜ 1)⦄ → False := by
    intro Θ d hd hΘ
    cases d with
    | identity => trace_state; sorry
    | _ => sorry
  exact key s (by simpa using hsCF) rfl

end PCNPStep2
