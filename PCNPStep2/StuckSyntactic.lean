/-
  Syntactic version of stuck_at_delivery / forced_8_2 / forced_8_3: replaces the model-based half
  (delivery_is_shortcut / delivery_ne_is_judgement, which extracted M or truth via Universe.models_zfc + models_of_provable)
  with the literal syntactic content delivered by the step itself (delivered_content / judged_content).
  Uses only hCon, Hauptsatz, principal_or_drop, and φ_Clay itself; no machines, no models, no extra definitions.
-/
import PCNPStep2.CutFreeConsistency
import PCNPStep2.BounceSymbols
import PCNPStep2.StepT

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- = end: every proof of φ_Clay is forced to the delivery step, whose premise is literally ψ[t]. -/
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

/-- ≠ end: every proof of ∼φ_Clay is forced to the final-judgement step, whose premise is literally the negated formula. -/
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

/-- Syntactic form of formula_step_t_is_goal without extracting a machine via models:
  (1) the premise of step t is the task content itself; (2) the target that every formulation must meet (Propositions A, A', B). -/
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
