/-
  Syntactic shape of 8.2 and 8.3 in derivations (using only emb_φ_Clay_eq of φ_Clay itself,
  without delivery_is_shortcut and without adding definitions, premises, or axioms). Bounce_8_2 / Bounce_8_3 are literally equivalent to:
  the premise of the delivery / judgement step is the subformula under the leading quantifier of φ_Clay / ∼φ_Clay, and no such step occurs in a cut-free proof.
  This characterizes the syntactic step targeted by bounce-back.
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

/-- Point 5: literal content of the delivery step premise ψ[t], unfolded purely via φ_Clay's own clauses (toSet):
  isNat(t) ⋏ ∃k∈ℕ ∀x∈ℕ ∃t∈ℕ (PolyBound(x,k,t) ⋏ (AcceptsWithin(t-machine,x,t) ↔ Sat(x))),
  i.e., the task "t solves 3-SAT within n^k+k for all n". No extra definitions. -/
theorem delivered_content (t : SyntacticTerm ℒₛₑₜ) :
    (Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)/[t] =
      (Rewriting.emb (isNatOp.operator ![#0] : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[t] ⋏
      (Rewriting.emb ((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
          ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[t] := by
  simp [toSet]

/-- 8.3 symmetry: literal content of the judgement step premise: ∼isNat(e) ⋎ ∼(∃k∈ℕ ∀x∈ℕ ∃t∈ℕ (...)). -/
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
