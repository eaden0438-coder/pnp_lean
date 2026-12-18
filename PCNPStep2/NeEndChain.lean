/-
  Link-by-link chain on the ≠ end (only the three standard axioms, no models, no new definitions).
  Records the proved links of the ≠-end syntactic chain.
-/
import PCNPStep2.StepT
import PCNPStep2.MutualLock

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

/-- Link 1: under consistency of the framework rules, both ends cannot be derived simultaneously. -/
theorem link1_frame (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ¬ ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ (𝗭𝗙𝗖 ⊢ ∼φ_Clay)) :=
  not_both_ends_Con hCon

/-- Link 2:
  The literal content of target T consists purely of rule clauses: isNat(e) ⋏ ∃k∀x∃t σ_SAT_matrix, where σ_SAT_matrix = PolyBound ⋏ (AcceptsWithin 🡘 Sat),
  which on (t,x,k,e) says t = U and decides SAT at that same t. -/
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

/-- Link 3:
  T is the rule's own target: the Clay sentence φ_Clay is literally ∃e T(e), the formula introduced by the delivery step towards P=NP. -/
theorem link3_target_is_rules_target :
    Rewriting.emb φ_Clay =
      (∃¹ Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
        Proposition ℒₛₑₜ) :=
  emb_φ_Clay_eq

/-- Link 4:
  Any all judgement step introducing ∼φ_Clay judges literally ∼T, containing T verbatim as its subformula (judgement takes the posed target T as premise). -/
theorem link4_judged_is_negT {ψ : Semiproposition ℒₛₑₜ 1}
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay)) :
    ψ = ∼(Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) := by
  rw [emb_neg_φ_Clay_eq] at hψ
  have : ψ = Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) := by
    simpa using hψ
  rw [this]; simp

/-- Link 6: target holds in the framework — every n fits within U (stmtF_task (i)),
  the clock clause holds at t = U, and the clause of σ_SAT_matrix is the target at this step t. -/
theorem link6_target_holds :
    (∀ k, ∀ x W : ℕ, ∃ r : ℚ, 0 < r ∧ r * (W : ℚ) ≤ (polyBound x k : ℚ)) ∧
    (∀ k x : ℕ, ∃ t, t = polyBound x k ∧ polyBoundGraph.Evalb (t :> ![x, k])) ∧
    (∀ t x k e, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) :=
  ⟨fun k => (stmtF_task_holds k).1, target_requirement_holds, formula_step_t_is_target⟩

/-- Link 6 reformulated: "target stands" = T stands as the framework own target formula —
  T's literal content consists purely of Clay rule clauses (Link 2), and φ_Clay is literally ∃e T(e) (Link 3). This is at the formula level,
  not semantic evaluation of T(e) and not asserting ∃e T(e). -/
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
