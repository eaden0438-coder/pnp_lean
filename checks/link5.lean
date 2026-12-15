/- draft (not in build): link 5 split along sentence:
   "completing s means T is negated, so 'T cannot be met' is never reached, which conflicts with the proved target". -/
import PCNPStep2.NeEndChain
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

/-- Piece (b): a completed judgement of ∼T denies the precondition (T posed, links 3/4) that the ≠ conclusion stands on,
  so the ≠ conclusion 'T cannot be met' (𝗭𝗙𝗖 ⊢ ∼φ_Clay) is not obtained; in conflict with the proved target (link 6). -/
theorem ne_conclusion_not_obtained (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) :
    ¬ (𝗭𝗙𝗖 ⊢ ∼φ_Clay) := by
  -- (a) T is negated: the judged formula is literally ∼T (link 4)
  have hNegT := link4_judged_is_negT hψ
  -- precondition: T posed as the rules' own target toward P=NP (link 3), from the rules (link 2)
  have hPosed := link3_target_is_rules_target
  have hRules := link2_target_from_rules
  -- (c) the target holds as a proved requirement (link 6)
  have hHolds := link6_target_holds
  intro hNe
  trace_state
  sorry

/-- Link 5 from piece (b): immediate, since p itself is a proof of ∼φ_Clay. -/
theorem link5_from_b (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False :=
  ne_conclusion_not_obtained hCon p hp Γ ψ s hψ hSub ⟨p⟩
end PCNPStep2
