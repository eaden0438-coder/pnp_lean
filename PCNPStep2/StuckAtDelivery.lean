import PCNPStep2.HybridStop
import PCNPStep2.BounceAttempt

/-!
  Delivery-step theorem: both ends are forced to stop at the delivery / judgement step.
  No sorry, no new def/abbrev/encodings.

  Scope:
  · This is the proved statement at the delivery step itself.
  · Propositions F and G are handled separately in the Audit layer.
  · Combines proved exists_cutFree_proof, delivery_8_2, delivery_two_halves, delivery_8_3,
    and delivery_ne_is_judgement: every ZFC proof is forced to the delivery step, recording what that step delivers.
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- `stuck_at_delivery`. -/
theorem stuck_at_delivery (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (
    -- (= end)
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay,
      -- 8.1: there exists a cut-free proof (exists_cutFree_proof),
      ∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧
        -- 8.2: containing an exs step delivering term t (delivery_8_2)
        ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
          (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
          (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs d) q.derivation ∧
          -- From this step (delivery_two_halves): delivering it delivers a shortcut
          ∃ (M : TuringMachine Bool) (k : ℕ),
            (∀ φ : Cslib.Logic.PL.CNF ℕ,
              Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
            -- Delivering the final T_M satisfying U
            Delivered M k ∧
            -- Mathematical half
            (∀ w : List Bool, ∃ m : ℕ,
              (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
            -- The engine half does not collapse onto run ("not non-terminating computation");
            -- this stopping point is the exact content proved here
            (∀ φ : Cslib.Logic.PL.CNF ℕ, φ ∈ Cslib.Complexity.SAT →
              ∃ n : ℕ, (run M (Cslib.Complexity.encCNF φ) n).IsHalting)) ∧
    -- (≠ end)
    (∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),
      -- 8.1: there exists a cut-free proof (exists_cutFree_proof),
      ∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧
        -- 8.3: containing an all step making the final judgement "no such k" for arbitrary machine (delivery_8_3)
        (∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
          (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
          (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) q.derivation) ∧
        -- Content of this judgement is that the Clay P=NP statement fails (delivery_ne_is_judgement;
        -- records only the delivered content without asserting that it holds)
        (𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP))
    ) := by
  constructor
  · intro p
    obtain ⟨q, hq⟩ := exists_cutFree_proof (⟨p⟩ : 𝗭𝗙𝗖 ⊢ φ_Clay)
    obtain ⟨Γ, ψ, t, d, hψ, hs⟩ := delivery_8_2 hCon q hq
    refine ⟨q, hq, Γ, ψ, t, d, hψ, hs, ?_⟩
    exact delivery_two_halves q hq Γ ψ t d hψ hs
  · intro p
    obtain ⟨q, hq⟩ := exists_cutFree_proof (⟨p⟩ : 𝗭𝗙𝗖 ⊢ ∼φ_Clay)
    obtain ⟨Γ, ψ, s, hψ, hs⟩ := delivery_8_3 hCon q hq
    exact ⟨q, hq, ⟨Γ, ψ, s, hψ, hs⟩, delivery_ne_is_judgement⟩

end PCNPStep2

#print axioms PCNPStep2.stuck_at_delivery
