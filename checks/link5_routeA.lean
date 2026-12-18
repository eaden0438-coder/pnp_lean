/- draft (not in build): link 5 with the Clay environment as the rule-frame whose target is T (Route A). -/
import PCNPStep2.NeEndChain
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

theorem link5_routeA (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  -- the frame (Clay environment): rules legal + T standing as the frame's own target
  have hFrame := And.intro (link1_frame hCon) link6_target_stands
  -- the claim: s is a completed step of a proof under that frame (Route A: 𝗭𝗙𝗖 ⊢ ∼φ_Clay)
  have hClaim : 𝗭𝗙𝗖 ⊢ ∼φ_Clay := ⟨p⟩
  -- nested sub-assumption: this same T is negated (link 4 under hSub)
  have hNeg := link4_judged_is_negT hψ
  trace_state
  sorry
end PCNPStep2
