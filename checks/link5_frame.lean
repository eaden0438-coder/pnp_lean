/- draft (not in build): link 5 from with link 6 at formula level. -/
import PCNPStep2.NeEndChain
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

theorem link5_frame (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  have l4 := link4_judged_is_negT hψ   -- T itself negated under hSub
  have l6 := link6_target_stands       -- T stands as the frame's own target formula (links 2, 3)
  have l1 := link1_frame hCon          -- the frame: rules legal
  -- the all step's environment in Lean: the axioms of p (all in 𝗭𝗙𝗖)
  have hEnv : ∀ a ∈ p.axioms, a ∈ 𝗭𝗙𝗖 := p.axioms_mem
  trace_state
  sorry
end PCNPStep2
