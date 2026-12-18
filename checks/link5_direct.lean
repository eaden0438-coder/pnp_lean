/- draft (not in build): link 5 as the direct composition of links 4, 3, 2, 6 .
-/
import PCNPStep2.NeEndChain
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

theorem link5_direct (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  have l4 := link4_judged_is_negT hψ        -- the judged formula is ∼T: the target itself is negated
  have l3 := link3_target_is_rules_target   -- that target is T itself: φ_Clay ≡ ∃e T(e)
  have l2 := link2_target_from_rules        -- T is derived from the Clay rules (the frame)
  have l6 := link6_target_holds             -- T holding is proved
  have l1 := link1_frame hCon
  trace_state
  sorry
end PCNPStep2
