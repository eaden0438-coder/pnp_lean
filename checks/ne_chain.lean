/- draft (not in build): links 5 and 7 of ≠-end chain, then the = end and Core. -/
import PCNPStep2.NeEndChain
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

/-- Link 5 (nested inside the frame): the ≠ judgement s completed ⇒ contradiction. -/
theorem link5_nested
    (h13 : ∀ t x k, polyBoundGraph.Evalb (t :> ![x, k]) ↔ t = polyBoundChar (List.Vector.ofFn ![x, k]))
    (h12 : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (w : List Bool) (t : ℕ),
      acceptsWithin (Encodable.encode d) (Encodable.encode w) t ↔
        Turing.MultiTapeTM.Universal.universal (d, w.map Turing.MultiTapeTM.Universal.eBit, t) =
          ([Turing.MultiTapeTM.Universal.eBit true], true))
    (h11 : ∀ (M : Env.TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (Env.run M w m).IsHalting),
      Env.run M w (m + 1) = Env.step M (Env.run M w m) h)
    (hCon : Entailment.Consistent 𝗭𝗙𝗖)
    (p : 𝗭𝗙𝗖.Proof (∼φ_Clay)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₛₑₜ)
    (ψ : Semiproposition ℒₛₑₜ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼φ_Clay))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  have l1 := link1_frame hCon
  have l2 := link2_target_from_rules
  have l3 := link3_target_is_rules_target
  have l4 := link4_judged_is_negT hψ
  have l6 := link6_target_holds
  trace_state
  sorry

/-- Link 7: discharge. -/
theorem link7_Bounce_8_3_Con
    (h13 : ∀ t x k, polyBoundGraph.Evalb (t :> ![x, k]) ↔ t = polyBoundChar (List.Vector.ofFn ![x, k]))
    (h12 : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (w : List Bool) (t : ℕ),
      acceptsWithin (Encodable.encode d) (Encodable.encode w) t ↔
        Turing.MultiTapeTM.Universal.universal (d, w.map Turing.MultiTapeTM.Universal.eBit, t) =
          ([Turing.MultiTapeTM.Universal.eBit true], true))
    (h11 : ∀ (M : Env.TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (Env.run M w m).IsHalting),
      Env.run M w (m + 1) = Env.step M (Env.run M w m) h)
    (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_3 :=
  fun p hp Γ ψ s hψ hSub => link5_nested h13 h12 h11 hCon p hp Γ ψ s hψ hSub

/-- = end with the ≠ end as a lemma (. -/
theorem eq_end_from_ne (hCon : Entailment.Consistent 𝗭𝗙𝗖) (h83 : Bounce_8_3) : Bounce_8_2 := by
  have hNoRef : ¬ 𝗭𝗙𝗖 ⊢ ∼φ_Clay := (bounce_8_3_iff_bridge hCon).mp h83
  rw [bounce_8_2_iff_bridge hCon]
  intro hHere
  trace_state
  sorry
/-- Core under the frame, assembled from link 7 and the = end. -/
theorem P_C_NP_Core_Con_assembled
    (h13 : ∀ t x k, polyBoundGraph.Evalb (t :> ![x, k]) ↔ t = polyBoundChar (List.Vector.ofFn ![x, k]))
    (h12 : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (w : List Bool) (t : ℕ),
      acceptsWithin (Encodable.encode d) (Encodable.encode w) t ↔
        Turing.MultiTapeTM.Universal.universal (d, w.map Turing.MultiTapeTM.Universal.eBit, t) =
          ([Turing.MultiTapeTM.Universal.eBit true], true))
    (h11 : ∀ (M : Env.TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (Env.run M w m).IsHalting),
      Env.run M w (m + 1) = Env.step M (Env.run M w m) h)
    (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Bounce_8_2 ∧ Bounce_8_3 :=
  have h83 := link7_Bounce_8_3_Con h13 h12 h11 hCon
  ⟨eq_end_from_ne hCon h83, h83⟩
end PCNPStep2
