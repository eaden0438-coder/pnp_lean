/- draft (not in build): the environment carries its target through the library's own
   notion `Theory.Proof T φ` — a derivation from 𝗣𝗔's axioms whose goal (index) is φ.
   "Clay environment whose target is T" := derivations whose goal is the posed sentence σ_SAT = ∃e T(e)
   (clay_target_is_sigma), i.e. the type 𝗣𝗔.Proof σ_SAT. No new def: it is the existing indexed type.
   Step 5 then reads: a completed step can only stand inside a derivation aimed at the target
   (E_stand). The discharge from E_stand is sorry-free (frame clay_frame). -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

-- E_stand (≠ end): the judgement step s, completed inside p, stands on the target environment:
-- it is also a step of some derivation aimed at σ_SAT.
theorem E_stand_ne (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) :
    ∃ q : 𝗣𝗔.Proof σ_SAT, StepOf (LK.Derivation.all s) q.derivation := by
  have h4 := clay_link4 hψ
  have hT := clay_target_is_sigma
  trace_state
  sorry

-- discharge (sorry-free given E_stand_ne): s stands on the target environment, p stands on ∼target;
-- both in the same Clay frame ⇒ False.
theorem link5_stand (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  obtain ⟨q, -⟩ := E_stand_ne hCon p hp Γ ψ s hψ hSub
  exact clay_frame hCon ⟨⟨q⟩, ⟨p⟩⟩

-- E_stand (= end): the delivery step d stands on the environment of the negated target? —
-- symmetric reading: the exs step, completed inside q : Proof σ_SAT, is also a step of a derivation aimed at ∼σ_SAT.
theorem E_stand_eq (hCon : Entailment.Consistent 𝗣𝗔)
    (q : 𝗣𝗔.Proof σ_SAT) (hq : LK.Derivation.IsCutFree q.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄)
    (hψ : ∃¹ ψ = Rewriting.emb σ_SAT)
    (hSub : StepOf (LK.Derivation.exs d) q.derivation) :
    ∃ p : 𝗣𝗔.Proof (∼σ_SAT), StepOf (LK.Derivation.exs d) p.derivation := by
  trace_state
  sorry
end PCNPStep2
