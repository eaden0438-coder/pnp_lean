/- draft (not in build): encoded as its own two halves.
   
   "the target holds" = the proved layer-1 statement of formula_step_t_is_target (T's matrix is step t = U
   against SAT), written out as a Prop — no def, no hypothesis; it is instantiated by the theorem.
-/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

-- (half 1,:
-- under the nested sub-assumption that the target does not hold, the ≠ end is not obtained.
theorem link5_half1 (hCon : Entailment.Consistent 𝗣𝗔)
    (hNot : ¬ ∀ t x k e : ℕ, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) :
    ¬ (𝗣𝗔 ⊢ ∼σ_SAT) :=
  fun _ => hNot formula_step_t_is_target

-- (half 2,: the completed judgement s is that sub-assumption.
theorem link5_half2 (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) :
    ¬ ∀ t x k e : ℕ, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x) := by
  have h4 := clay_link4 hψ
  intro hHolds
  trace_state
  sorry

-- discharge (sorry-free given half 2.
theorem link5_halves (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False :=
  link5_half1 hCon (link5_half2 hCon p hp Γ ψ s hψ hSub) ⟨p⟩
end PCNPStep2
