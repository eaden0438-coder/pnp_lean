/- draft (not in build): in one piece, from the posed-target facts only.
   Frame: hCon (Clay environment's rules legal; 𝗣𝗔 = my encoding of the math base rules).
   Nested sub-assumption: s completed (hSub), judging ∼T (clay_link4) — T denied as the thing judged.
   Posed-target facts (theorems): clay_target_is_sigma (σ_SAT is literally ∃e T(e)),
   link6_target_stands / link3 (T stands as the problem's posed target). Goal: s cannot be completed. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

theorem link5_halves_onepiece (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation) (Γ : LK.Sequent ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT))
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : False := by
  -- the problem sentence is literally ∃e T(e): the target, aimed toward P=NP (link3, Clay env)
  have hPosed : σ_SAT = ∃¹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) := clay_target_is_sigma
  -- T stands as the posed target (link6_target_stands, formula level)
  have hStands := link6_target_stands
  -- nested sub-assumption: s completed, its formula is ∼T (T denied as the thing judged)
  have hDenied : ψ = Rewriting.emb (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1)) := clay_link4 hψ
  -- s's own formula, written through the posed target
  have hJudged : (∀¹ ψ : Proposition ℒₒᵣ) = Rewriting.emb (∼σ_SAT) := hψ
  rw [hPosed] at hJudged
  -- s is a cut-free completed step of the Clay environment's derivation
  have hsCF := clay_step_cutFree p hp s hSub
  trace_state
  sorry
end PCNPStep2
