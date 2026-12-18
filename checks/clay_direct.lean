/- draft (not in build): direct route in the Clay environment (no reductio). -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

-- D1 (= end, direct): state unobtainability as: every cut-free 𝗣𝗔-derivation's end sequent differs
--     from ⦃σ_SAT⦄ + ∼axioms; go by the derivation itself (no assumption that a proof exists).
theorem clay_direct_eq (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) := by
  trace_state
  sorry

-- D2 (≠ end, direct)
theorem clay_direct_ne (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  trace_state
  sorry
end PCNPStep2
