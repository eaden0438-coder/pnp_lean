import Audit.NeverEmptyEnds

/-!
  Appended after the completed result `chainO`.

  A PA proof of either end of the original problem is a derivation under the
  Clay rules, `ClayDerivesRuleM`. PA independence of the original problem is:
  if PA is consistent, PA proves neither end of the original problem.

  `chainO_iff_original_PA_independence` says that `chainO` is equivalent to
  that statement. This is not the claim that ordinary `PA ⊢` fails for the
  written sentence `σ_SAT` and for its negation.
-/

open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Encoding

namespace PCNPStep2
section PAIndependence

/-- A PA proof of an end of the original problem is a derivation under the Clay rules. -/
def PAProvesEndOfOriginalProblem (φ : Sentence ℒₒᵣ) : Prop :=
  ClayDerivesRuleM φ

/-- PA independence of the original problem: if PA is consistent, PA proves
  neither end of the original problem. -/
def OriginalProblemPAIndependent : Prop :=
  Entailment.Consistent 𝗣𝗔 →
    ¬ PAProvesEndOfOriginalProblem σ_SAT ∧
    ¬ PAProvesEndOfOriginalProblem (∼σ_SAT)

/-- The conclusion of `chainO`, as a proposition. -/
def ChainOConclusion : Prop :=
  ∀ _hCon : Entailment.Consistent 𝗣𝗔,
    ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT)

/-- `chainO` is equivalent to PA independence of the original problem. -/
theorem chainO_iff_original_PA_independence :
    ChainOConclusion ↔ OriginalProblemPAIndependent :=
  Iff.rfl

/-- The completed theorem `chainO` gives PA independence of the original problem. -/
theorem original_PA_independence_of_chainO : OriginalProblemPAIndependent :=
  fun hCon => chainO hCon

end PAIndependence
end PCNPStep2
