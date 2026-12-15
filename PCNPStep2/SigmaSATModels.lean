/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPStep2.SigmaSAT
import PCNPStep2.SATMemPIff
import PCNPStep2.ClaySentence

/-!
# Standard-model correspondence of `σ_SAT` with `Millennium.ClayPVersusNP`

This file composes

* `nat_models_σ_SAT_iff_exists` (`ℕ↓[ℒₒᵣ] ⊧ σ_SAT` ↔ the Lean
  arithmetic matrix of `acceptsWithin` / `SatNat` / `polyBound`),
* `SAT_mem_P_iff_exists_acceptsWithin_polyBound`,
* `SAT_mem_P_iff_ClayPVersusNP`

into the Milestone A correspondence. The informal spelling `ℕ ⊧ₘ σ_SAT`
is recorded as the Foundation form `ℕ↓[ℒₒᵣ] ⊧ σ_SAT`, definitionally
`σ_SAT.Realize ℕ` (`FFL.FirstOrder.Tarski.models_iff`).
-/

open FFL.FirstOrder
open FFL.FirstOrder.Semiformula
open Cslib.Complexity

namespace PCNPStep2

/-- Negation of a sentence is satisfied in `ℕ` exactly when the sentence
is not. -/
lemma nat_models_neg_iff {σ : Sentence ℒₒᵣ} :
    ℕ↓[ℒₒᵣ] ⊧ ∼σ ↔ ¬ (ℕ↓[ℒₒᵣ] ⊧ σ) := by
  simp [models_iff, Realize, EvalAux_neg]

/-- Standard-model satisfaction of `σ_SAT` is the Clay Millennium
statement. The exact Foundation form of the informal `ℕ ⊧ₘ σ_SAT` is
`ℕ↓[ℒₒᵣ] ⊧ σ_SAT`. -/
theorem nat_models_σ_SAT_iff :
    ℕ↓[ℒₒᵣ] ⊧ σ_SAT ↔ Millennium.ClayPVersusNP :=
  nat_models_σ_SAT_iff_exists.trans <|
    SAT_mem_P_iff_exists_acceptsWithin_polyBound.symm.trans
      SAT_mem_P_iff_ClayPVersusNP

/-- Negation side of `nat_models_σ_SAT_iff`. -/
theorem nat_models_neg_σ_SAT_iff :
    ℕ↓[ℒₒᵣ] ⊧ ∼σ_SAT ↔ ¬ Millennium.ClayPVersusNP :=
  nat_models_neg_iff.trans nat_models_σ_SAT_iff.not

end PCNPStep2

#print axioms PCNPStep2.nat_models_σ_SAT_iff
#print axioms PCNPStep2.nat_models_neg_σ_SAT_iff
#print axioms PCNPStep2.nat_models_σ_SAT_iff_exists
#print axioms PCNPStep2.SAT_mem_P_iff_exists_acceptsWithin_polyBound
