/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.ClayEquiv
import CslibFrontier.Computability.Complexity.Classes.P.Complement

/-!
# Clay problem as a standard-interpretation correspondence

This file begins the translation of `Millennium.ClayPVersusNP` into a
single ZFC sentence, via the already-proved reduction to `SAT ∈ P`.

The Lean-level composition

  `SAT ∈ P encCNF  ↔  Env.CslibPeqNP  ↔  Millennium.ClayPVersusNP`

is proved here (standard three axioms only). The intended ZFC sentence
`φ_Clay : SetTheorySentence` and the theorems

  `Universe.{u}↓[ℒₛₑₜ] ⊧ φ_Clay  ↔  Millennium.ClayPVersusNP`

  `Universe.{u}↓[ℒₛₑₜ] ⊧ ∼φ_Clay  ↔  ¬ Millennium.ClayPVersusNP`

are the remaining objects of this milestone; see `STEP2_TRANSLATION.md`
for the chosen machine model (cslib multi-tape / `Universal.universal`,
already bridged to official TM2) and for what is still required to
internalize `universal` and `CNF.Satisfiable` as Foundation formulas
over `ω`.
-/

open Cslib.Complexity

namespace PCNPStep2

/-- The right-hand side of `Cslib.Complexity.SAT_mem_P_iff` is
`Env.CslibPeqNP`, up to implicit vs explicit type binders. -/
theorem SAT_mem_P_iff_CslibPeqNP :
    SAT ∈ P encCNF ↔ Env.CslibPeqNP := by
  refine SAT_mem_P_iff.trans ?_
  constructor
  · intro h α enc
    exact h enc
  · intro h β enc
    exact h β enc

/-- `SAT ∈ P` (cslib, `encCNF`) is equivalent to `Millennium.ClayPVersusNP`. -/
theorem SAT_mem_P_iff_ClayPVersusNP :
    SAT ∈ P encCNF ↔ Millennium.ClayPVersusNP :=
  SAT_mem_P_iff_CslibPeqNP.trans Env.CslibPeqNP_iff_ClayPVersusNP

/-- Negation form of `SAT_mem_P_iff_ClayPVersusNP`. -/
theorem not_SAT_mem_P_iff_not_ClayPVersusNP :
    SAT ∉ P encCNF ↔ ¬ Millennium.ClayPVersusNP :=
  SAT_mem_P_iff_ClayPVersusNP.not

end PCNPStep2

#print axioms PCNPStep2.SAT_mem_P_iff_CslibPeqNP
#print axioms PCNPStep2.SAT_mem_P_iff_ClayPVersusNP
#print axioms PCNPStep2.not_SAT_mem_P_iff_not_ClayPVersusNP
