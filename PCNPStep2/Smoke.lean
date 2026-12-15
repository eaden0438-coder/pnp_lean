/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Foundation.FirstOrder.SetTheory.ZF.Basic
import Foundation.FirstOrder.SetTheory.Universe
import Foundation.Logic.Entailment
import Foundation.FirstOrder.Incompleteness.StandardProvability
import PCNPBridge.ClayEquiv
import CslibFrontier.Computability.Complexity.Classes.P.Complement

/-!
Smoke checks that Foundation (vendored, bumped to this workspace's pins)
and this project's Step-1 correspondence are in one Lake workspace, so a
later theorem can mention both `𝗭𝗙𝗖 ⊢ φ` and `Millennium.ClayPVersusNP`.

This file contains only `#check` lines. It does not define `φ_SAT` or
state any Step-2 theorem.
-/

#check FFL.FirstOrder.SetTheory.ZermeloFraenkelChoice
#check FFL.Entailment.Entails
#check FFL.Entailment.Independent
#check FFL.FirstOrder.SetTheory.Universe.models_zfc
#check FFL.FirstOrder.SetTheory.zfc_consistent
#check FFL.FirstOrder.Arithmetic.models_standardProvability_iff
#check Env.CslibPeqNP_iff_ClayPVersusNP
#check Cslib.Complexity.SAT_mem_P_iff
