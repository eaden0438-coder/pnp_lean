/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.PeqNPEquiv
import MillenniumBridge.ClassEquality

/-!
# Official `PeqNP` and frontier `CslibPeqNP` versus `ClayPVersusNP`

The membership and class-equality iffs of `MillenniumBridge` compare
Clay languages to frontier `P` / `NP` on the same `encWord` function
as official `Env.encWord`, without importing `PCNP`. This file
identifies the two `encWord`s, identifies official `PeqNP_encWord`
(which also asks for `[DecidableEq σ]`) with the bridge form, and
composes with the already-proved official and Clay iffs.

`PCNPBridge` imports `MillenniumBridge` here; the default `PCNP`
target still does not.
-/

namespace Env

open MillenniumBridge

/-- Official `Env.encWord` is the same function as the `encWord`
restated in `MillenniumBridge`. -/
theorem encWord_eq_bridge {σ : Type} [Fintype σ] :
    encWord σ = _root_.encWord σ :=
  rfl

/-- Official `PeqNP_encWord` (with `[DecidableEq]`) is equivalent to
the MillenniumBridge form (cardinality at least 2, no `DecidableEq`
binder). The extra instance is the classical `DecidableEq` of a
finite type. -/
theorem PeqNP_encWord_iff_bridge : PeqNP_encWord ↔ MillenniumBridge.PeqNP_encWord := by
  constructor
  · intro h σ _ hcard
    letI : DecidableEq σ := Classical.decEq σ
    have h' := h σ hcard
    simpa [encWord_eq_bridge] using h'
  · intro h σ _ _ hcard
    have h' := h σ hcard
    simpa [encWord_eq_bridge] using h'

/-- Official Cook `P = NP` is equivalent to `Millennium.ClayPVersusNP`. -/
theorem PeqNP_iff_ClayPVersusNP : PeqNP ↔ Millennium.ClayPVersusNP :=
  PeqNP_iff_PeqNP_encWord.trans
    (PeqNP_encWord_iff_bridge.trans ClayPVersusNP_iff_PeqNP_encWord.symm)

/-- Frontier `P = NP` on every encoding is equivalent to
`Millennium.ClayPVersusNP`. -/
theorem CslibPeqNP_iff_ClayPVersusNP : CslibPeqNP ↔ Millennium.ClayPVersusNP :=
  PeqNP_encWord_iff_CslibPeqNP.symm.trans
    (PeqNP_encWord_iff_bridge.trans ClayPVersusNP_iff_PeqNP_encWord.symm)

end Env

#print axioms Env.PeqNP_iff_ClayPVersusNP
#print axioms Env.CslibPeqNP_iff_ClayPVersusNP
#print axioms Env.PeqNP_encWord_iff_bridge
