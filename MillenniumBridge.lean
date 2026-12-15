/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import MillenniumBridge.Encodings
import MillenniumBridge.TM2Space
import MillenniumBridge.TM2Live
import MillenniumBridge.TM2CfgEnc
import MillenniumBridge.TM2StepPoly
import MillenniumBridge.TM2ToCslib
import MillenniumBridge.CslibToTM2
import MillenniumBridge.InP
import MillenniumBridge.InNP
import MillenniumBridge.ClassEquality

/-!
# Bridge between Millennium TM2 and cslib multi-tape polynomial time

This Lake target holds the B2 simulations relating Mathlib
`TM2ComputableInPolyTime` (used by `Millennium.InPolynomialTime`) to
cslib `Turing.MultiTapeTM.ComputableInPolyTime`, and later the P / NP
and class-equality iffs. It is kept off the default `PCNP` target.

The route is TM2 ↔ cslib, not TM2 ↔ official Cook `Env`; see
`STEP1_REPORT.md` §20.8.
-/
