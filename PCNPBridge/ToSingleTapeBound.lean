/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Cslib.Foundations.Data.Nat.PolynomialBound
import PCNP.ToSingleTape

/-!
# Official `PolynomiallyBounded` wrapper for the scan budget

This file packages `simTime_le_of_pow_bound` as a `PolynomiallyBounded`
statement. It belongs to the `PCNPBridge` target, not to `PCNP`:
`Cslib.Foundations.Data.Nat.PolynomialBound` imports
`Mathlib.Analysis.Asymptotics.Lemmas`, whose olean closure overflows a
15 GiB machine during `leanchecker` replay of the `PCNP` target.
-/

namespace Env.MultiToSingle

open Cslib

/-- The scan budget, measured as a function of the official running time, is
polynomially bounded whenever that running time is. -/
theorem polynomiallyBounded_simTime {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded fun n => simTime (t n) (t n) := by
  obtain ⟨c, d, hc⟩ := polynomiallyBounded_iff_le.1 ht
  refine polynomiallyBounded_iff_le.2 ⟨16 * c * c + 14 * c + 4, 2 * d, fun n => ?_⟩
  exact simTime_le_of_pow_bound hc n

end Env.MultiToSingle
