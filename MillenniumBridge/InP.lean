/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import MillenniumBridge.CslibToTM2
import CslibFrontier.Computability.Complexity.Classes.P

/-!
# Millennium `InPolynomialTime` and cslib `P` on `encWord`

On the identity string encoding used by `ClayPVersusNP`, a Millennium
language is in polynomial time if and only if its underlying set is in
frontier `P` under `encWord σ` (that is, `encList (encFintype σ)`). Both
directions of the TM2 ↔ cslib simulation are already proved; this file
only transfers the decision condition through `languageSet`.
-/

open Cslib Cslib.Encoding Cslib.Complexity
open Computability
open Turing.MultiTapeTM
namespace Millennium

/-- `InPolynomialTime` on `fin_encoding_string σ` is membership of the
underlying set in cslib `P` under the binary word encoding `encWord σ`. -/
theorem InPolynomialTime_iff_mem_cslibP
    {σ : Type} [Fintype σ] {L : Language (List σ)} :
    InPolynomialTime (fin_encoding_string σ) L ↔
      languageSet L ∈ Cslib.Complexity.P (encWord σ) := by
  constructor
  · intro h
    obtain ⟨f, hf, hdec⟩ := h
    refine ⟨f, ?_, fun w => (mem_languageSet (a := w)).trans (hdec w)⟩
    exact TM2ComputableInPolyTime.toComputableInPolyTime_encBool
      (ea := (fin_encoding_string σ).encode) hf fun w => rfl
  · intro h
    obtain ⟨f, hf, hdec⟩ := h
    refine ⟨f, ?_, fun w => (mem_languageSet (a := w)).symm.trans (hdec w)⟩
    exact CslibToTM2.ComputableInPolyTime.toTM2ComputableInPolyTime_fin_encoding_string
      (f := f) hf

end Millennium

#print axioms Millennium.InPolynomialTime_iff_mem_cslibP
