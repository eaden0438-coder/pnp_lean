/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import MillenniumBridge.InP
import MillenniumBridge.InNP
import Mathlib.Data.Fintype.EquivFin

/-!
# `ClayPVersusNP` and class equality on `encWord`

`Millennium.ClayPVersusNP` quantifies over finite alphabets with a
`Nontrivial` instance. The frontier comparison `PeqNP_encWord` used here
quantifies over finite alphabets of cardinality at least 2. Those
conditions are equivalent, and the correspondence is proved explicitly
as `nontrivial_iff_one_lt_card`.

The official `Env.PeqNP_encWord` also carries a `[DecidableEq σ]`
instance, which is not needed for cslib `P` / `NP` or for the
membership iffs in this target. The two forms are identified in the
`PCNPBridge` target by supplying classical decidable equality.
-/

open Cslib.Complexity
open Millennium

namespace MillenniumBridge

/-- Intermediate comparison: frontier `P` and `NP` agree on `encWord σ`
for every finite alphabet of size at least 2. This is the same
proposition as official `Env.PeqNP_encWord`, except that it does not
ask for `[DecidableEq σ]`. -/
def PeqNP_encWord : Prop :=
  ∀ (σ : Type) [Fintype σ],
    1 < Fintype.card σ →
      Cslib.Complexity.P (encWord σ) = Cslib.Complexity.NP (encWord σ)

/-- For a finite type, `Nontrivial` is exactly cardinality at least 2.
This is the alphabet-quantifier gap between `ClayPVersusNP`
(`[Fintype] [Nontrivial]`) and `PeqNP_encWord` (`1 < Fintype.card`). -/
theorem nontrivial_iff_one_lt_card {σ : Type} [Fintype σ] :
    Nontrivial σ ↔ 1 < Fintype.card σ :=
  Fintype.one_lt_card_iff_nontrivial.symm

/-- A predicate on words recovers its underlying set. -/
theorem languageSet_mem {α : Type} (A : Set α) :
    languageSet (fun a => a ∈ A) = A :=
  rfl

/-- On a single alphabet, Millennium P/NP agreement on languages is
frontier `P` / `NP` agreement on `encWord`. -/
theorem classEquality_on_alphabet_iff {σ : Type} [Fintype σ] :
    (∀ L : Language (List σ),
        InPolynomialTime (fin_encoding_string σ) L ↔
          InNondeterministicPolynomialTime (fin_encoding_string σ) L) ↔
      Cslib.Complexity.P (encWord σ) = Cslib.Complexity.NP (encWord σ) := by
  constructor
  · intro h
    ext A
    let L : Language (List σ) := fun w => w ∈ A
    have hset : languageSet L = A := languageSet_mem A
    rw [← hset, ← InPolynomialTime_iff_mem_cslibP,
      ← InNondeterministicPolynomialTime_iff_mem_cslibNP]
    exact h L
  · intro h L
    rw [InPolynomialTime_iff_mem_cslibP,
      InNondeterministicPolynomialTime_iff_mem_cslibNP, h]

/-- `ClayPVersusNP` is equivalent to frontier `P` and `NP` agreeing on
`encWord σ` for every finite alphabet of size at least 2. The alphabet
quantifiers correspond by `nontrivial_iff_one_lt_card`. -/
theorem ClayPVersusNP_iff_PeqNP_encWord :
    ClayPVersusNP ↔ PeqNP_encWord := by
  constructor
  · intro h σ _ hcard
    exact (classEquality_on_alphabet_iff (σ := σ)).mp fun L =>
      @h σ _ ((nontrivial_iff_one_lt_card (σ := σ)).mpr hcard) L
  · intro h alphabet _ instNT L
    exact (classEquality_on_alphabet_iff (σ := alphabet)).mpr
      (h alphabet ((nontrivial_iff_one_lt_card (σ := alphabet)).mp instNT)) L

end MillenniumBridge

#print axioms MillenniumBridge.ClayPVersusNP_iff_PeqNP_encWord
