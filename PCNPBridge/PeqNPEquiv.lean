/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.EncodeSimNP
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable

/-!
# Official `P = NP` and frontier class equality

`Env.PeqNP` compares official Cook classes on every finite alphabet of
size at least 2. After the membership transfers
`mem_P_iff_mem_cslibP` and `mem_NP_iff_mem_cslibNP`, that statement is
equivalent to agreement of frontier `P` and `NP` on every `encWord σ`
(`PeqNP_encWord`).

The remaining direction of Cook's alphabet-independence remark is that
agreement on those word encodings implies agreement on every type and
encoding (`CslibPeqNP`). The argument is: `Bool` has cardinality 2, so
`PeqNP_encWord` gives `P (encWord Bool) = NP (encWord Bool)`; the
identity is polynomial-time in both directions between `encWord Bool`
and `encBits`; SAT pulled back along `cnfDecoder` is `NP`-complete on
`encBits`; an `NP`-complete problem in `P` yields `P enc = NP enc` for
every encoding.
-/

namespace Env

open Cslib
open Cslib.Encoding hiding encBits encBits_apply
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Official `P = NP` is equivalent to frontier `P` and `NP` agreeing on
every `encWord σ` for `|σ| ≥ 2`. -/
theorem PeqNP_iff_PeqNP_encWord : PeqNP ↔ PeqNP_encWord := by
  constructor
  · intro h σ _ _ hσ
    ext L
    rw [← mem_P_iff_mem_cslibP, ← mem_NP_iff_mem_cslibNP]
    exact (Set.ext_iff.mp (h σ hσ) L)
  · intro h σ _ _ hσ
    ext L
    rw [mem_P_iff_mem_cslibP, mem_NP_iff_mem_cslibNP]
    exact (Set.ext_iff.mp (h σ hσ) L)

/-- The identity is polynomial-time from raw bits to the official
`encWord` encoding of Boolean words. -/
theorem id_encBits_to_encWord_Bool :
    ComputableInPolyTime (fun w : List Bool => w) encBits (encWord Bool) :=
  (bits_encList_polyTime (encFintype Bool)).1

/-- The identity is polynomial-time from `encWord Bool` back to raw bits. -/
theorem id_encWord_Bool_to_encBits :
    ComputableInPolyTime (fun w : List Bool => w) (encWord Bool) encBits :=
  (bits_encList_polyTime (encFintype Bool)).2

/-- Frontier `P` does not depend on whether Boolean words are presented
as raw bits or as `encWord Bool`. -/
theorem mem_P_encBits_iff_mem_P_encWord_Bool {L : Set (List Bool)} :
    L ∈ Cslib.Complexity.P encBits ↔ L ∈ Cslib.Complexity.P (encWord Bool) := by
  constructor
  · intro h
    exact PolyTimeReducible.mem_P
      (⟨id, id_encWord_Bool_to_encBits, fun _ => Iff.rfl⟩ :
        PolyTimeReducible (encWord Bool) encBits L L) h
  · intro h
    exact PolyTimeReducible.mem_P
      (⟨id, id_encBits_to_encWord_Bool, fun _ => Iff.rfl⟩ :
        PolyTimeReducible encBits (encWord Bool) L L) h

/-- Frontier `NP` does not depend on whether Boolean words are presented
as raw bits or as `encWord Bool`. -/
theorem mem_NP_encBits_iff_mem_NP_encWord_Bool {L : Set (List Bool)} :
    L ∈ Cslib.Complexity.NP encBits ↔ L ∈ Cslib.Complexity.NP (encWord Bool) := by
  constructor
  · intro h
    exact PolyTimeReducible.mem_NP
      (⟨id, id_encWord_Bool_to_encBits, fun _ => Iff.rfl⟩ :
        PolyTimeReducible (encWord Bool) encBits L L) h
  · intro h
    exact PolyTimeReducible.mem_NP
      (⟨id, id_encBits_to_encWord_Bool, fun _ => Iff.rfl⟩ :
        PolyTimeReducible encBits (encWord Bool) L L) h

theorem one_lt_card_Bool : 1 < Fintype.card Bool := by
  decide

/-- If frontier `P` and `NP` agree on every `encWord σ` for `|σ| ≥ 2`,
they agree for every type and encoding. -/
theorem CslibPeqNP_of_PeqNP_encWord (h : PeqNP_encWord) : CslibPeqNP := by
  have hword : Cslib.Complexity.P (encWord Bool) = Cslib.Complexity.NP (encWord Bool) :=
    h Bool one_lt_card_Bool
  have hbits : Cslib.Complexity.P encBits = Cslib.Complexity.NP encBits := by
    ext L
    rw [mem_P_encBits_iff_mem_P_encWord_Bool, mem_NP_encBits_iff_mem_NP_encWord_Bool, hword]
  have hsat : NPComplete encBits (cnfDecoder.decode ⁻¹' SAT) :=
    CookLevin.SAT_npComplete.preimage_decode cnfDecoder
  have hsatP : cnfDecoder.decode ⁻¹' SAT ∈ Cslib.Complexity.P encBits :=
    hbits ▸ hsat.1
  intro α enc
  exact hsat.P_eq_NP_of_mem_P hsatP enc

/-- Frontier agreement on official word encodings is the same as agreement
on every type and encoding. -/
theorem PeqNP_encWord_iff_CslibPeqNP : PeqNP_encWord ↔ CslibPeqNP :=
  ⟨CslibPeqNP_of_PeqNP_encWord, PeqNP_encWord_of_cslibPeqNP⟩

/-- Official `P = NP` is equivalent to frontier `P` and `NP` agreeing on
every type and encoding. -/
theorem PeqNP_iff_CslibPeqNP : PeqNP ↔ CslibPeqNP :=
  PeqNP_iff_PeqNP_encWord.trans PeqNP_encWord_iff_CslibPeqNP

end Env
