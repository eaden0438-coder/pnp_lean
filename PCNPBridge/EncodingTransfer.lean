/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction.Equiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import PCNP.Encoding
import PCNPBridge.Classes

/-!
# Encoding invariance of frontier `P`

If two encodings of the same type are polynomial-time interconvertible,
they determine the same class `Cslib.Complexity.P`. In particular,
`Turing.MultiTapeTM.encBits` and `encWord Bool` are interconvertible.

The analogous statement for `Cslib.Complexity.NP` follows from the
same identity conversions: they are polynomial-time many-one reductions
both ways, and `Cslib.Complexity.PolyTimeEquiv.mem_NP_iff` already
realigns certificate-length polynomials.
-/

namespace Env

open Turing.MultiTapeTM

/-- The standard pair encoding converts when the instance encodings do. -/
theorem id_encPair_of_id {α : Type} {enc enc' : α ↪ List Bool}
    (h : ComputableInPolyTime (fun a : α => a) enc enc') :
    ComputableInPolyTime (fun p : α × List Bool => p)
      (encPair enc encBits) (encPair enc' encBits) := by
  have hfst : ComputableInPolyTime (fun p : α × List Bool => p.1)
      (encPair enc encBits) enc' :=
    h.comp (ComputableInPolyTime.fst enc encBits)
  have hsnd : ComputableInPolyTime (fun p : α × List Bool => p.2)
      (encPair enc encBits) encBits :=
    ComputableInPolyTime.snd enc encBits
  exact (ComputableInPolyTime.prod hfst hsnd).of_enc_eq fun p => rfl

/-- `encBits.trans (encList (encFintype Bool))` is `encWord Bool`. -/
theorem encBits_trans_encList_encFintype_bool :
    encBits.trans (encList (Cslib.Encoding.encFintype Bool)) = encWord Bool := by
  ext w
  simp [encWord, encBits, Function.Embedding.trans]

/-- Identity conversion between raw Boolean words and `encWord Bool`. -/
theorem id_encBits_encWord_bool :
    ComputableInPolyTime (fun w : List Bool => w) encBits (encWord Bool) ∧
      ComputableInPolyTime (fun w : List Bool => w) (encWord Bool) encBits := by
  have h := trans_encList_polyTime (encIn := encBits)
    (enc := Cslib.Encoding.encFintype Bool)
  constructor
  · exact h.1.of_enc_eq fun w => by rw [encBits_trans_encList_encFintype_bool]
  · exact h.2.comp (ComputableInPolyTime.of_eq (f := fun w : List Bool => w)
      (encIn := encWord Bool)
      (encOut := encBits.trans (encList (Cslib.Encoding.encFintype Bool)))
      fun w => by rw [encBits_trans_encList_encFintype_bool])

/-- Membership in frontier `P` is invariant under polynomial-time identity
conversions of the encoding. -/
theorem mem_P_enc_iff_of_id {α : Type} {enc enc' : α ↪ List Bool} {A : Set α}
    (hfwd : ComputableInPolyTime (fun a : α => a) enc enc')
    (hrev : ComputableInPolyTime (fun a : α => a) enc' enc) :
    A ∈ Cslib.Complexity.P enc ↔ A ∈ Cslib.Complexity.P enc' := by
  constructor
  · rintro ⟨f, hf, hA⟩
    exact ⟨f, hf.comp hrev, hA⟩
  · rintro ⟨f, hf, hA⟩
    exact ⟨f, hf.comp hfwd, hA⟩

theorem P_encBits_eq_P_encWord_bool :
    Cslib.Complexity.P (encBits : List Bool ↪ List Bool) =
      Cslib.Complexity.P (encWord Bool) := by
  ext A
  exact mem_P_enc_iff_of_id id_encBits_encWord_bool.1 id_encBits_encWord_bool.2

/-- The identity map is a polynomial-time many-one reduction from `A`
to itself, once the encodings are polynomial-time interconvertible. -/
theorem polyTimeReducible_id_of_id {α : Type} {enc enc' : α ↪ List Bool}
    {A : Set α} (h : ComputableInPolyTime (fun a : α => a) enc enc') :
    Cslib.Complexity.PolyTimeReducible enc enc' A A :=
  ⟨fun a => a, h, fun _ => Iff.rfl⟩

/-- Membership in frontier `NP` is invariant under polynomial-time identity
conversions of the encoding. Certificate-length polynomials are realigned
by `PolyTimeReducible.mem_NP`. -/
theorem mem_NP_enc_iff_of_id {α : Type} {enc enc' : α ↪ List Bool} {A : Set α}
    (hfwd : ComputableInPolyTime (fun a : α => a) enc enc')
    (hrev : ComputableInPolyTime (fun a : α => a) enc' enc) :
    A ∈ Cslib.Complexity.NP enc ↔ A ∈ Cslib.Complexity.NP enc' :=
  Cslib.Complexity.PolyTimeEquiv.mem_NP_iff
    ⟨polyTimeReducible_id_of_id hfwd, polyTimeReducible_id_of_id hrev⟩

theorem NP_encBits_eq_NP_encWord_bool :
    Cslib.Complexity.NP (encBits : List Bool ↪ List Bool) =
      Cslib.Complexity.NP (encWord Bool) := by
  ext A
  exact mem_NP_enc_iff_of_id id_encBits_encWord_bool.1 id_encBits_encWord_bool.2

/-- Equality of frontier `P` and `NP` is likewise invariant under
polynomial-time identity conversions of the encoding. -/
theorem P_eq_NP_iff_of_id {α : Type} {enc enc' : α ↪ List Bool}
    (hfwd : ComputableInPolyTime (fun a : α => a) enc enc')
    (hrev : ComputableInPolyTime (fun a : α => a) enc' enc) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc ↔
      Cslib.Complexity.P enc' = Cslib.Complexity.NP enc' := by
  constructor
  · intro h
    ext A
    rw [← mem_P_enc_iff_of_id hfwd hrev, h, mem_NP_enc_iff_of_id hfwd hrev]
  · intro h
    ext A
    rw [mem_P_enc_iff_of_id hfwd hrev, h, ← mem_NP_enc_iff_of_id hfwd hrev]

theorem P_eq_NP_encBits_iff_encWord_bool :
    Cslib.Complexity.P (encBits : List Bool ↪ List Bool) =
      Cslib.Complexity.NP encBits ↔
    Cslib.Complexity.P (encWord Bool) = Cslib.Complexity.NP (encWord Bool) :=
  P_eq_NP_iff_of_id id_encBits_encWord_bool.1 id_encBits_encWord_bool.2

end Env
