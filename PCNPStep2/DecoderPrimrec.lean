/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Cslib.Computability.Encoding.Delimit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import PCNPStep2.EncodingsPrimrec

/-!
# Primitive-recursive total decoders for `encCNF`

`undelimit`, `dropDelimited`, `frames`, `ofBits` and `decCNF.decode` are
shown primitive recursive, hence so is the SAT predicate on bit-strings
and on Gödel numbers.
-/

open Encodable
open Cslib.Encoding
open Turing.MultiTapeTM
open Cslib.Complexity
open Cslib.Logic.PL

namespace PCNPStep2

/-! ### `undelimit` -/

/-- One pair-consuming step of `undelimit`, written with `getElem?` so that
it is obviously primitive recursive. -/
def undelimitStep (s : List Bool × List Bool) : List Bool × List Bool :=
  letI : BEq (Option Bool) := instBEqOfDecidableEq
  bif s.1[0]? == some true then
    Option.casesOn s.1[1]? ([], s.2) (fun b => (s.1.drop 2, s.2 ++ [b]))
  else ([], s.2)

lemma undelimitStep_eq (s : List Bool × List Bool) :
    undelimitStep s =
      match s.1 with
      | true :: b :: v => (v, s.2 ++ [b])
      | _ => ([], s.2) := by
  rcases s with ⟨w, acc⟩
  cases w with
  | nil => simp [undelimitStep]
  | cons a v =>
    cases v with
    | nil => cases a <;> simp [undelimitStep]
    | cons b v => cases a <;> simp [undelimitStep]

lemma primrec_undelimitStep : Primrec undelimitStep :=
  (Primrec.cond
    (Primrec.beq.comp (Primrec.list_getElem?.comp Primrec.fst (Primrec.const 0))
      (Primrec.const (some true)))
    (Primrec.option_casesOn (o := fun s : List Bool × List Bool => s.1[1]?)
      (f := fun s => ([], s.2))
      (g := fun s b => (s.1.drop 2, s.2 ++ [b]))
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.const 1))
      (Primrec.pair (Primrec.const []) Primrec.snd)
      ((Primrec.pair
        (Primrec.list_drop.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
        (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂))
    (Primrec.pair (Primrec.const []) Primrec.snd)).of_eq fun _ => rfl

lemma undelimit_step_iterate (fuel : ℕ) (w acc : List Bool) (hw : w.length ≤ fuel) :
    (undelimitStep^[fuel] (w, acc)).2 = acc ++ undelimit w := by
  induction fuel generalizing w acc with
  | zero =>
    have : w = [] := by cases w <;> simp_all
    subst this
    simp [undelimit]
  | succ fuel ih =>
    simp only [Function.iterate_succ_apply, undelimitStep_eq]
    cases w with
    | nil =>
      have stay : ∀ k acc, undelimitStep^[k] ([], acc) = ([], acc) := by
        intro k acc
        induction k with
        | zero => rfl
        | succ k ih =>
          simp [Function.iterate_succ_apply', ih, undelimitStep_eq, undelimitStep]
      simp [stay, undelimit]
    | cons a v =>
      cases v with
      | nil =>
        have stay : ∀ k acc, undelimitStep^[k] ([], acc) = ([], acc) := by
          intro k acc
          induction k with
          | zero => rfl
          | succ k ih =>
            simp [Function.iterate_succ_apply', ih, undelimitStep_eq, undelimitStep]
        cases a <;> simp [stay, undelimit]
      | cons b v =>
        cases a with
        | false =>
          have stay : ∀ k acc, undelimitStep^[k] ([], acc) = ([], acc) := by
            intro k acc
            induction k with
            | zero => rfl
            | succ k ih =>
              simp [Function.iterate_succ_apply', ih, undelimitStep_eq, undelimitStep]
          simp [stay, undelimit]
        | true =>
          have hv : v.length ≤ fuel := by
            have : (true :: b :: v).length = v.length + 2 := by simp
            omega
          rw [ih v (acc ++ [b]) hv]
          simp [undelimit]

def undelimitFuel (fuel : ℕ) (w : List Bool) : List Bool :=
  (undelimitStep^[fuel] (w, [])).2

lemma undelimitFuel_length (w : List Bool) :
    undelimitFuel w.length w = undelimit w := by
  simpa [undelimitFuel] using undelimit_step_iterate w.length w [] le_rfl

lemma primrec_undelimitFuel : Primrec₂ undelimitFuel :=
  (Primrec.snd.comp
    (Primrec.nat_iterate Primrec.fst
      (Primrec.pair Primrec.snd (Primrec.const ([] : List Bool)))
      (primrec_undelimitStep.comp Primrec.snd).to₂)).to₂.of_eq
    fun _ _ => rfl

lemma primrec_undelimit : Primrec (undelimit : List Bool → List Bool) :=
  (primrec_undelimitFuel.comp Primrec.list_length Primrec.id).of_eq fun w =>
    undelimitFuel_length w



/-! ### `dropDelimited` -/

/-- One step toward `dropDelimited`. The flag is `true` once the suffix has
been found. -/
def dropDelimStep (s : List Bool × Bool) : List Bool × Bool :=
  letI : BEq (Option Bool) := instBEqOfDecidableEq
  bif s.2 then s
  else
    bif s.1[0]? == some true then
      Option.casesOn s.1[1]? ([], true) (fun _ => (s.1.drop 2, false))
    else
      Option.casesOn s.1[0]? ([], true) (fun _ => (s.1.drop 1, true))

lemma dropDelimStep_eq (s : List Bool × Bool) :
    dropDelimStep s =
      if s.2 then s
      else
        match s.1 with
        | true :: _ :: v => (v, false)
        | false :: v => (v, true)
        | _ => ([], true) := by
  rcases s with ⟨w, done⟩
  cases done with
  | true => simp [dropDelimStep]
  | false =>
    cases w with
    | nil => simp [dropDelimStep]
    | cons a v =>
      cases a with
      | false => simp [dropDelimStep]
      | true =>
        cases v with
        | nil => simp [dropDelimStep]
        | cons _ v => simp [dropDelimStep]

lemma primrec_dropDelimStep : Primrec dropDelimStep :=
  (Primrec.cond Primrec.snd Primrec.id
    (Primrec.cond
      (Primrec.beq.comp (Primrec.list_getElem?.comp Primrec.fst (Primrec.const 0))
        (Primrec.const (some true)))
      (Primrec.option_casesOn (o := fun s : List Bool × Bool => s.1[1]?)
        (f := fun _ => (([] : List Bool), true))
        (g := fun s _ => (s.1.drop 2, false))
        (Primrec.list_getElem?.comp Primrec.fst (Primrec.const 1))
        (Primrec.pair (Primrec.const []) (Primrec.const true))
        ((Primrec.pair
          (Primrec.list_drop.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
          (Primrec.const false)).to₂))
      (Primrec.option_casesOn (o := fun s : List Bool × Bool => s.1[0]?)
        (f := fun _ => (([] : List Bool), true))
        (g := fun s _ => (s.1.drop 1, true))
        (Primrec.list_getElem?.comp Primrec.fst (Primrec.const 0))
        (Primrec.pair (Primrec.const []) (Primrec.const true))
        ((Primrec.pair
          (Primrec.list_drop.comp (Primrec.const 1) (Primrec.fst.comp Primrec.fst))
          (Primrec.const true)).to₂)))).of_eq fun _ => rfl

lemma dropDelim_iterate (fuel : ℕ) (w : List Bool) (hw : w.length ≤ fuel) :
    (dropDelimStep^[fuel] (w, false)).1 = dropDelimited w := by
  induction fuel generalizing w with
  | zero =>
    have : w = [] := by cases w <;> simp_all
    subst this
    simp [dropDelimited]
  | succ fuel ih =>
    simp only [Function.iterate_succ_apply, dropDelimStep_eq]
    cases w with
    | nil =>
      have stay : ∀ k, dropDelimStep^[k] ([], true) = ([], true) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp [Function.iterate_succ_apply', ih, dropDelimStep]
      simp [stay, dropDelimited]
    | cons a v =>
      cases a with
      | false =>
        have stay : ∀ k acc, dropDelimStep^[k] (acc, true) = (acc, true) := by
          intro k acc
          induction k with
          | zero => rfl
          | succ k ih => simp [Function.iterate_succ_apply', ih, dropDelimStep]
        simp [stay, dropDelimited]
      | true =>
        cases v with
        | nil =>
          have stay : ∀ k, dropDelimStep^[k] ([], true) = ([], true) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => simp [Function.iterate_succ_apply', ih, dropDelimStep]
          simp [stay, dropDelimited]
        | cons b v =>
          have hv : v.length ≤ fuel := by simp at hw; omega
          -- after one step we are at (v, false)
          simpa [dropDelimited] using ih v hv

lemma primrec_dropDelimited : Primrec (dropDelimited : List Bool → List Bool) := by
  have hh : Primrec₂ (fun _ : List Bool => dropDelimStep) :=
    primrec_dropDelimStep.comp Primrec.snd
  exact (Primrec.fst.comp
    (Primrec.nat_iterate Primrec.list_length
      (Primrec.pair Primrec.id (Primrec.const false)) hh)).of_eq
    fun w => by simp [dropDelim_iterate]

/-! ### `ofBits` -/

lemma primrec_ofBits : Primrec (ofBits : List Bool → ℕ) := by
  have hh : Primrec₂ (fun _ : List Bool => fun q : Bool × ℕ => Nat.bit q.1 q.2) :=
    primrec_bit.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hh).of_eq fun _ => rfl



/-! ### `frames` -/

/-- Peel one framed word off the front of the remaining input. -/
def framesStep (s : List Bool × List (List Bool)) : List Bool × List (List Bool) :=
  bif decide (s.1 = []) then s
  else (dropDelimited s.1, s.2 ++ [undelimit s.1])

lemma framesStep_eq (s : List Bool × List (List Bool)) :
    framesStep s =
      if s.1 = [] then s else (dropDelimited s.1, s.2 ++ [undelimit s.1]) := by
  simp [framesStep]

lemma primrec_framesStep : Primrec framesStep :=
  (Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const ([] : List Bool)))
    Primrec.id
    (Primrec.pair (primrec_dropDelimited.comp Primrec.fst)
      (Primrec.list_concat.comp Primrec.snd (primrec_undelimit.comp Primrec.fst)))).of_eq
    fun s => by
      simp [framesStep, Bool.beq_eq_decide_eq]

lemma frames_iterate (fuel : ℕ) (w : List Bool) (acc : List (List Bool))
    (hw : w.length ≤ fuel) :
    (framesStep^[fuel] (w, acc)).2 = acc ++ frames w := by
  induction fuel generalizing w acc with
  | zero =>
    have : w = [] := by cases w <;> simp_all
    subst this
    simp [frames]
  | succ fuel ih =>
    simp only [Function.iterate_succ_apply, framesStep_eq]
    by_cases h : w = []
    · subst h
      have stay : ∀ k acc, framesStep^[k] ([], acc) = ([], acc) := by
        intro k acc
        induction k with
        | zero => rfl
        | succ k ih => simp [Function.iterate_succ_apply', ih, framesStep]
      simp [stay, frames]
    · have hlen : (dropDelimited w).length < w.length :=
        length_dropDelimited_lt h
      have hv : (dropDelimited w).length ≤ fuel := by omega
      simp [h]
      rw [ih (dropDelimited w) (acc ++ [undelimit w]) hv]
      simp [List.append_assoc]
      congr 1
      conv_rhs => rw [frames, dif_neg h]

lemma primrec_frames : Primrec (frames : List Bool → List (List Bool)) := by
  have hh : Primrec₂ (fun _ : List Bool => framesStep) :=
    primrec_framesStep.comp Primrec.snd
  exact (Primrec.snd.comp
    (Primrec.nat_iterate Primrec.list_length
      (Primrec.pair Primrec.id (Primrec.const ([] : List (List Bool)))) hh)).of_eq
    fun w => by simp [frames_iterate]



/-! ### The `encCNF` decoder and `SatNat` -/

/-- Literal decoder: `ofBits` on the framed first component, `headD false` on the rest. -/
def decodeLiteral (w : List Bool) : ℕ × Bool :=
  (ofBits (undelimit w), (dropDelimited w).headD false)

lemma decodeLiteral_eq (w : List Bool) :
    decodeLiteral w = (Decoder.nat.pair Decoder.bool).decode w := by
  simp [decodeLiteral, Decoder.pair, Decoder.nat, Decoder.bool]

lemma primrec_decodeLiteral : Primrec decodeLiteral :=
  (Primrec.pair (primrec_ofBits.comp primrec_undelimit)
    (Primrec.option_getD.comp (Primrec.list_head?.comp primrec_dropDelimited)
      (Primrec.const false))).of_eq
    fun w => by simp [decodeLiteral, List.headD_eq_head?_getD]

/-- Clause decoder: decode each framed literal. -/
def decodeClause (w : List Bool) : List (ℕ × Bool) :=
  (frames w).map decodeLiteral

lemma decodeClause_eq (w : List Bool) :
    decodeClause w = (Decoder.nat.pair Decoder.bool).list.decode w := by
  simp [decodeClause, Decoder.list, decodeLiteral_eq]

lemma primrec_decodeClause : Primrec decodeClause := by
  have hg : Primrec₂ (fun _ : List Bool => decodeLiteral) :=
    primrec_decodeLiteral.comp Primrec.snd
  exact (Primrec.list_map primrec_frames hg).of_eq fun _ => rfl

/-- Word decoder for `encCNF`, equal to `decCNF.decode`. -/
def decodeCNFWord (w : List Bool) : CNF ℕ :=
  (frames w).map decodeClause

lemma decodeCNFWord_eq (w : List Bool) : decodeCNFWord w = decCNF.decode w := by
  simp [decodeCNFWord, decCNF, Decoder.list, decodeClause_eq]

lemma primrec_decodeCNFWord : Primrec decodeCNFWord := by
  have hg : Primrec₂ (fun _ : List Bool => decodeClause) :=
    primrec_decodeClause.comp Primrec.snd
  exact (Primrec.list_map primrec_frames hg).of_eq fun _ => rfl

lemma primrec_isEncCNF : PrimrecPred isEncCNF :=
  (Primrec.eq.comp (primrec_encCNF.comp primrec_decodeCNFWord) Primrec.id).of_eq
    fun w => by simp [isEncCNF, decodeCNFWord_eq]

end PCNPStep2
