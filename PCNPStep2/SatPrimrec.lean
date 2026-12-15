/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.BinaryRec
import PCNPStep2.DecoderPrimrec
import PCNPStep2.EncodingsPrimrec

/-!
# Primitive-recursive satisfiability

Bounded search over the `2^(φ.vars.length)` assignments listed along the
occurrences of `φ` decides `CNF.Satisfiable`, and is primitive recursive.
Composing with `isEncCNF` and `decodeCNFWord` yields a primitive recursive
characteristic function of `satBits` / `SatNat`.
-/

open Encodable
open Cslib.Complexity
open Cslib.Logic.PL
open Turing.MultiTapeTM

namespace PCNPStep2

instance instDecidableIsEncCNF : DecidablePred isEncCNF :=
  fun w => inferInstanceAs (Decidable (encCNF (decCNF.decode w) = w))

/-! ### Bit tests and the occurrence-list assignment -/

lemma primrec_testBit : Primrec₂ Nat.testBit :=
  (Primrec.nat_bodd.comp
    (Primrec.nat_div.comp Primrec.fst
      (primrec_pow.comp (Primrec.const 2) Primrec.snd))).of_eq
    fun p => by
      simp only [Nat.bodd]
      rw [Nat.testBit_div_two_pow, Nat.zero_add]

lemma testBit_foldr_bit {bs : List Bool} {k : ℕ} (hk : k < bs.length) :
    (bs.foldr Nat.bit 0).testBit k = bs[k] := by
  induction bs generalizing k with
  | nil => cases hk
  | cons b bs ih =>
    cases k with
    | zero =>
      rw [List.foldr_cons, Nat.testBit_bit_zero]
      rfl
    | succ k =>
      rw [List.foldr_cons, Nat.testBit_succ, Nat.bit_div_two]
      exact ih (by simpa using Nat.succ_lt_succ_iff.mp hk)

lemma bit_lt_two_pow (b : Bool) {n k : ℕ} (hn : n < 2 ^ k) :
    Nat.bit b n < 2 ^ (k + 1) := by
  cases b <;> simp [Nat.bit, pow_succ] <;> omega

lemma foldr_bit_lt_two_pow (bs : List Bool) :
    bs.foldr Nat.bit 0 < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldr_cons, List.length_cons]
    exact bit_lt_two_pow b ih

lemma primrec_vars : Primrec (CNF.vars : CNF ℕ → List ℕ) := by
  have hg : Primrec₂ (fun _ : CNF ℕ => fun l : Literal ℕ => l.1) :=
    Primrec.fst.comp Primrec.snd
  exact (Primrec.list_map (α := CNF ℕ) Primrec.list_flatten hg).of_eq
    fun φ => by simp [CNF.vars]

/-- The assignment whose values on `φ.vars` are the bits of `i`. -/
def assignmentBits (φ : CNF ℕ) (i : ℕ) (v : ℕ) : Bool :=
  i.testBit (φ.vars.idxOf v)

def evalCNFBits (φ : CNF ℕ) (i : ℕ) : Bool :=
  φ.eval (assignmentBits φ i)

lemma evalCNFBits_eq (φ : CNF ℕ) (i : ℕ) :
    evalCNFBits φ i =
      φ.all fun c => c.any fun l => i.testBit (φ.vars.idxOf l.1) == l.2 := by
  unfold evalCNFBits CNF.eval assignmentBits
  refine congrArg (List.all φ) ?_
  funext c
  unfold Clause.eval Literal.eval
  rfl

lemma primrec_evalCNFBits : Primrec₂ evalCNFBits := by
  let evalLit : (CNF ℕ × ℕ) → (ℕ × Bool) → Bool :=
    fun p l => p.2.testBit (p.1.vars.idxOf l.1) == l.2
  have hlist : Primrec (fun p : (CNF ℕ × ℕ) × (ℕ × Bool) => p.1.1.vars) :=
    primrec_vars.comp (Primrec.fst.comp Primrec.fst)
  have hvar : Primrec (fun p : (CNF ℕ × ℕ) × (ℕ × Bool) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hidx : Primrec (fun p : (CNF ℕ × ℕ) × (ℕ × Bool) =>
      p.1.1.vars.idxOf p.2.1) :=
    Primrec₂.comp Primrec.list_idxOf hvar hlist
  have hi : Primrec (fun p : (CNF ℕ × ℕ) × (ℕ × Bool) => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hbit : Primrec (fun p : (CNF ℕ × ℕ) × (ℕ × Bool) =>
      p.1.2.testBit (p.1.1.vars.idxOf p.2.1)) :=
    Primrec₂.comp primrec_testBit hi hidx
  have hpol : Primrec (fun p : (CNF ℕ × ℕ) × (ℕ × Bool) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hlit : Primrec₂ evalLit :=
    (Primrec.beq.comp hbit hpol).of_eq fun p => rfl
  have hp : Primrec₂ (fun (a : (CNF ℕ × ℕ) × Clause ℕ) (l : ℕ × Bool) =>
      evalLit a.1 l) :=
    Primrec.comp hlit (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hclause : Primrec₂ (fun (p : CNF ℕ × ℕ) (c : Clause ℕ) => c.any (evalLit p)) :=
    Primrec.list_any Primrec.snd hp
  have hall : Primrec (fun p : CNF ℕ × ℕ => p.1.all fun c => c.any (evalLit p)) :=
    Primrec.list_all Primrec.fst hclause
  exact hall.of_eq fun p => by
    cases p
    simp [evalCNFBits_eq, evalLit]

/-- Bounded search: `φ` is satisfiable iff some `i < 2^(φ.vars.length)` satisfies it. -/
def satCheck (φ : CNF ℕ) : Bool :=
  (List.range (2 ^ φ.vars.length)).any (evalCNFBits φ)

lemma satCheck_eq_true_iff (φ : CNF ℕ) : satCheck φ = true ↔ φ.Satisfiable := by
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨i, _, hi⟩
    exact ⟨assignmentBits φ i, hi⟩
  · rintro ⟨σ, hσ⟩
    refine List.any_eq_true.mpr ?_
    let i := (φ.vars.map σ).foldr Nat.bit 0
    have hi_lt : i < 2 ^ φ.vars.length := by
      simpa [i, List.length_map] using foldr_bit_lt_two_pow (φ.vars.map σ)
    refine ⟨i, List.mem_range.mpr hi_lt, ?_⟩
    have hcongr : ∀ v ∈ φ.vars, assignmentBits φ i v = σ v := by
      intro v hv
      have hk : φ.vars.idxOf v < φ.vars.length := List.idxOf_lt_length_iff.2 hv
      have hbit := testBit_foldr_bit (bs := φ.vars.map σ) (k := φ.vars.idxOf v)
        (by simpa using hk)
      simp only [assignmentBits, i]
      rw [hbit, List.getElem_map, List.getElem_idxOf hk]
    exact (CNF.eval_congr hcongr).trans hσ

lemma primrec_satCheck : Primrec satCheck := by
  have hbound : Primrec (fun φ : CNF ℕ => 2 ^ φ.vars.length) :=
    primrec_pow.comp (Primrec.const 2) (Primrec.list_length.comp primrec_vars)
  exact (Primrec.list_any (Primrec.list_range.comp hbound) primrec_evalCNFBits).of_eq
    fun _ => rfl

/-- Characteristic function of `satBits`: the word is a genuine `encCNF` encoding
of a satisfiable formula. -/
def satCheckBits (w : List Bool) : Bool :=
  decide (isEncCNF w) && satCheck (decodeCNFWord w)

lemma satCheckBits_eq_true_iff (w : List Bool) : satCheckBits w = true ↔ satBits w := by
  simp [satCheckBits, satBits, satCheck_eq_true_iff, decodeCNFWord_eq, Bool.and_eq_true]

lemma primrec_satCheckBits : Primrec satCheckBits :=
  (Primrec.and.comp primrec_isEncCNF.decide
    (primrec_satCheck.comp primrec_decodeCNFWord)).of_eq
    fun _ => rfl

lemma primrec_satBits : PrimrecPred satBits :=
  primrec_satCheckBits.primrecPred.of_eq fun w => satCheckBits_eq_true_iff w

/-- Characteristic function of `SatNat`. -/
def satNatCheck (x : ℕ) : Bool :=
  Option.casesOn (decode (α := List Bool) x) false satCheckBits

lemma satNatCheck_eq_true_iff (x : ℕ) : satNatCheck x = true ↔ SatNat x := by
  cases h : decode (α := List Bool) x with
  | none => simp [satNatCheck, SatNat, h]
  | some w => simp [satNatCheck, SatNat, h, satCheckBits_eq_true_iff]

lemma primrec_satNatCheck : Primrec satNatCheck :=
  (Primrec.option_casesOn (Primrec.decode (α := List Bool)) (Primrec.const false)
    (show Primrec₂ (fun _ : ℕ => satCheckBits) from
      primrec_satCheckBits.comp Primrec.snd)).of_eq fun _ => rfl

lemma primrec_SatNat : PrimrecPred SatNat :=
  primrec_satNatCheck.primrecPred.of_eq fun x => satNatCheck_eq_true_iff x

end PCNPStep2
