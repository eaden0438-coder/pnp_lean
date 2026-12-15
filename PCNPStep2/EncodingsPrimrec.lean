/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Bits
import Cslib.Computability.Encoding.Basic
import Cslib.Computability.Encoding.Delimit
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Logics.Propositional.CNF
import PCNPStep2.MachineCodes

/-!
# Primitive-recursive encodings and the SAT predicate

`encCNF` is shown primitive recursive, as the first half of the witnesses
from which the ℒₒᵣ formula `Sat` is obtained. Decoder computability and
`SatNat` follow in the same file once `encCNF` is in place.
-/

open Encodable
open Cslib.Encoding
open Cslib.Complexity
open Cslib.Logic.PL
open Turing.MultiTapeTM
open scoped Nat

namespace PCNPStep2

/-! ### Arithmetic helpers -/

lemma primrec_pow : Primrec₂ (fun n k : ℕ => n ^ k) :=
  (Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.2) (g := fun _ => (1 : ℕ))
      (h := fun p ih => p.1 * ih.2)
      Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun p => by
      induction p.2 with
      | zero => rfl
      | succ k ih =>
        simp only [Nat.rec_add_one]
        rw [ih, Nat.pow_succ, Nat.mul_comm]

lemma primrec_bit : Primrec₂ Nat.bit :=
  (Primrec.cond Primrec.fst
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂.of_eq
    fun b n => by cases b <;> simp [Nat.bit]

/-! ### `Nat.bits` -/

/-- One LSB step of the little-endian binary expansion. -/
def bitsStep (s : ℕ × List Bool) : ℕ × List Bool :=
  if s.1 = 0 then s else (s.1 / 2, s.2 ++ [decide (s.1 % 2 = 1)])

lemma primrec_bitsStep : Primrec bitsStep :=
  (Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 0)) Primrec.id
    (Primrec.pair
      (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))
      (Primrec.list_concat.comp Primrec.snd
        (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
          (Primrec.const 1))))).of_eq
    fun s => by
      unfold bitsStep
      split_ifs with h0
      · simp [h0]
      · simp [h0, Bool.beq_eq_decide_eq]

lemma bits_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    Nat.bits n = decide (n % 2 = 1) :: Nat.bits (n / 2) := by
  have hcond : n.div2 = 0 → Nat.bodd n = true := by
    intro h0
    have hb := Nat.bit_bodd_div2 n
    rw [h0] at hb
    cases hbit : Nat.bodd n
    · rw [hbit, Nat.bit_false_zero] at hb
      exact (hn hb.symm).elim
    · rfl
  have hbits : Nat.bits n = Nat.bodd n :: Nat.bits n.div2 := by
    conv_lhs => rw [← Nat.bit_bodd_div2 n]
    exact Nat.bits_append_bit n.div2 (Nat.bodd n) hcond
  have hbit : Nat.bodd n = decide (n % 2 = 1) := by
    cases hb : Nat.bodd n <;> simp [Nat.mod_two_of_bodd, hb]
  rw [hbits, hbit, n.div2_val]

/-- After `fuel` LSB steps starting from `m` with accumulator `acc`. -/
lemma bitsStep_iterate (fuel m : ℕ) (acc : List Bool) (hm : m < 2 ^ fuel) :
    bitsStep^[fuel] (m, acc) = (0, acc ++ Nat.bits m) := by
  induction fuel generalizing m acc with
  | zero =>
    have : m = 0 := by
      have : m < 1 := by simpa using hm
      omega
    subst this
    simp [Nat.zero_bits]
  | succ fuel ih =>
    simp only [Function.iterate_succ_apply]
    by_cases hm0 : m = 0
    · subst hm0
      have stay : ∀ k acc, bitsStep^[k] (0, acc) = (0, acc) := by
        intro k acc
        induction k with
        | zero => rfl
        | succ k ih => simp [Function.iterate_succ_apply', ih, bitsStep]
      simp [bitsStep, stay, Nat.zero_bits]
    · have hs : bitsStep (m, acc) = (m / 2, acc ++ [decide (m % 2 = 1)]) := by
        simp [bitsStep, hm0]
      have hms : m / 2 < 2 ^ fuel := by
        have : m < 2 * 2 ^ fuel := by simpa [Nat.pow_succ, Nat.mul_comm] using hm
        exact Nat.div_lt_of_lt_mul this
      rw [hs, ih _ _ hms, bits_of_ne_zero hm0]
      simp [List.append_assoc]

/-- After `fuel` LSB steps, starting from `n`. -/
def bitsFuel (fuel n : ℕ) : List Bool :=
  (bitsStep^[fuel] (n, [])).2

lemma bitsFuel_spec (fuel n : ℕ) (h : n < 2 ^ fuel) : bitsFuel fuel n = Nat.bits n := by
  simp [bitsFuel, bitsStep_iterate fuel n [] h]

lemma lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)
    omega

lemma bitsFuel_self (n : ℕ) : bitsFuel n n = Nat.bits n :=
  bitsFuel_spec n n (lt_two_pow_self n)

lemma primrec_bitsFuel : Primrec₂ bitsFuel :=
  (Primrec.snd.comp
    (Primrec.nat_iterate Primrec.fst
      (Primrec.pair Primrec.snd (Primrec.const ([] : List Bool)))
      (primrec_bitsStep.comp Primrec.snd).to₂)).to₂.of_eq
    fun _ _ => rfl

lemma primrec_bits : Primrec Nat.bits :=
  (primrec_bitsFuel.comp Primrec.id Primrec.id).of_eq fun n => bitsFuel_self n

lemma primrec_encNat : Primrec (encNat : ℕ → List Bool) :=
  primrec_bits.of_eq fun _ => rfl

lemma primrec_encBool : Primrec (encBool : Bool → List Bool) :=
  (Primrec.list_cons.comp Primrec.id (Primrec.const [])).of_eq fun _ => rfl

/-! ### `delimit` and list/pair encodings -/

lemma primrec_delimit : Primrec (delimit : List Bool → List Bool) :=
  (Primrec.list_append.comp
    (Primrec.list_flatMap Primrec.id
      (Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂)
    (Primrec.const [false])).of_eq
    fun w => by simp [delimit]

lemma primrec_encList {α} [Primcodable α] {enc : α ↪ List Bool}
    (henc : Primrec (enc : α → List Bool)) :
    Primrec (encList enc : List α → List Bool) :=
  (Primrec.list_flatMap Primrec.id
    (primrec_delimit.comp (henc.comp Primrec.snd)).to₂).of_eq
    fun l => by simp [encList, Function.comp_def]

lemma primrec_encPair {α β} [Primcodable α] [Primcodable β]
    {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool}
    (h₁ : Primrec (enc₁ : α → List Bool)) (h₂ : Primrec (enc₂ : β → List Bool)) :
    Primrec (fun p : α × β => (encPair enc₁ enc₂ p : List Bool)) :=
  (Primrec.list_append.comp (primrec_delimit.comp (h₁.comp Primrec.fst))
    (h₂.comp Primrec.snd)).of_eq
    fun _ => rfl

lemma primrec_encCNF : Primrec (encCNF : CNF ℕ → List Bool) :=
  primrec_encList (primrec_encList (primrec_encPair primrec_encNat primrec_encBool))

end PCNPStep2
