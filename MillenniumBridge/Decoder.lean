/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import MillenniumBridge.Encodings
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.Nat.Bitwise

/-!
# Total polynomial-time decoder for `encWord`

This is the `encFin` / `encFintype` / `encWord` decoder already proved
for the official bridge (`PCNPBridge/EncodeSimNP.lean`), restated so
`MillenniumBridge` does not import `PCNP`. Empty alphabets are special-
cased: the only list is `[]`.
-/

open Cslib
open Cslib.Encoding hiding encBits encBits_apply
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Fixed-width prefixes and `encFin` decoding -/

/-- The integer whose least-significant `C` bits are those of `w`, missing
bits read as `false`. -/
def prefixVal (C : ℕ) (w : List Bool) : ℕ :=
  (List.range C).foldl
    (fun acc i => acc + if w.getD i false then 2 ^ i else 0) 0

theorem prefixVal_zero (w : List Bool) : prefixVal 0 w = 0 := by
  simp [prefixVal]

theorem prefixVal_succ (C : ℕ) (w : List Bool) :
    prefixVal (C + 1) w =
      prefixVal C w + if w.getD C false then 2 ^ C else 0 := by
  unfold prefixVal
  rw [List.range_succ, List.foldl_concat]

theorem prefixVal_lt (C : ℕ) (w : List Bool) : prefixVal C w < 2 ^ C := by
  induction C with
  | zero =>
      rw [prefixVal_zero]
      simp
  | succ C ih =>
      rw [prefixVal_succ]
      have hbit : (if w.getD C false then 2 ^ C else 0) ≤ 2 ^ C := by
        split_ifs <;> simp
      have hsum : prefixVal C w + (if w.getD C false then 2 ^ C else 0) <
          2 ^ C + 2 ^ C :=
        Nat.add_lt_add_of_lt_of_le ih hbit
      have hpow : 2 ^ C + 2 ^ C = 2 ^ (C + 1) := by
        rw [← two_mul, pow_succ']
      rw [hpow] at hsum
      exact hsum

private theorem testBit_div_mod (n i : ℕ) :
    n.testBit i = decide (n / 2 ^ i % 2 = 1) := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rfl

theorem testBit_add_two_pow_of_lt {n C j : ℕ} (hn : n < 2 ^ C) (hj : j < C) :
    (n + 2 ^ C).testBit j = n.testBit j := by
  have hdiv : (n + 2 ^ C) / 2 ^ j = n / 2 ^ j + 2 ^ (C - j) := by
    have hjC : j ≤ C := Nat.le_of_lt hj
    have hpow : 2 ^ C = 2 ^ j * 2 ^ (C - j) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hjC]
    rw [hpow, Nat.add_comm n, Nat.mul_add_div (Nat.two_pow_pos j)]
    ac_rfl
  have heven : 2 ^ (C - j) % 2 = 0 := by
    have hpos : 1 ≤ C - j := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hj)
    have ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    rw [hk, pow_succ, Nat.mul_mod, Nat.mul_comm]
    simp
  rw [testBit_div_mod, testBit_div_mod, hdiv, Nat.add_mod, heven, Nat.add_zero,
    Nat.mod_mod]

theorem testBit_add_two_pow_self {n C : ℕ} (hn : n < 2 ^ C) :
    (n + 2 ^ C).testBit C = true := by
  have hdiv : (n + 2 ^ C) / 2 ^ C = 1 := by
    have : n / 2 ^ C = 0 := Nat.div_eq_of_lt hn
    have hsplit : n + 2 ^ C = n + 1 * 2 ^ C := by ring
    rw [hsplit, Nat.add_mul_div_right n 1 (Nat.two_pow_pos C), this]
  rw [testBit_div_mod, hdiv]
  simp

theorem testBit_add_two_pow_of_gt {n C j : ℕ} (hn : n < 2 ^ C) (hj : C < j) :
    (n + 2 ^ C).testBit j = false := by
  have hsum : n + 2 ^ C < 2 ^ (C + 1) := by
    have hlt : n + 2 ^ C < 2 ^ C + 2 ^ C := Nat.add_lt_add_right hn _
    have heq : 2 ^ C + 2 ^ C = 2 ^ (C + 1) := by rw [← two_mul, pow_succ']
    rwa [heq] at hlt
  have hle : 2 ^ (C + 1) ≤ 2 ^ j :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hj)
  exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hsum hle)

theorem prefixVal_testBit (C i : ℕ) (w : List Bool) (hi : i < C) :
    (prefixVal C w).testBit i = w.getD i false := by
  induction C generalizing i with
  | zero =>
      exact (Nat.not_lt_zero i hi).elim
  | succ C ih =>
      rw [prefixVal_succ]
      have hsmall : prefixVal C w < 2 ^ C := prefixVal_lt C w
      by_cases hiC : i = C
      · rw [hiC]
        cases hbit : (w.getD C false)
        · simp
          exact Nat.testBit_eq_false_of_lt hsmall
        · simp
          exact testBit_add_two_pow_self hsmall
      · have hi' : i < C := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hiC
        cases hbit : (w.getD C false)
        · simp
          exact ih i hi'
        · simp
          exact (testBit_add_two_pow_of_lt hsmall hi').trans (ih i hi')

/-- The `C`-bit prefix of `w` as an element of `Fin (2 ^ C)`. -/
def prefixToFin (C : ℕ) (w : List Bool) : Fin (2 ^ C) :=
  ⟨prefixVal C w, prefixVal_lt C w⟩

theorem clog_two_pow (C : ℕ) : Nat.clog 2 (2 ^ C) = C :=
  Nat.clog_pow 2 C (by decide)

theorem length_encFin_two_pow (C : ℕ) (a : Fin (2 ^ C)) :
    (encFin (2 ^ C) a).length = C := by
  rw [length_encFin, clog_two_pow]

theorem encFin_prefixToFin (C : ℕ) (w : List Bool) :
    encFin (2 ^ C) (prefixToFin C w) =
      (List.range C).map (fun i => w.getD i false) := by
  apply List.ext_getElem
  · rw [length_encFin_two_pow, List.length_map, List.length_range]
  · intro i hiC hiR
    have hi : i < C := by
      simpa [length_encFin_two_pow] using hiC
    have hget := getElem_encFin (2 ^ C) (prefixToFin C w) i (by
      simpa [length_encFin_two_pow] using hiC)
    rw [hget]
    change (prefixVal C w).testBit i = _
    rw [prefixVal_testBit C i w hi, List.getElem_map, List.getElem_range]

theorem padBits_eq_range (C : ℕ) (w : List Bool) :
    (List.range C).map (fun i => w.getD i false) =
      List.take C w ++ List.replicate (C - w.length) false := by
  apply List.ext_getElem
  · simp [List.length_map, List.length_range, List.length_append, List.length_take,
      List.length_replicate]
    omega
  · intro i hi1 hi2
    have hiC : i < C := by
      simpa [List.length_map, List.length_range] using hi1
    rw [List.getElem_map, List.getElem_range]
    by_cases hlen : i < w.length
    · have hiTake : i < (List.take C w).length := by
        simp [List.length_take]
        omega
      rw [List.getElem_append_left hiTake, List.getElem_take]
      change w[i]?.getD false = w[i]
      rw [List.getElem?_eq_getElem hlen, Option.getD_some]
    · have hge : w.length ≤ i := Nat.le_of_not_gt hlen
      have hiRight : (List.take C w).length ≤ i := by
        simp [List.length_take]
        omega
      have hiRep : i - (List.take C w).length <
          (List.replicate (C - w.length) false).length := by
        simp [List.length_take, List.length_replicate] at hi2 ⊢
        omega
      rw [List.getElem_append_right hiRight, List.getElem_replicate]
      simp [List.getD, hlen]

theorem padBits_polyTime (C : ℕ) :
    ComputableInPolyTime
      (fun w : List Bool => (List.range C).map (fun i => w.getD i false))
      encBits encBits := by
  have hlist : ComputableInPolyTime
      (fun w : List Bool => (List.range C).map (fun i => w.getD i false))
      encBits (encList encBool) :=
    mapConst (List.range C) fun i _ =>
      bitsGetDWithInput (list := fun w : List Bool => w) (index := fun _ => i)
        id' (const i) false
  exact (bits_encList_polyTime encBool).2.comp hlist

theorem prefixToFin_polyTime (C : ℕ) :
    ComputableInPolyTime (prefixToFin C) encBits (encFin (2 ^ C)) :=
  (padBits_polyTime C).of_enc_eq fun w =>
    (encFin_prefixToFin C w).trans (Turing.MultiTapeTM.encBits_apply _).symm

/-- Clamp a `C`-bit prefix into `Fin n`, using `0` when the prefix is out of
range. Requires `0 < n`. -/
def decodeEncFin (n : ℕ) (hn : 0 < n) (w : List Bool) : Fin n :=
  let f := prefixToFin (Nat.clog 2 n) w
  if h : f.val < n then ⟨f.val, h⟩ else ⟨0, hn⟩

theorem decodeEncFin_enc (n : ℕ) (hn : 0 < n) (a : Fin n) :
    decodeEncFin n hn (encFin n a) = a := by
  unfold decodeEncFin
  set C := Nat.clog 2 n
  have hbound : a.val < 2 ^ C :=
    Nat.lt_of_lt_of_le a.isLt (Nat.le_pow_clog (by decide : 1 < 2) n)
  have hbits : ∀ i, i < C →
      (encFin n a).getD i false = a.val.testBit i := by
    intro i hi
    have hlen : (encFin n a).length = C := length_encFin n a
    have hlt : i < (encFin n a).length := by simpa [hlen] using hi
    change (encFin n a)[i]?.getD false = a.val.testBit i
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, getElem_encFin]

  have hval : prefixVal C (encFin n a) = a.val := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < C
    · rw [prefixVal_testBit C i _ hi, hbits i hi]
    · have hge : C ≤ i := Nat.le_of_not_gt hi
      have hfalse : a.val.testBit i = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hbound
          (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      have hpref : (prefixVal C (encFin n a)).testBit i = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (prefixVal_lt C _)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      rw [hpref, hfalse]
  have : (prefixToFin C (encFin n a)).val = a.val := hval
  have hlt : (prefixToFin C (encFin n a)).val < n := by
    rw [this]
    exact a.isLt
  simp [hlt, Fin.ext_iff, this]

theorem decodeEncFin_polyTime (n : ℕ) (hn : 0 < n) :
    ComputableInPolyTime (decodeEncFin n hn) encBits (encFin n) := by
  have hpref := prefixToFin_polyTime (Nat.clog 2 n)
  have hclamp : ComputableInPolyTime
      (fun f : Fin (2 ^ Nat.clog 2 n) =>
        if h : f.val < n then (⟨f.val, h⟩ : Fin n) else ⟨0, hn⟩)
      (encFin (2 ^ Nat.clog 2 n)) (encFin n) :=
    of_finite _
  exact (hclamp.comp hpref).of_enc_eq fun w => by
    unfold decodeEncFin
    rfl

/-- A total polynomial-time decoder for `encFin n`, `n > 0`. -/
noncomputable def decoderEncFin (n : ℕ) (hn : 0 < n) : Decoder (encFin n) where
  decode := decodeEncFin n hn
  decode_enc := decodeEncFin_enc n hn
  computable :=
    let ⟨d, e, h⟩ := (decodeEncFin_polyTime n hn).exists_degree
    ⟨d, e, h⟩

/-- A total polynomial-time decoder for `encFintype`, on a nonempty finite type. -/
noncomputable def decoderEncFintype (α : Type) [Fintype α] [Nonempty α] :
    Decoder (encFintype α) :=
  (decoderEncFin (Fintype.card α)
    Fintype.card_pos).mapEquiv (Fintype.equivFin α)

/-- A total polynomial-time decoder for `encWord`. On an empty alphabet the
only list is `[]`. -/
noncomputable def decoderEncWord (α : Type) [Fintype α] :
    Decoder (encWord α) :=
  @dite _ (Nonempty α) (Classical.propDecidable _)
    (fun h =>
      letI := h
      Decoder.list (decoderEncFintype α))
    (fun h =>
      { decode := fun _ => []
        decode_enc := by
          intro l
          have : IsEmpty α := not_nonempty_iff.mp h
          cases l with
          | nil => rfl
          | cons a _ => exact isEmptyElim a
        computable :=
          let ⟨d, e, hf⟩ := (const (encIn := encBits) (encOut := encWord α)
            ([] : List α)).exists_degree
          ⟨d, e, hf⟩ })
