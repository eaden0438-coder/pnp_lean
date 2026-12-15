/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.EncodeSimP
import PCNPBridge.Classes
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Official `NP` and frontier `NP` under `encWord`

The official Cook class uses a polynomial-time checking relation `R` on
`w#y` and a length bound `|y| ≤ |w|^k`. Frontier `NP` uses a
`ComputableInPolyTime` Boolean verifier on exact-length bit certificates
of length `p.eval |encWord w|`.

Both membership directions are proved here. Certificate lengths are not
identified silently: a short official `y` is encoded by `encWord` and
then framed and padded to the exact frontier budget; a frontier
exact-length bit-string is recovered as an official word over `Bool`
when `|w| ≥ 2`, while the finitely many words of length at most `1` are
decided by a lookup, because `|w|^k ∈ {0, 1}` in those cases and cannot
host an arbitrary `p.eval` bit-string.
-/

namespace Env

open Cslib
open Cslib.Encoding hiding encBits encBits_apply
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {σ : Type} [DecidableEq σ] [Fintype σ]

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

/-! ### `checkWord` in polynomial time -/

theorem checkWord_polyTime {σ₁ : Type} [Fintype σ₁] :
    ComputableInPolyTime
      (fun p : List σ × List σ₁ => checkWord p.1 p.2)
      (encPair (encWord σ) (encWord σ₁))
      (encWord (CheckAlpha σ σ₁)) := by
  have hinl : ComputableInPolyTime
      (CheckAlpha.inl (σ₁ := σ₁) : σ → CheckAlpha σ σ₁)
      (encFintype σ) (encFintype (CheckAlpha σ σ₁)) :=
    of_finite _
  have hinr : ComputableInPolyTime
      (CheckAlpha.inr (σ := σ) : σ₁ → CheckAlpha σ σ₁)
      (encFintype σ₁) (encFintype (CheckAlpha σ σ₁)) :=
    of_finite _
  have hmapl : ComputableInPolyTime
      (fun p : List σ × List σ₁ => p.1.map CheckAlpha.inl)
      (encPair (encWord σ) (encWord σ₁))
      (encWord (CheckAlpha σ σ₁)) :=
    (map hinl).comp (fst (encWord σ) (encWord σ₁))
  have hmapr : ComputableInPolyTime
      (fun p : List σ × List σ₁ => p.2.map CheckAlpha.inr)
      (encPair (encWord σ) (encWord σ₁))
      (encWord (CheckAlpha σ σ₁)) :=
    (map hinr).comp (snd (encWord σ) (encWord σ₁))
  have hsep : ComputableInPolyTime
      (fun _ : List σ × List σ₁ => [CheckAlpha.sep (σ := σ) (σ₁ := σ₁)])
      (encPair (encWord σ) (encWord σ₁))
      (encWord (CheckAlpha σ σ₁)) :=
    const _
  have hleft : ComputableInPolyTime
      (fun p : List σ × List σ₁ =>
        p.1.map CheckAlpha.inl ++ [CheckAlpha.sep])
      (encPair (encWord σ) (encWord σ₁))
      (encWord (CheckAlpha σ σ₁)) :=
    (listAppend (encFintype (CheckAlpha σ σ₁))).comp (hmapl.prod hsep)
  have h := (listAppend (encFintype (CheckAlpha σ σ₁))).comp (hleft.prod hmapr)
  exact h.of_enc_eq fun p => by
    simp [checkWord, encWord_apply]

/-! ### Official `NP` → frontier `NP` -/

/-- The Boolean check of a Cook relation together with the official length
bound. -/
def officialCheck {σ₁ : Type} [Fintype σ₁] (k : ℕ)
    (f : List (CheckAlpha σ σ₁) → Bool)
    (p : List σ × List σ₁) : Bool :=
  decide (p.2.length ≤ p.1.length ^ k) && f (checkWord p.1 p.2)

theorem officialCheck_polyTime {σ₁ : Type} [Fintype σ₁] (k : ℕ)
    {f : List (CheckAlpha σ σ₁) → Bool}
    (hf : ComputableInPolyTime f (encWord (CheckAlpha σ σ₁)) encBool) :
    ComputableInPolyTime (officialCheck (σ := σ) (σ₁ := σ₁) k f)
      (encPair (encWord σ) (encWord σ₁)) encBool := by
  have hw : ComputableInPolyTime
      (fun p : List σ × List σ₁ => p.1.length)
      (encPair (encWord σ) (encWord σ₁)) encUnary :=
    (length_list (encFintype σ)).comp (fst (encWord σ) (encWord σ₁))
  have hy : ComputableInPolyTime
      (fun p : List σ × List σ₁ => p.2.length)
      (encPair (encWord σ) (encWord σ₁)) encUnary :=
    (length_list (encFintype σ₁)).comp (snd (encWord σ) (encWord σ₁))
  have hpow : ComputableInPolyTime
      (fun p : List σ × List σ₁ => p.1.length ^ k)
      (encPair (encWord σ) (encWord σ₁)) encUnary :=
    (unary_pow k).comp hw
  have hlen := unary_le' hy hpow
  have hf' : ComputableInPolyTime
      (fun p : List σ × List σ₁ => f (checkWord p.1 p.2))
      (encPair (encWord σ) (encWord σ₁)) encBool :=
    hf.comp checkWord_polyTime
  exact bool_and' hlen hf'

theorem mem_cslibNP_of_mem_NP {L : Language σ} (hL : L ∈ NP σ) :
    L ∈ Cslib.Complexity.NP (encWord σ) := by
  obtain ⟨k, σ₁, _hdec, _hfin, R, hRpoly, hrel⟩ := hL
  let : DecidableEq σ₁ := _hdec
  let : Fintype σ₁ := _hfin
  obtain ⟨f, hf, hdec⟩ := mem_cslibP_of_mem_P hRpoly
  have hcheck := officialCheck_polyTime (σ := σ) (σ₁ := σ₁) k hf
  have hiff : ∀ w y,
      officialCheck (σ := σ) (σ₁ := σ₁) k f (w, y) = true ↔
        y.length ≤ w.length ^ k ∧ R w y := by
    intro w y
    constructor
    · intro hyes
      have hand : decide (y.length ≤ w.length ^ k) = true ∧
          f (checkWord w y) = true := by
        simpa [officialCheck] using hyes
      have hlen : y.length ≤ w.length ^ k := decide_eq_true_eq.mp hand.1
      have hmem : checkWord w y ∈ checkingLanguage R := (hdec _).mpr hand.2
      obtain ⟨w', y', heq, hR⟩ := hmem
      obtain ⟨rfl, rfl⟩ := checkWord_injective heq
      exact ⟨hlen, hR⟩
    · intro ⟨hlen, hR⟩
      have hmem : checkWord w y ∈ checkingLanguage R := ⟨w, y, rfl, hR⟩
      have hftrue : f (checkWord w y) = true := (hdec _).mp hmem
      simp [officialCheck, hlen, hftrue]
  refine mem_NP_of_check (p := cookCertPoly σ₁ k) (decoderEncWord σ₁) hcheck ?_ ?_
  · intro w y hyes
    have ⟨hlen, hR⟩ := (hiff w y).mp hyes
    exact (hrel w).mpr ⟨y, hlen, hR⟩
  · intro w hw
    obtain ⟨y, hlen, hR⟩ := (hrel w).mp hw
    refine ⟨y, (hiff w y).mpr ⟨hlen, hR⟩, encWord_cert_length_le w y hlen⟩


/-! ### Frontier `NP` → official `NP` -/

/-- A polynomial in `n * W` is dominated by a monomial `n ^ k` for all `n ≥ 2`. -/
theorem exists_pow_ge_polynomial_eval (p : Polynomial ℕ) (W : ℕ) :
    ∃ k, ∀ n, 2 ≤ n → p.eval (n * W) ≤ n ^ k := by
  let d := p.natDegree
  let C := ∑ i ∈ Finset.range (d + 1), p.coeff i
  let B := C * (max W 1) ^ d
  refine ⟨d + B, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hn
  have hmax : max (n * W) 1 ≤ n * max W 1 := by
    cases Nat.le_total 1 (n * W) with
    | inl h =>
        rw [Nat.max_eq_left h]
        exact Nat.mul_le_mul_left n (Nat.le_max_left _ _)
    | inr h =>
        rw [Nat.max_eq_right h]
        have hW : 1 ≤ max W 1 := Nat.le_max_right _ _
        exact Nat.le_trans hn1 (Nat.le_mul_of_pos_right n (Nat.succ_le.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hW)))
  have heval : p.eval (n * W) ≤ C * (max (n * W) 1) ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        p.coeff i * (n * W) ^ i ≤ p.coeff i * (max (n * W) 1) ^ d := by
      intro i hi
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hbase : n * W ≤ max (n * W) 1 := Nat.le_max_left _ _
      have hpos : 1 ≤ max (n * W) 1 := Nat.le_max_right _ _
      exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hbase i).trans (Nat.pow_le_pow_right hpos hi'))
    exact (Finset.sum_le_sum hterm).trans (le_of_eq (by simp [C, Finset.sum_mul]))
  have hB : C * (max (n * W) 1) ^ d ≤ B * n ^ d := by
    have : (max (n * W) 1) ^ d ≤ (n * max W 1) ^ d :=
      Nat.pow_le_pow_left hmax d
    have hmul : C * (n * max W 1) ^ d = B * n ^ d := by
      simp [B, Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm]
    exact (Nat.mul_le_mul_left C this).trans (le_of_eq hmul)
  have hfin : B * n ^ d ≤ n ^ (d + B) := by
    have hpowB : B ≤ n ^ B :=
      (two_pow_ge_self B).trans (Nat.pow_le_pow_left hn B)
    calc
      B * n ^ d ≤ n ^ B * n ^ d := Nat.mul_le_mul_right _ hpowB
      _ = n ^ (B + d) := (Nat.pow_add n B d).symm
      _ = n ^ (d + B) := by rw [Nat.add_comm]
  exact heval.trans (hB.trans hfin)

/-- Every bit-string of length `n`, enumerated as the `n`-bit prefixes of `0, …, 2^n - 1`. -/
def allBitStrings (n : ℕ) : List (List Bool) :=
  (List.range (2 ^ n)).map fun i => (List.range n).map fun j => i.testBit j

theorem mem_allBitStrings {n : ℕ} {y : List Bool} :
    y ∈ allBitStrings n ↔ y.length = n := by
  constructor
  · intro hy
    rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
    simp [List.length_map, List.length_range]
  · intro hlen
    refine List.mem_map.mpr ⟨prefixVal n y, ?_, ?_⟩
    · exact List.mem_range.mpr (prefixVal_lt n y)
    · apply List.ext_getElem
      · simp [hlen, List.length_map, List.length_range]
      · intro j hj1 hj2
        have hjn : j < n := by
          simpa [List.length_map, List.length_range] using hj1
        have hjl : j < y.length := by simpa [hlen] using hjn
        rw [List.getElem_map, List.getElem_range, prefixVal_testBit n j y hjn]
        change y[j]?.getD false = y[j]
        rw [List.getElem?_eq_getElem hjl, Option.getD_some]

/-- Exhaustive search for a frontier certificate of the exact official length, used only
on the finitely many words of length at most `1`. -/
noncomputable def shortMem (V : List σ × List Bool → Bool) (p : Polynomial ℕ) (w : List σ) : Bool :=
  (allBitStrings (p.eval (encWord σ w).length)).any fun y => V (w, y)

theorem shortMem_eq_true_iff (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (w : List σ) :
    shortMem V p w = true ↔
      ∃ y, y.length = p.eval (encWord σ w).length ∧ V (w, y) = true := by
  simp [shortMem, List.any_eq_true, mem_allBitStrings]

/-- Head-based lookup, definitionally equal to `shortMem` on words of length at most 1,
and computable without a default element of `σ`. -/
noncomputable def shortLookup (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (w : List σ) : Bool :=
  w.head?.elim (shortMem V p []) (fun a => shortMem V p [a])

theorem shortLookup_of_length_le_one (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (w : List σ) (h : w.length ≤ 1) :
    shortLookup V p w = shortMem V p w := by
  cases w with
  | nil => rfl
  | cons a rest =>
      simp at h
      subst h
      rfl

noncomputable def officialRelBool (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (w : List σ) (y : List Bool) : Bool :=
  if decide (w.length ≤ 1) then
    shortLookup V p w && y.isEmpty
  else
    decide (y.length = p.eval (encWord σ w).length) && V (w, y)

noncomputable def officialRel (V : List σ × List Bool → Bool) (p : Polynomial ℕ) :
    List σ → List Bool → Prop :=
  fun w y => officialRelBool V p w y = true

theorem officialRel_iff (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (w : List σ) (y : List Bool) :
    officialRel V p w y ↔
      if w.length ≤ 1 then shortMem V p w = true ∧ y = []
      else y.length = p.eval (encWord σ w).length ∧ V (w, y) = true := by
  unfold officialRel officialRelBool
  by_cases hlen : w.length ≤ 1
  · simp [hlen, decide_eq_true hlen, List.isEmpty_iff,
      shortLookup_of_length_le_one V p w hlen]
  · simp [hlen, decide_eq_false hlen]


/-! ### Parsing `w#y` and the official checking language -/

def CheckAlpha.isInl {σ' σ₁ : Type} : CheckAlpha σ' σ₁ → Bool
  | .inl _ => true
  | _ => false

def CheckAlpha.isInr {σ' σ₁ : Type} : CheckAlpha σ' σ₁ → Bool
  | .inr _ => true
  | _ => false

def unsInlList {σ' σ₁ : Type} : CheckAlpha σ' σ₁ → List σ'
  | .inl x => [x]
  | _ => []

def unsInrList {σ' σ₁ : Type} : CheckAlpha σ' σ₁ → List σ₁
  | .inr y => [y]
  | _ => []

def notSep {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)] (x : CheckAlpha σ' σ₁) : Bool :=
  decide (x ≠ CheckAlpha.sep)

def isSep {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)] (x : CheckAlpha σ' σ₁) : Bool :=
  decide (x = CheckAlpha.sep)

def parseW {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)]
    (z : List (CheckAlpha σ' σ₁)) : List σ' :=
  (z.takeWhile notSep).flatMap unsInlList

def parseY {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)]
    (z : List (CheckAlpha σ' σ₁)) : List σ₁ :=
  (z.drop ((z.takeWhile notSep).length + 1)).flatMap unsInrList

def isCheckWordForm {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)]
    (z : List (CheckAlpha σ' σ₁)) : Bool :=
  z.any isSep &&
    (z.takeWhile notSep).all CheckAlpha.isInl &&
    (z.drop ((z.takeWhile notSep).length + 1)).all CheckAlpha.isInr

theorem flatMap_unsInl_of_all_isInl {σ' σ₁ : Type} (left : List (CheckAlpha σ' σ₁))
    (h : left.all CheckAlpha.isInl = true) :
    left = (left.flatMap unsInlList).map CheckAlpha.inl := by
  induction left with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | inl a =>
          have hxs : xs.all CheckAlpha.isInl = true := by
            simpa [List.all_cons, CheckAlpha.isInl] using h
          simp [unsInlList]
          exact ih hxs
      | inr _ =>
          simp [List.all_cons, CheckAlpha.isInl] at h
      | sep =>
          simp [List.all_cons, CheckAlpha.isInl] at h

theorem flatMap_unsInr_of_all_isInr {σ' σ₁ : Type} (right : List (CheckAlpha σ' σ₁))
    (h : right.all CheckAlpha.isInr = true) :
    right = (right.flatMap unsInrList).map CheckAlpha.inr := by
  induction right with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | inl _ =>
          simp [List.all_cons, CheckAlpha.isInr] at h
      | inr b =>
          have hxs : xs.all CheckAlpha.isInr = true := by
            simpa [List.all_cons, CheckAlpha.isInr] using h
          simp [unsInrList]
          exact ih hxs
      | sep =>
          simp [List.all_cons, CheckAlpha.isInr] at h

theorem notSep_eq_not_isSep {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)]
    (x : CheckAlpha σ' σ₁) : notSep x = !isSep x := by
  by_cases hx : x = CheckAlpha.sep
  · simp [notSep, isSep, hx]
  · simp [notSep, isSep, hx]

theorem eq_takeWhile_notSep_append_sep {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)]
    {z : List (CheckAlpha σ' σ₁)} (h : z.any isSep = true) :
    z = z.takeWhile notSep ++ CheckAlpha.sep ::
      z.drop ((z.takeWhile notSep).length + 1) := by
  have hex : ∃ x ∈ z, isSep x = true := List.any_eq_true.mp h
  have hfind : z.findIdx isSep < z.length := List.findIdx_lt_length_of_exists hex
  have htake : z.takeWhile notSep = z.take (z.findIdx isSep) := by
    have hpred : (fun x : CheckAlpha σ' σ₁ => !notSep x) = isSep := by
      funext x
      rw [notSep_eq_not_isSep (σ' := σ') (σ₁ := σ₁) x, Bool.not_not]
    rw [List.takeWhile_eq_take_findIdx_not, hpred]
  have hlen_take : (z.take (z.findIdx isSep)).length = z.findIdx isSep := by
    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hfind)]
  have hget : z[z.findIdx isSep]'(hfind) = CheckAlpha.sep := by
    have hx := List.findIdx_getElem (w := hfind) (p := isSep)
    simpa [isSep] using hx
  calc
    z = z.take (z.findIdx isSep) ++ z.drop (z.findIdx isSep) :=
      (List.take_append_drop _ _).symm
    _ = z.take (z.findIdx isSep) ++
          z[z.findIdx isSep]'(hfind) :: z.drop (z.findIdx isSep + 1) := by
        rw [List.drop_eq_getElem_cons hfind]
    _ = z.takeWhile notSep ++ CheckAlpha.sep ::
          z.drop ((z.takeWhile notSep).length + 1) := by
        simp [htake, hget, hlen_take]

theorem checkWord_takeWhile_notSep {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)]
    (w : List σ') (y : List σ₁) :
    (checkWord w y).takeWhile notSep = w.map CheckAlpha.inl := by
  have hpred : notSep = fun x : CheckAlpha σ' σ₁ => !decide (x = CheckAlpha.sep) := by
    funext x
    rw [notSep_eq_not_isSep (σ' := σ') (σ₁ := σ₁) x]
    simp [isSep]
  rw [hpred]
  exact checkWord_takeWhile_sep (σ₁ := σ₁) w y

theorem isCheckWordForm_eq_true_iff {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)]
    (z : List (CheckAlpha σ' σ₁)) :
    isCheckWordForm z = true ↔ ∃ w y, z = checkWord w y := by
  constructor
  · intro h
    simp only [isCheckWordForm, Bool.and_eq_true] at h
    obtain ⟨⟨hsep, hl⟩, hr⟩ := h
    have hsplit := eq_takeWhile_notSep_append_sep hsep
    have hw := flatMap_unsInl_of_all_isInl _ hl
    have hy := flatMap_unsInr_of_all_isInr _ hr
    refine ⟨parseW z, parseY z, ?_⟩
    have hcheck : checkWord (parseW z) (parseY z) =
        z.takeWhile notSep ++ CheckAlpha.sep ::
          z.drop ((z.takeWhile notSep).length + 1) := by
      unfold parseW parseY checkWord
      rw [← hw, ← hy]
      simp [List.append_assoc]
    exact hsplit.trans hcheck.symm
  · intro ⟨w, y, hz⟩
    subst hz
    have htake := checkWord_takeWhile_notSep (σ₁ := σ₁) w y
    have hdrop := checkWord_drop_sep (σ₁ := σ₁) w y
    have hseplen : ((checkWord (σ₁ := σ₁) w y).takeWhile notSep).length = w.length := by
      simp [htake]
    have hsep : (checkWord (σ₁ := σ₁) w y).any isSep = true := by
      refine List.any_eq_true.mpr ⟨CheckAlpha.sep, ?_, by simp [isSep]⟩
      simp [checkWord, List.mem_append]
    have hl : ((checkWord (σ₁ := σ₁) w y).takeWhile notSep).all CheckAlpha.isInl = true := by
      rw [htake, List.all_eq_true]
      intro x hx
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rfl
    have hr : ((checkWord (σ₁ := σ₁) w y).drop
        (((checkWord (σ₁ := σ₁) w y).takeWhile notSep).length + 1)).all
          CheckAlpha.isInr = true := by
      rw [hseplen, hdrop, List.all_eq_true]
      intro x hx
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rfl
    simp [isCheckWordForm, hsep, hl, hr]

theorem flatMap_unsInl_map {σ' σ₁ : Type} (w : List σ') :
    (w.map (CheckAlpha.inl : σ' → CheckAlpha σ' σ₁)).flatMap unsInlList = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [unsInlList, ih]

theorem flatMap_unsInr_map {σ' σ₁ : Type} (y : List σ₁) :
    (y.map (CheckAlpha.inr : σ₁ → CheckAlpha σ' σ₁)).flatMap unsInrList = y := by
  induction y with
  | nil => rfl
  | cons a y ih => simp [unsInrList, ih]

theorem parse_checkWord {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)]
    (w : List σ') (y : List σ₁) :
    parseW (checkWord w y) = w ∧ parseY (checkWord w y) = y := by
  have htake := checkWord_takeWhile_notSep (σ₁ := σ₁) w y
  have hdrop := checkWord_drop_sep (σ₁ := σ₁) w y
  have hlen : ((checkWord (σ₁ := σ₁) w y).takeWhile notSep).length = w.length := by
    simp [htake]
  constructor
  · rw [parseW, htake, flatMap_unsInl_map]
  · rw [parseY, hlen, hdrop, flatMap_unsInr_map]

noncomputable def checkFormAndRel (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (z : List (CheckAlpha σ Bool)) : Bool :=
  isCheckWordForm z && officialRelBool V p (parseW z) (parseY z)

theorem checkFormAndRel_eq_true_iff (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (z : List (CheckAlpha σ Bool)) :
    checkFormAndRel V p z = true ↔ z ∈ checkingLanguage (officialRel V p) := by
  constructor
  · intro h
    simp only [checkFormAndRel, Bool.and_eq_true] at h
    obtain ⟨hform, hrel⟩ := h
    obtain ⟨w, y, hz⟩ := (isCheckWordForm_eq_true_iff z).mp hform
    refine ⟨w, y, hz, ?_⟩
    have hp := parse_checkWord (σ₁ := Bool) w y
    rw [hz] at hrel
    simpa [officialRel, hp] using hrel
  · intro ⟨w, y, hz, hrel⟩
    have hform := (isCheckWordForm_eq_true_iff z).mpr ⟨w, y, hz⟩
    have hp := parse_checkWord (σ₁ := Bool) w y
    simp [checkFormAndRel, hform, officialRel] at hrel ⊢
    subst hz
    simpa [hp] using hrel



theorem officialRelBool_polyTime {V : List σ × List Bool → Bool} {p : Polynomial ℕ}
    (hV : ComputableInPolyTime V (encPair (encWord σ) encBits) encBool) :
    ComputableInPolyTime (fun q : List σ × List Bool => officialRelBool V p q.1 q.2)
      (encPair (encWord σ) (encWord Bool)) encBool := by
  have hwLen : ComputableInPolyTime
      (fun q : List σ × List Bool => q.1.length)
      (encPair (encWord σ) (encWord Bool)) encUnary :=
    (length_list (encFintype σ)).comp (fst (encWord σ) (encWord Bool))
  have hyLen : ComputableInPolyTime
      (fun q : List σ × List Bool => q.2.length)
      (encPair (encWord σ) (encWord Bool)) encUnary :=
    (length_list (encFintype Bool)).comp (snd (encWord σ) (encWord Bool))
  have hle1 := unary_le' hwLen (const 1)
  have hfst : ComputableInPolyTime
      (fun q : List σ × List Bool => q.1)
      (encPair (encWord σ) (encWord Bool)) (encList (encFintype σ)) :=
    (of_eq (encOut := encList (encFintype σ)) fun _ => rfl).comp
      (fst (encWord σ) (encWord Bool))
  have hhead := (head? (encFintype σ)).comp hfst
  have hnil : ComputableInPolyTime
      (fun _ : List σ × List Bool => shortMem V p [])
      (encPair (encWord σ) (encWord Bool)) encBool :=
    const _
  have hsing : ComputableInPolyTime (fun a : σ => shortMem V p [a])
      (encFintype σ) encBool :=
    of_finite _
  have hbody : ComputableInPolyTime
      (fun q : (List σ × List Bool) × σ => shortMem V p [q.2])
      (encPair (encPair (encWord σ) (encWord Bool)) (encFintype σ)) encBool :=
    hsing.comp (snd (encPair (encWord σ) (encWord Bool)) (encFintype σ))
  have hshort :=
    optionElimWithInput (body := fun _ a => shortMem V p [a]) hhead hnil hbody
  have hyEmpty : ComputableInPolyTime
      (fun q : List σ × List Bool => q.2.isEmpty)
      (encPair (encWord σ) (encWord Bool)) encBool :=
    (listIsEmpty' (encFintype Bool)).comp (snd (encWord σ) (encWord Bool))
  have hthen := bool_and' hshort hyEmpty
  have hencLen : ComputableInPolyTime
      (fun q : List σ × List Bool => (encWord σ q.1).length)
      (encPair (encWord σ) (encWord Bool)) encUnary :=
    (encoding_length (encWord σ)).comp (fst (encWord σ) (encWord Bool))
  have hN := (unary_eval p).comp hencLen
  have heq := decide_eq' hyLen hN
  have hyRaw : ComputableInPolyTime
      (fun q : List σ × List Bool => q.2)
      (encPair (encWord σ) (encWord Bool)) encBits :=
    (bits_encList_polyTime (encFintype Bool)).2.comp (snd (encWord σ) (encWord Bool))
  have hpair : ComputableInPolyTime
      (fun q : List σ × List Bool => (q.1, q.2))
      (encPair (encWord σ) (encWord Bool)) (encPair (encWord σ) encBits) :=
    (fst (encWord σ) (encWord Bool)).prod hyRaw
  have hV' := hV.comp hpair
  have helse := bool_and' heq hV'
  exact (ComputableInPolyTime.ite (encC := encBool) hle1 hthen helse).of_enc_eq
    fun q => by
      simp [officialRelBool, shortLookup, Function.comp_def]

theorem checkFormAndRel_polyTime {V : List σ × List Bool → Bool} {p : Polynomial ℕ}
    (hV : ComputableInPolyTime V (encPair (encWord σ) encBits) encBool) :
    ComputableInPolyTime (checkFormAndRel V p)
      (encWord (CheckAlpha σ Bool)) encBool := by
  let α := CheckAlpha σ Bool
  have hid : ComputableInPolyTime (fun z : List α => z)
      (encWord α) (encList (encFintype α)) :=
    of_eq fun _ => rfl
  have hsepPred : ComputableInPolyTime
      (fun q : List α × α => isSep q.2)
      (encPair (encWord α) (encFintype α)) encBool :=
    (of_finite (fun x : α => isSep x)).comp (snd (encWord α) (encFintype α))
  have hhasSep := anyWithInput (test := fun _ x => isSep x) hid hsepPred
  have hnotSepPred : ComputableInPolyTime
      (fun q : List α × α => notSep q.2)
      (encPair (encWord α) (encFintype α)) encBool :=
    (of_finite (fun x : α => notSep x)).comp (snd (encWord α) (encFintype α))
  have hleft := takeWhileWithInput (pred := fun _ x => notSep x) hid hnotSepPred
  have hisInlPred : ComputableInPolyTime
      (fun q : List α × α => CheckAlpha.isInl q.2)
      (encPair (encWord α) (encFintype α)) encBool :=
    (of_finite (fun x : α => CheckAlpha.isInl x)).comp
      (snd (encWord α) (encFintype α))
  have hleftAll := allWithInput (test := fun _ x => CheckAlpha.isInl x) hleft hisInlPred
  have hleftLen := (length_list (encFintype α)).comp hleft
  have hleftLenSucc := unary_add' hleftLen (const 1)
  have hright := listDropWithInput hid hleftLenSucc
  have hisInrPred : ComputableInPolyTime
      (fun q : List α × α => CheckAlpha.isInr q.2)
      (encPair (encWord α) (encFintype α)) encBool :=
    (of_finite (fun x : α => CheckAlpha.isInr x)).comp
      (snd (encWord α) (encFintype α))
  have hrightAll := allWithInput (test := fun _ x => CheckAlpha.isInr x) hright hisInrPred
  have hform := bool_and' hhasSep (bool_and' hleftAll hrightAll)
  have hunsInl : ComputableInPolyTime
      (fun q : List α × α => unsInlList q.2)
      (encPair (encWord α) (encFintype α)) (encList (encFintype σ)) :=
    (of_finite (fun x : α => unsInlList x)).comp (snd (encWord α) (encFintype α))
  have hparseW : ComputableInPolyTime (parseW (σ₁ := Bool))
      (encWord α) (encWord σ) :=
    (flatMapWithInput (f := fun _ x => unsInlList x) hleft hunsInl).of_enc_eq fun z => by
      simp [parseW, encWord_apply]
  have hunsInr : ComputableInPolyTime
      (fun q : List α × α => unsInrList q.2)
      (encPair (encWord α) (encFintype α)) (encList (encFintype Bool)) :=
    (of_finite (fun x : α => unsInrList x)).comp (snd (encWord α) (encFintype α))
  have hparseY : ComputableInPolyTime (parseY (σ' := σ) (σ₁ := Bool))
      (encWord α) (encWord Bool) :=
    (flatMapWithInput (f := fun _ x => unsInrList x) hright hunsInr).of_enc_eq fun z => by
      simp [parseY, encWord_apply]
  have hrel := (officialRelBool_polyTime (p := p) hV).comp (hparseW.prod hparseY)
  have hfun : ComputableInPolyTime
      (fun z : List α =>
        isCheckWordForm z && officialRelBool V p (parseW z) (parseY z))
      (encWord α) encBool :=
    bool_and' (hform.of_enc_eq fun z => by
      simp [isCheckWordForm, Bool.and_assoc]) hrel
  exact hfun.of_enc_eq fun z => by
    simp [checkFormAndRel]

theorem mem_NP_of_mem_cslibNP {L : Language σ}
    (hL : L ∈ Cslib.Complexity.NP (encWord σ)) :
    L ∈ NP σ := by
  obtain ⟨p, V, hV, hver⟩ := hL
  obtain ⟨k, hk⟩ := exists_pow_ge_polynomial_eval p (encWordWidth σ)
  refine ⟨k, Bool, inferInstance, inferInstance, officialRel V p, ?_, ?_⟩
  · change checkingLanguage (officialRel V p) ∈ P (CheckAlpha σ Bool)
    exact mem_P_of_mem_cslibP
      ⟨checkFormAndRel V p, checkFormAndRel_polyTime hV,
        fun z => (checkFormAndRel_eq_true_iff V p z).symm⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨y, hylen, hVtrue⟩ := (hver w).mp hw
      by_cases hlen : w.length ≤ 1
      · refine ⟨[], Nat.zero_le _, ?_⟩
        have hshort : shortMem V p w = true :=
          (shortMem_eq_true_iff V p w).mpr ⟨y, hylen, hVtrue⟩
        exact (officialRel_iff V p w []).mpr (by simp [hlen, hshort])
      · have hn : 2 ≤ w.length := Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hlen)
        have hbound : y.length ≤ w.length ^ k := by
          rw [hylen, length_encWord]
          exact hk w.length hn
        refine ⟨y, hbound, ?_⟩
        exact (officialRel_iff V p w y).mpr (by simp [hlen, hylen, hVtrue])
    · intro ⟨y, _, hR⟩
      by_cases hlen : w.length ≤ 1
      · have hrel := (officialRel_iff V p w y).mp hR
        simp [hlen] at hrel
        obtain ⟨hshort, _⟩ := hrel
        obtain ⟨cert, hclen, hVtrue⟩ := (shortMem_eq_true_iff V p w).mp hshort
        exact (hver w).mpr ⟨cert, hclen, hVtrue⟩
      · have hrel := (officialRel_iff V p w y).mp hR
        simp [hlen] at hrel
        obtain ⟨hylen, hVtrue⟩ := hrel
        exact (hver w).mpr ⟨y, hylen, hVtrue⟩

/-- Official `NP` and frontier `NP` under `encWord` contain the same languages. -/
theorem mem_NP_iff_mem_cslibNP {L : Language σ} :
    L ∈ NP σ ↔ L ∈ Cslib.Complexity.NP (encWord σ) :=
  ⟨mem_cslibNP_of_mem_NP, mem_NP_of_mem_cslibNP⟩

end Env
