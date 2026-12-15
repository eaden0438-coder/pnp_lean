/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import MillenniumBridge.InP
import MillenniumBridge.Decoder
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Bitwise

/-!
# Millennium `InNondeterministicPolynomialTime` and cslib `NP` on `encWord`

Certificate lengths are not identified. Clay `NP` uses Cook's bound
`|y| ≤ |w|^k`. Frontier `NP` uses exact-length bit certificates of length
`p.eval |encWord w|`. A short Clay certificate is encoded by `encWord`
and padded to the exact frontier budget (`cookCertPoly`); a frontier
certificate is recovered as a Clay word over `Bool` once `|w| ≥ 2`,
while the finitely many words of length at most `1` are decided by a
lookup, because `|w|^k ∈ {0, 1}` cannot host an arbitrary `p.eval`
bit-string.

The checking relation itself is transferred through the existing
TM2 ↔ cslib simulations, after a polynomial-time recoding between the
canonical Cook pair string `w#y` (`pair_encoding`) and the frontier
pair encoding `encPair (encWord σ) (encWord Γ₁)`.
-/

open Cslib
open Cslib.Encoding hiding encBits encBits_apply
open Cslib.Complexity
open Computability
open Turing
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped Polynomial

/-! ### Length comparison between a polynomial and a monomial `n ^ k` -/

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
        exact Nat.le_trans hn1
          (Nat.le_mul_of_pos_right n
            (Nat.succ_le.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hW)))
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

/-! ### Canonical Cook pair strings `w#y` -/

/-- The alphabet of a Clay `w#y` string: left-tagged input symbols, a
separator `Sum.inr none`, and right-tagged certificate symbols. -/
abbrev pairAlpha (σ σ₁ : Type) := Sum σ (Option σ₁)

/-- The official Cook string `w#y` as a list over `pairAlpha`. -/
def pairWord {σ σ₁ : Type} (w : List σ) (y : List σ₁) : List (pairAlpha σ σ₁) :=
  w.map Sum.inl ++ Sum.inr none :: y.map (fun b => Sum.inr (some b))

theorem pairWord_eq_encode {σ σ₁ : Type} [Fintype σ] [Fintype σ₁]
    (p : List σ × List σ₁) :
    pairWord p.1 p.2 =
      (Millennium.pair_encoding (Millennium.fin_encoding_string σ)
        (Millennium.fin_encoding_string σ₁)).encode p :=
  rfl

def pairIsSep {σ σ₁ : Type} : pairAlpha σ σ₁ → Bool
  | .inr none => true
  | _ => false

def unsInl {σ σ₁ : Type} : pairAlpha σ σ₁ → List σ
  | .inl a => [a]
  | _ => []

def unsInr {σ σ₁ : Type} : pairAlpha σ σ₁ → List σ₁
  | .inr (some b) => [b]
  | _ => []

def parseW {σ σ₁ : Type} (z : List (pairAlpha σ σ₁)) : List σ :=
  (z.takeWhile (fun x => !pairIsSep x)).flatMap unsInl

def parseY {σ σ₁ : Type} (z : List (pairAlpha σ σ₁)) : List σ₁ :=
  (z.drop ((z.takeWhile (fun x => !pairIsSep x)).length + 1)).flatMap unsInr

theorem takeWhile_append_cons_of {α : Type} {p : α → Bool} {l r : List α}
    {a : α} (hl : l.all p = true) (ha : p a = false) :
    (l ++ a :: r).takeWhile p = l := by
  induction l with
  | nil => simp [ha]
  | cons x xs ih =>
      have hl' := List.all_eq_true.mp hl
      have hx : p x = true := hl' x (by simp)
      have hxs : xs.all p = true :=
        List.all_eq_true.mpr fun y hy => hl' y (List.mem_cons.mpr (Or.inr hy))
      simp [hx, ih hxs]

theorem takeWhile_not_sep_pairWord {σ σ₁ : Type} (w : List σ) (y : List σ₁) :
    (pairWord w y).takeWhile (fun x => !(pairIsSep (σ₁ := σ₁) x)) =
      w.map (Sum.inl : σ → pairAlpha σ σ₁) := by
  have hall :
      (w.map (Sum.inl : σ → pairAlpha σ σ₁)).all
        (fun x => !(pairIsSep (σ₁ := σ₁) x)) = true := by
    simp [List.all_eq_true, pairIsSep]
  exact takeWhile_append_cons_of
    (l := w.map (Sum.inl : σ → pairAlpha σ σ₁))
    (a := (Sum.inr none : pairAlpha σ σ₁))
    (r := y.map (fun b => Sum.inr (some b))) hall rfl

theorem drop_succ_append_cons {α : Type} (l : List α) (a : α) (r : List α) :
    (l ++ a :: r).drop (l.length + 1) = r := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
      simpa [Nat.add_right_comm] using ih

theorem flatMap_unsInl_map_inl {σ σ₁ : Type} (w : List σ) :
    (w.map (Sum.inl : σ → pairAlpha σ σ₁)).flatMap unsInl = w := by
  induction w with
  | nil => simp [unsInl]
  | cons a w ih => simp [unsInl, ih]

theorem flatMap_unsInr_map_inr {σ σ₁ : Type} (y : List σ₁) :
    (y.map (fun b => Sum.inr (some b) : σ₁ → pairAlpha σ σ₁)).flatMap unsInr = y := by
  induction y with
  | nil => simp [unsInr]
  | cons b y ih => simp [unsInr, ih]

theorem parseW_pairWord {σ σ₁ : Type} (w : List σ) (y : List σ₁) :
    parseW (pairWord w y) = w := by
  rw [parseW, takeWhile_not_sep_pairWord, flatMap_unsInl_map_inl]

theorem parseY_pairWord {σ σ₁ : Type} (w : List σ) (y : List σ₁) :
    parseY (pairWord w y) = y := by
  have htake := takeWhile_not_sep_pairWord (y := y) w
  have hdrop :
      (pairWord w y).drop ((w.map (Sum.inl : σ → pairAlpha σ σ₁)).length + 1) =
        y.map (fun b => Sum.inr (some b)) := by
    simpa [pairWord, List.length_map] using
      drop_succ_append_cons (w.map (Sum.inl : σ → pairAlpha σ σ₁))
        (Sum.inr none : pairAlpha σ σ₁)
        (y.map (fun b => Sum.inr (some b)))
  rw [parseY, htake, hdrop, flatMap_unsInr_map_inr]

theorem pairWord_injective {σ σ₁ : Type} :
    Function.Injective (fun p : List σ × List σ₁ => pairWord p.1 p.2) := by
  intro p q h
  have hw : p.1 = q.1 := by
    simpa [parseW_pairWord] using congrArg parseW h
  have hy : p.2 = q.2 := by
    simpa [parseY_pairWord] using congrArg parseY h
  cases p; cases q; cases hw; cases hy; rfl

/-- Binary encoding of a Cook pair string `w#y`. -/
noncomputable def encPairWord (σ σ₁ : Type) [Fintype σ] [Fintype σ₁] :
    List σ × List σ₁ ↪ List Bool :=
  ⟨fun p => encWord (pairAlpha σ σ₁) (pairWord p.1 p.2),
    (encWord (pairAlpha σ σ₁)).injective.comp pairWord_injective⟩

theorem encPairWord_apply {σ σ₁ : Type} [Fintype σ] [Fintype σ₁]
    (p : List σ × List σ₁) :
    encPairWord σ σ₁ p = encWord (pairAlpha σ σ₁) (pairWord p.1 p.2) :=
  rfl

theorem encPairWord_eq_encList_encode {σ σ₁ : Type} [Fintype σ] [Fintype σ₁]
    (p : List σ × List σ₁) :
    encPairWord σ σ₁ p =
      encList (encFintype (pairAlpha σ σ₁))
        ((Millennium.pair_encoding (Millennium.fin_encoding_string σ)
          (Millennium.fin_encoding_string σ₁)).encode p) :=
  rfl

/-- Building the official `w#y` string is polynomial-time on `encPair`. -/
theorem pairWord_polyTime {σ σ₁ : Type} [Fintype σ] [Fintype σ₁] :
    ComputableInPolyTime (fun p : List σ × List σ₁ => pairWord p.1 p.2)
      (encPair (encWord σ) (encWord σ₁))
      (encWord (pairAlpha σ σ₁)) := by
  have hinl : ComputableInPolyTime
      (Sum.inl : σ → pairAlpha σ σ₁)
      (encFintype σ) (encFintype (pairAlpha σ σ₁)) :=
    of_finite _
  have hinr : ComputableInPolyTime
      (fun b : σ₁ => Sum.inr (some b))
      (encFintype σ₁) (encFintype (pairAlpha σ σ₁)) :=
    of_finite _
  have hmapl : ComputableInPolyTime
      (fun p : List σ × List σ₁ => p.1.map Sum.inl)
      (encPair (encWord σ) (encWord σ₁))
      (encWord (pairAlpha σ σ₁)) :=
    (map hinl).comp (fst (encWord σ) (encWord σ₁))
  have hmapr : ComputableInPolyTime
      (fun p : List σ × List σ₁ => p.2.map (fun b => Sum.inr (some b)))
      (encPair (encWord σ) (encWord σ₁))
      (encWord (pairAlpha σ σ₁)) :=
    (map hinr).comp (snd (encWord σ) (encWord σ₁))
  have hsep : ComputableInPolyTime
      (fun _ : List σ × List σ₁ => ([Sum.inr none] : List (pairAlpha σ σ₁)))
      (encPair (encWord σ) (encWord σ₁))
      (encWord (pairAlpha σ σ₁)) :=
    const _
  have hleft : ComputableInPolyTime
      (fun p : List σ × List σ₁ => p.1.map Sum.inl ++ [Sum.inr none])
      (encPair (encWord σ) (encWord σ₁))
      (encWord (pairAlpha σ σ₁)) :=
    (listAppend (encFintype (pairAlpha σ σ₁))).comp (hmapl.prod hsep)
  have h := (listAppend (encFintype (pairAlpha σ σ₁))).comp (hleft.prod hmapr)
  exact h.of_enc_eq fun p => by
    simp [pairWord, encWord_apply, List.singleton_append, List.append_assoc]

/-- Identity recoding from `encPair` of the two word encodings to the
binary encoding of the canonical `w#y` string. -/
theorem id_encPair_to_encPairWord {σ σ₁ : Type} [Fintype σ] [Fintype σ₁] :
    ComputableInPolyTime (fun p : List σ × List σ₁ => p)
      (encPair (encWord σ) (encWord σ₁)) (encPairWord σ σ₁) :=
  pairWord_polyTime.of_enc_eq fun _ => rfl

/-- Parsing the left block of a `w#y` string is polynomial-time. -/
theorem parseW_polyTime {σ σ₁ : Type} [Fintype σ] [Fintype σ₁] :
    ComputableInPolyTime (parseW (σ := σ) (σ₁ := σ₁))
      (encWord (pairAlpha σ σ₁)) (encWord σ) := by
  let α := pairAlpha σ σ₁
  have hid : ComputableInPolyTime (fun z : List α => z)
      (encWord α) (encList (encFintype α)) :=
    of_eq fun _ => rfl
  have hnotSepPred : ComputableInPolyTime
      (fun q : List α × α => !pairIsSep q.2)
      (encPair (encWord α) (encFintype α)) encBool :=
    (of_finite (fun x : α => !pairIsSep x)).comp
      (snd (encWord α) (encFintype α))
  have hleft := takeWhileWithInput (pred := fun _ x => !pairIsSep x) hid hnotSepPred
  have hunsInl : ComputableInPolyTime
      (fun q : List α × α => unsInl q.2)
      (encPair (encWord α) (encFintype α)) (encList (encFintype σ)) :=
    (of_finite (fun x : α => unsInl x)).comp (snd (encWord α) (encFintype α))
  exact (flatMapWithInput (f := fun _ x => unsInl x) hleft hunsInl).of_enc_eq
    fun z => by simp [parseW, encWord_apply]

/-- Parsing the right block of a `w#y` string is polynomial-time. -/
theorem parseY_polyTime {σ σ₁ : Type} [Fintype σ] [Fintype σ₁] :
    ComputableInPolyTime (parseY (σ := σ) (σ₁ := σ₁))
      (encWord (pairAlpha σ σ₁)) (encWord σ₁) := by
  let α := pairAlpha σ σ₁
  have hid : ComputableInPolyTime (fun z : List α => z)
      (encWord α) (encList (encFintype α)) :=
    of_eq fun _ => rfl
  have hnotSepPred : ComputableInPolyTime
      (fun q : List α × α => !pairIsSep q.2)
      (encPair (encWord α) (encFintype α)) encBool :=
    (of_finite (fun x : α => !pairIsSep x)).comp
      (snd (encWord α) (encFintype α))
  have hleft := takeWhileWithInput (pred := fun _ x => !pairIsSep x) hid hnotSepPred
  have hleftLen := (length_list (encFintype α)).comp hleft
  have hleftLenSucc := unary_add' hleftLen (const 1)
  have hright := listDropWithInput hid hleftLenSucc
  have hunsInr : ComputableInPolyTime
      (fun q : List α × α => unsInr q.2)
      (encPair (encWord α) (encFintype α)) (encList (encFintype σ₁)) :=
    (of_finite (fun x : α => unsInr x)).comp (snd (encWord α) (encFintype α))
  exact (flatMapWithInput (f := fun _ x => unsInr x) hright hunsInr).of_enc_eq
    fun z => by simp [parseY, encWord_apply]

/-! ### Clay `NP` → frontier `NP` -/

/-- The Boolean check of a Clay relation together with the official length
bound `|y| ≤ |w|^k`. -/
def officialCheck {σ σ₁ : Type} (k : ℕ) (f : List σ × List σ₁ → Bool)
    (p : List σ × List σ₁) : Bool :=
  decide (p.2.length ≤ p.1.length ^ k) && f p

theorem officialCheck_polyTime {σ σ₁ : Type} [Fintype σ] [Fintype σ₁] (k : ℕ)
    {f : List σ × List σ₁ → Bool}
    (hf : ComputableInPolyTime f (encPair (encWord σ) (encWord σ₁)) encBool) :
    ComputableInPolyTime (officialCheck k f)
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
  exact bool_and' (unary_le' hy hpow) hf

theorem officialCheck_eq_true_iff {σ σ₁ : Type} (k : ℕ)
    (f : List σ × List σ₁ → Bool) (w : List σ) (y : List σ₁) :
    officialCheck k f (w, y) = true ↔
      y.length ≤ w.length ^ k ∧ f (w, y) = true := by
  constructor
  · intro hyes
    have hand : decide (y.length ≤ w.length ^ k) = true ∧ f (w, y) = true := by
      simpa [officialCheck] using hyes
    exact ⟨decide_eq_true_eq.mp hand.1, hand.2⟩
  · intro ⟨hlen, hftrue⟩
    simp [officialCheck, hlen, hftrue]

/-- Clay `NP` on `fin_encoding_string` transfers to frontier `NP` on `encWord`,
using the honest `cookCertPoly` padding of short certificates. -/
theorem mem_cslibNP_of_InNondeterministicPolynomialTime
    {σ : Type} [Fintype σ] {L : Millennium.Language (List σ)}
    (hL : Millennium.InNondeterministicPolynomialTime
      (Millennium.fin_encoding_string σ) L) :
    Millennium.languageSet L ∈ Cslib.Complexity.NP (encWord σ) := by
  obtain ⟨Γ₁, hfin, R, k, hRpoly, hrel⟩ := hL
  letI := hfin
  obtain ⟨f, hf, hdec⟩ := hRpoly
  have hf' : ComputableInPolyTime f (encPairWord σ Γ₁) encBool :=
    TM2ComputableInPolyTime.toComputableInPolyTime_encBool
      (ea := (Millennium.pair_encoding (Millennium.fin_encoding_string σ)
        (Millennium.fin_encoding_string Γ₁)).encode)
      hf fun p => (encPairWord_eq_encList_encode p).symm ▸ rfl
  have hcheck := officialCheck_polyTime (σ := σ) (σ₁ := Γ₁) k
    (hf'.comp id_encPair_to_encPairWord)
  have hiff : ∀ w y,
      officialCheck k f (w, y) = true ↔ y.length ≤ w.length ^ k ∧ R w y := by
    intro w y
    rw [officialCheck_eq_true_iff, and_congr_right_iff]
    intro _; exact (hdec (w, y)).symm
  refine mem_NP_of_check (p := cookCertPoly Γ₁ k) (decoderEncWord Γ₁) hcheck ?_ ?_
  · intro w y hyes
    have ⟨hlen, hR⟩ := (hiff w y).mp hyes
    exact (Millennium.mem_languageSet (a := w)).mpr ((hrel w).mpr ⟨y, hlen, hR⟩)
  · intro w hw
    have ⟨y, hlen, hR⟩ := (hrel w).mp ((Millennium.mem_languageSet (a := w)).mp hw)
    exact ⟨y, (hiff w y).mpr ⟨hlen, hR⟩, encWord_cert_length_le w y hlen⟩

/-! ### Frontier `NP` → Clay `NP` -/

/-- Every bit-string of length `n`, enumerated as the `n`-bit prefixes of
`0, …, 2^n - 1`. -/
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

/-- Exhaustive search for a frontier certificate of the exact official
length, used only on the finitely many words of length at most `1`. -/
noncomputable def shortMem {σ : Type} [Fintype σ]
    (V : List σ × List Bool → Bool) (p : Polynomial ℕ) (w : List σ) : Bool :=
  (allBitStrings (p.eval (encWord σ w).length)).any fun y => V (w, y)

theorem shortMem_eq_true_iff {σ : Type} [Fintype σ]
    (V : List σ × List Bool → Bool) (p : Polynomial ℕ) (w : List σ) :
    shortMem V p w = true ↔
      ∃ y, y.length = p.eval (encWord σ w).length ∧ V (w, y) = true := by
  simp [shortMem, List.any_eq_true, mem_allBitStrings]

/-- Head-based lookup, definitionally equal to `shortMem` on words of length
at most 1, and computable without a default element of `σ`. -/
noncomputable def shortLookup {σ : Type} [Fintype σ]
    (V : List σ × List Bool → Bool) (p : Polynomial ℕ) (w : List σ) : Bool :=
  w.head?.elim (shortMem V p []) (fun a => shortMem V p [a])

theorem shortLookup_of_length_le_one {σ : Type} [Fintype σ]
    (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (w : List σ) (h : w.length ≤ 1) :
    shortLookup V p w = shortMem V p w := by
  cases w with
  | nil => rfl
  | cons a rest =>
      simp at h
      subst h
      rfl

noncomputable def officialRelBool {σ : Type} [Fintype σ]
    (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (w : List σ) (y : List Bool) : Bool :=
  if decide (w.length ≤ 1) then
    shortLookup V p w && y.isEmpty
  else
    decide (y.length = p.eval (encWord σ w).length) && V (w, y)

noncomputable def officialRel {σ : Type} [Fintype σ]
    (V : List σ × List Bool → Bool) (p : Polynomial ℕ) :
    List σ → List Bool → Prop :=
  fun w y => officialRelBool V p w y = true

theorem officialRel_iff {σ : Type} [Fintype σ]
    (V : List σ × List Bool → Bool) (p : Polynomial ℕ)
    (w : List σ) (y : List Bool) :
    officialRel V p w y ↔
      if w.length ≤ 1 then shortMem V p w = true ∧ y = []
      else y.length = p.eval (encWord σ w).length ∧ V (w, y) = true := by
  unfold officialRel officialRelBool
  by_cases hlen : w.length ≤ 1
  · simp [hlen, decide_eq_true hlen, List.isEmpty_iff,
      shortLookup_of_length_le_one V p w hlen]
  · simp [hlen, decide_eq_false hlen]

theorem officialRelBool_polyTime {σ : Type} [Fintype σ]
    {V : List σ × List Bool → Bool} {p : Polynomial ℕ}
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

/-- The official relation, evaluated on a (possibly ill-formed) `w#y`
string, is polynomial-time on `encWord` of the pair alphabet. -/
theorem officialRelOnWord_polyTime {σ : Type} [Fintype σ]
    {V : List σ × List Bool → Bool} {p : Polynomial ℕ}
    (hV : ComputableInPolyTime V (encPair (encWord σ) encBits) encBool) :
    ComputableInPolyTime
      (fun z : List (pairAlpha σ Bool) =>
        officialRelBool V p (parseW z) (parseY z))
      (encWord (pairAlpha σ Bool)) encBool :=
  (officialRelBool_polyTime hV).comp (parseW_polyTime.prod parseY_polyTime)

/-- The same FinTM2 machine, run on an already-encoded official word. -/
noncomputable def TM2ComputableInPolyTime.comp_encode
    {α αΓ : Type} {ea : α → List αΓ} {f' : List αΓ → Bool} {f : α → Bool}
    (h : Turing.TM2ComputableInPolyTime (fun xs : List αΓ => xs) encodeBool f')
    (hf : ∀ a, f a = f' (ea a)) :
    Turing.TM2ComputableInPolyTime ea encodeBool f where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun := fun a => by
    simpa [hf a] using h.outputsFun (ea a)

/-- Frontier `NP` on `encWord` transfers to Clay `NP` on `fin_encoding_string`,
using the same short-input lookup and monomial bound as §20.1. -/
theorem InNondeterministicPolynomialTime_of_mem_cslibNP
    {σ : Type} [Fintype σ] {L : Millennium.Language (List σ)}
    (hL : Millennium.languageSet L ∈ Cslib.Complexity.NP (encWord σ)) :
    Millennium.InNondeterministicPolynomialTime
      (Millennium.fin_encoding_string σ) L := by
  obtain ⟨p, V, hV, hver⟩ := hL
  obtain ⟨k, hk⟩ := exists_pow_ge_polynomial_eval p (encWordWidth σ)
  refine ⟨Bool, inferInstance, officialRel V p, k, ?_, ?_⟩
  · let f' : List (pairAlpha σ Bool) → Bool :=
      fun z => officialRelBool V p (parseW z) (parseY z)
    have hf' : ComputableInPolyTime f' (encWord (pairAlpha σ Bool)) encBool :=
      officialRelOnWord_polyTime hV
    have htm' :=
      CslibToTM2.ComputableInPolyTime.toTM2ComputableInPolyTime_fin_encoding_string
        (alphabet := pairAlpha σ Bool) hf'
    let fbool : List σ × List Bool → Bool :=
      fun q => officialRelBool V p q.1 q.2
    have htm : Turing.TM2ComputableInPolyTime
        (Millennium.pair_encoding (Millennium.fin_encoding_string σ)
          (Millennium.fin_encoding_string Bool)).encode
        encodeBool fbool :=
      TM2ComputableInPolyTime.comp_encode
        (ea := (Millennium.pair_encoding (Millennium.fin_encoding_string σ)
          (Millennium.fin_encoding_string Bool)).encode)
        htm' (fun q => by
          change officialRelBool V p q.1 q.2 =
            officialRelBool V p
              (parseW ((Millennium.pair_encoding
                (Millennium.fin_encoding_string σ)
                (Millennium.fin_encoding_string Bool)).encode q))
              (parseY ((Millennium.pair_encoding
                (Millennium.fin_encoding_string σ)
                (Millennium.fin_encoding_string Bool)).encode q))
          rw [← pairWord_eq_encode q, parseW_pairWord, parseY_pairWord])
    exact ⟨fbool, htm, fun q => Iff.rfl⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨y, hylen, hVtrue⟩ :=
        (hver w).mp ((Millennium.mem_languageSet (a := w)).mp hw)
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
        exact (Millennium.mem_languageSet (a := w)).mpr
          ((hver w).mpr ⟨cert, hclen, hVtrue⟩)
      · have hrel := (officialRel_iff V p w y).mp hR
        simp [hlen] at hrel
        obtain ⟨hylen, hVtrue⟩ := hrel
        exact (Millennium.mem_languageSet (a := w)).mpr
          ((hver w).mpr ⟨y, hylen, hVtrue⟩)

namespace Millennium

/-- `InNondeterministicPolynomialTime` on `fin_encoding_string σ` is
membership of the underlying set in cslib `NP` under `encWord σ`.
Certificate lengths are translated honestly, as in §20.1, and are not
identified. -/
theorem InNondeterministicPolynomialTime_iff_mem_cslibNP
    {σ : Type} [Fintype σ] {L : Language (List σ)} :
    InNondeterministicPolynomialTime (fin_encoding_string σ) L ↔
      languageSet L ∈ Cslib.Complexity.NP (encWord σ) :=
  ⟨mem_cslibNP_of_InNondeterministicPolynomialTime,
    InNondeterministicPolynomialTime_of_mem_cslibNP⟩

end Millennium

#print axioms Millennium.InNondeterministicPolynomialTime_iff_mem_cslibNP
