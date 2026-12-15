/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import PCNPStep2.MachineCodes

/-!
# Lean-level correspondence: `SAT ∈ P` and the arithmetic matrix of `σ_SAT`

This file proves

  `SAT ∈ P encCNF  ↔  ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x`

The left-to-right direction uses a non-code wrapper: from a polynomial-time
decider of `SAT` on well-formed `encCNF` instances, a machine on raw bit
strings first rejects words outside the image of `encCNF` (via the already
polynomial-time decoder) and then runs the decider. The polynomial clock
`|x|^K+K` is large enough to absorb the `DTIME` form `c₁ n^d + c₂` (and any
`c (n+1)^d` bound coming from `PolynomiallyBounded`).

The right-to-left direction simulates the decoded description with the
unary-clock universal machine, which is polynomial-time, on the clock
`|encCNF φ|^k + k`.
-/

open Encodable
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInPolyTime
open Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2

/-! ### Polynomial-clock offsets -/

/-- The clock `|x|^K + K` absorbs every explicit polynomial bound `c (n+1)^d`. -/
lemma exists_le_pow_add (c d : ℕ) : ∃ K, ∀ n, c * (n + 1) ^ d ≤ n ^ K + K := by
  let B := c * 2 ^ d
  let K := max (d + 1) (max c (c * (B + 1) ^ d))
  refine ⟨K, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hKpos : 0 < K := Nat.lt_of_lt_of_le (Nat.succ_pos d) (le_max_left _ _)
    have hc : c ≤ K := le_trans (le_max_left c (c * (B + 1) ^ d)) (le_max_right _ _)
    simpa [Nat.zero_pow hKpos, one_pow] using hc
  · have hbound : c * (n + 1) ^ d ≤ B * n ^ d := by
      have h2 : n + 1 ≤ 2 * n := by omega
      calc
        c * (n + 1) ^ d ≤ c * (2 * n) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 d)
        _ = c * (2 ^ d * n ^ d) := by rw [mul_pow]
        _ = B * n ^ d := by simp [B, Nat.mul_assoc]
    rcases lt_or_ge n B with hnB | hnB
    · have hle : c * (n + 1) ^ d ≤ c * (B + 1) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
      have hK : c * (B + 1) ^ d ≤ K :=
        le_trans (le_max_right c _) (le_max_right _ _)
      exact hle.trans (hK.trans (Nat.le_add_left K _))
    · have hK : d + 1 ≤ K := le_max_left _ _
      have hpow : B * n ^ d ≤ n ^ (d + 1) := by
        simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_right (n ^ d) hnB
      have : n ^ (d + 1) ≤ n ^ K := Nat.pow_le_pow_right hn hK
      exact hbound.trans (hpow.trans (this.trans (Nat.le_add_right _ _)))

/-- Every polynomially bounded clock is dominated by some `|x|^K + K`. -/
lemma exists_le_pow_add_of_polynomiallyBounded {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    ∃ K, ∀ n, t n ≤ n ^ K + K := by
  obtain ⟨c, d, h⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨K, hK⟩ := exists_le_pow_add c d
  exact ⟨K, fun n => (h n).trans (hK n)⟩

/-! ### Empty CNF is satisfiable -/

lemma empty_satisfiable : CNF.Satisfiable ([] : CNF ℕ) :=
  ⟨fun _ => false, by simp [CNF.eval]⟩

/-! ### The non-code wrapper -/

/-- Run a CNF-decider on well-formed `encCNF` words and reject everything else. -/
def wrapSAT (f : CNF ℕ → Bool) (w : List Bool) : Bool :=
  decide (encCNF (decCNF.decode w) = w) && f (decCNF.decode w)

lemma wrapSAT_eq_true_iff {f : CNF ℕ → Bool}
    (hf : ∀ φ, f φ = true ↔ φ.Satisfiable) (w : List Bool) :
    wrapSAT f w = true ↔ satBits w := by
  simp only [wrapSAT, satBits, isEncCNF, Bool.and_eq_true, decide_eq_true_eq, hf]

lemma computableInPolyTime_wrapSAT {f : CNF ℕ → Bool}
    (hf : ComputableInPolyTime f encCNF encBool) :
    ComputableInPolyTime (wrapSAT f) encBits encBool := by
  have hdec : ComputableInPolyTime decCNF.decode encBits encCNF :=
    Decoder.computableInPolyTime decCNF
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ : List Bool)) encCNF encBits :=
    of_eq fun _ => rfl
  have hreenc : ComputableInPolyTime (fun w => encCNF (decCNF.decode w)) encBits encBits :=
    henc.comp hdec
  have hid : ComputableInPolyTime (fun w : List Bool => w) encBits encBits := id'
  have heq :
      ComputableInPolyTime (fun w => decide (encCNF (decCNF.decode w) = w)) encBits encBool :=
    hreenc.decide_eq' hid
  have hfdec : ComputableInPolyTime (fun w => f (decCNF.decode w)) encBits encBool :=
    hf.comp hdec
  unfold wrapSAT
  exact heq.bool_and' hfdec

/-! ### From a poly-time machine to `acceptsWithin` on the polynomial clock -/

/-- A state encoding into `ℕ`, used to form a `Desc` of a finite-state machine. -/
noncomputable def stateEmb (State : Type) [Fintype State] : State ↪ ℕ :=
  (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding

lemma runFrom_stable_of_computesInTimeAndSpace
    {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {input output : List Bool} {t s t' : ℕ}
    (h : tm.ComputesInTimeAndSpace input output t s) (ht : t ≤ t') :
    (tm.runFrom (tm.initCfg input) t').state.isNone = true ∧
      (tm.runFrom (tm.initCfg input) t').output = output := by
  obtain ⟨⟨u, hu, hout⟩, htime, _⟩ := h
  have hhalt :
      (tm.runFrom (tm.initCfg input) t).Halted :=
    htime (MultiTapeNTM.ComputationPath.ofDeterministic tm input t) le_rfl
  have heq : tm.runFrom (tm.initCfg input) t' = tm.runFrom (tm.initCfg input) t :=
    runFrom_eq_of_halt tm _ ht hhalt
  have hequ : tm.runFrom (tm.initCfg input) t = tm.runFrom (tm.initCfg input) u := by
    rcases le_total u t with htu | htu
    · exact runFrom_eq_of_halt tm _ htu hu
    · exact (runFrom_eq_of_halt tm _ htu hhalt).symm
  refine ⟨?_, ?_⟩
  · rw [heq, hequ]
    simpa [Option.isNone_iff_eq_none] using hu
  · rw [heq, hequ, hout]

lemma acceptsWithin_of_computesInTimeAndSpace
    {k : ℕ} {State : Type} [Fintype State] (tm : MultiTapeTM k Bool State)
    {w : List Bool} {f : Bool} {t s t' : ℕ}
    (h : tm.ComputesInTimeAndSpace w [f] t s) (ht : t ≤ t') :
    acceptsWithin (encode (desc (stateEmb State) eBit tm)) (encode w) t' ↔ f = true := by
  have ⟨hhalt, hout⟩ := runFrom_stable_of_computesInTimeAndSpace tm h ht
  have huniv := universal_desc (stateEmb State) eBit tm w t'
  simp only [acceptsWithin_encode, huniv, hout, hhalt, List.map_cons, List.map_nil]
  constructor
  · intro hacc
    have : eBit f = eBit true := by
      simpa [Prod.mk.injEq, List.cons.injEq] using hacc
    exact eBit.injective this
  · intro hf
    simp [hf]

/-- If a Boolean function of bit-strings is computable in polynomial time, some
code `e` and degree `K` make `acceptsWithin e (encode w) (|w|^K+K)` agree with it. -/
theorem exists_acceptsWithin_of_computableInPolyTime {f : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBool) :
    ∃ e K, ∀ w : List Bool,
      acceptsWithin e (encode w) (w.length ^ K + K) ↔ f w = true := by
  obtain ⟨t, s, ht, _, tapeK, State, hfin, tm, htm⟩ := hf.exists_bounds
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨K, hK⟩ := exists_le_pow_add_of_polynomiallyBounded ht
  refine ⟨encode (desc (stateEmb State) eBit tm), K, fun w => ?_⟩
  have hcomp :
      tm.ComputesInTimeAndSpace w (encBool (f w)) (t w.length) (s w.length) := htm w
  have : encBool (f w) = [f w] := rfl
  rw [this] at hcomp
  exact acceptsWithin_of_computesInTimeAndSpace tm hcomp (hK w.length)

/-! ### `SAT ∈ P` implies the arithmetic characterization -/

lemma acceptsWithin_of_decode_list {e t x : ℕ} {w : List Bool}
    (hx : decode (α := List Bool) x = some w) :
    acceptsWithin e x t ↔ acceptsWithin e (encode w) t := by
  simp [acceptsWithin, hx, Encodable.encodek]

lemma SatNat_of_decode_list {x : ℕ} {w : List Bool}
    (hx : decode (α := List Bool) x = some w) :
    SatNat x ↔ satBits w := by
  simp [SatNat, hx]

lemma polyBound_of_decode_list {x k : ℕ} {w : List Bool}
    (hx : decode (α := List Bool) x = some w) :
    polyBound x k = w.length ^ k + k := by
  simp [polyBound, inputLen, hx]

theorem exists_acceptsWithin_polyBound_of_mem_P (hSAT : SAT ∈ P encCNF) :
    ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x := by
  obtain ⟨f, hf, hfSAT⟩ := (mem_P (enc := encCNF) (A := SAT)).mp hSAT
  have hwrap : ComputableInPolyTime (wrapSAT f) encBits encBool :=
    computableInPolyTime_wrapSAT hf
  obtain ⟨e, K, hacc⟩ := exists_acceptsWithin_of_computableInPolyTime hwrap
  have hf' : ∀ φ, f φ = true ↔ φ.Satisfiable := fun φ =>
    (hfSAT φ).symm.trans mem_SAT
  refine ⟨e, K, fun x => ?_⟩
  cases hx : decode (α := List Bool) x with
  | none =>
    simp [acceptsWithin, SatNat, hx]
  | some w =>
    rw [acceptsWithin_of_decode_list hx, polyBound_of_decode_list hx,
      SatNat_of_decode_list hx, hacc w, wrapSAT_eq_true_iff hf']

/-! ### The arithmetic characterization implies `SAT ∈ P` -/

lemma decode_eq_some_of_accepts_SatNat {e k : ℕ}
    (h : ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) :
    ∃ d : Desc, decode e = some d := by
  have hsat : SatNat (encode (encCNF ([] : CNF ℕ))) :=
    by
    rw [SatNat_encCNF]
    exact empty_satisfiable
  have hacc := (h _).mpr hsat
  cases he : decode (α := Desc) e with
  | some d => exact ⟨d, rfl⟩
  | none =>
    simp [acceptsWithin, he] at hacc

lemma computableInPolyTime_clockedUniversal (d : Desc) (k : ℕ) :
    ComputableInPolyTime
      (fun φ : CNF ℕ =>
        universal (d, (encCNF φ).map eBit, (encCNF φ).length ^ k + k))
      encCNF eOut := by
  have hdesc : ComputableInPolyTime (fun _ : CNF ℕ => d) encCNF eDesc := const d
  have hbits : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ : List Bool)) encCNF encBits :=
    of_eq fun _ => rfl
  have hmap : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ).map eBit)
      encCNF (encList encUnary) :=
    computableInPolyTime_map_eBit.comp hbits
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ).length) encCNF encUnary :=
    encoding_length encCNF
  have hpow : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ).length ^ k) encCNF encUnary :=
    (unary_pow k).comp hlen
  have hclock : ComputableInPolyTime (fun φ : CNF ℕ => (encCNF φ).length ^ k + k)
      encCNF encUnary :=
    unary_add' hpow (const k)
  have hpre : ComputableInPolyTime
      (fun φ : CNF ℕ => (d, (encCNF φ).map eBit, (encCNF φ).length ^ k + k))
      encCNF eInUnary :=
    hdesc.prod (hmap.prod hclock)
  exact computableInPolyTime_universal.comp hpre

lemma computableInPolyTime_acceptsOnCNF (d : Desc) (k : ℕ) :
    ComputableInPolyTime
      (fun φ : CNF ℕ =>
        decide (universal (d, (encCNF φ).map eBit, (encCNF φ).length ^ k + k) =
          ([eBit true], true)))
      encCNF encBool :=
  (computableInPolyTime_clockedUniversal d k).decide_eq' (const _)

theorem mem_P_of_exists_acceptsWithin_polyBound
    (h : ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) :
    SAT ∈ P encCNF := by
  obtain ⟨e, k, hacc⟩ := h
  obtain ⟨d, hd⟩ := decode_eq_some_of_accepts_SatNat hacc
  refine (mem_P (enc := encCNF) (A := SAT)).mpr
    ⟨fun φ =>
        decide (universal (d, (encCNF φ).map eBit, (encCNF φ).length ^ k + k) =
          ([eBit true], true)),
      computableInPolyTime_acceptsOnCNF d k, fun φ => ?_⟩
  have hx := hacc (encode (encCNF φ))
  simp only [mem_SAT, decide_eq_true_eq]
  simpa [acceptsWithin, hd, Encodable.encodek, polyBound, inputLen_encCNF, SatNat_encCNF]
    using hx.symm

/-- Lean-level arithmetic characterization of `SAT ∈ P encCNF`. -/
theorem SAT_mem_P_iff_exists_acceptsWithin_polyBound :
    SAT ∈ P encCNF ↔
      ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x :=
  ⟨exists_acceptsWithin_polyBound_of_mem_P, mem_P_of_exists_acceptsWithin_polyBound⟩

end PCNPStep2
