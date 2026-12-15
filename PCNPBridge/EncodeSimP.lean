/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.PolyBound
import PCNPBridge.EncodeSimSim
import PCNPBridge.CookDecider

/-!
# Polynomial time for `encodeSimTM` and converse `P` membership

Composing the shuttle-to-ready bound with the lifted simulation and the
output-bit postamble shows that `encodeSimTM` of a frontier
`ComputableInPolyTime` Boolean decider runs in official polynomial time
and accepts exactly the decided language. Hence every language in
`Cslib.Complexity.P (encWord σ)` lies in `Env.P σ`, and the two classes
agree on languages over `σ`.
-/

namespace Env

open Cslib
open Cslib.Encoding
open Turing
open MultiToSingle

variable {σ : Type} [DecidableEq σ] [Fintype σ]
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- Combined shuttle, simulation, and output-check time bound. -/
def encodeSimTimeBound (W : ℕ) (bound : ℕ → ℕ) (n : ℕ) : ℕ :=
  8 * (n + 1) ^ 2 * (W + 1) + 2 * bound n + 1

/-- A constant times a power of `n+1` is majorized by a Cook bound
`n^k + k` at every input, including `n = 0` and `n = 1`. -/
theorem exists_cookBound_ge_const_mul_succ_pow (c d : ℕ) :
    ∃ k' : ℕ, ∀ n : ℕ, c * (n + 1) ^ d ≤ n ^ k' + k' := by
  let k' := c * 2 ^ d + c + 2 * d + 2
  refine ⟨k', fun n => ?_⟩
  have hkpos : 0 < k' := by
    have : 0 < c * 2 ^ d + c + 2 * d + 2 := by
      have : 0 < 2 := by decide
      omega
    exact this
  cases lt_or_ge n 2 with
  | inl hn =>
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · have hpow : (0 + 1) ^ d = 1 := by
          rw [Nat.zero_add, Nat.one_pow]
        have hz : (0 : ℕ) ^ k' = 0 := Nat.zero_pow hkpos
        rw [hpow, hz]
        change c * 1 ≤ 0 + k'
        have : c ≤ k' := by
          change c ≤ c * 2 ^ d + c + 2 * d + 2
          omega
        omega
      · have hpow : (1 + 1) ^ d = 2 ^ d := rfl
        have hone : (1 : ℕ) ^ k' = 1 := one_pow k'
        rw [hpow, hone]
        have : c * 2 ^ d ≤ 1 + k' := by
          change c * 2 ^ d ≤ 1 + (c * 2 ^ d + c + 2 * d + 2)
          omega
        exact this
  | inr hn =>
      have hsucc : n + 1 ≤ 2 * n := by omega
      have hpow : (n + 1) ^ d ≤ (2 * n) ^ d :=
        pow_le_pow_left' hsucc d
      have h2 : (2 * n) ^ d = 2 ^ d * n ^ d := mul_pow 2 n d
      have hleft : c * (n + 1) ^ d ≤ c * 2 ^ d * n ^ d := by
        have hmul := Nat.mul_le_mul_left c hpow
        rw [h2, ← Nat.mul_assoc] at hmul
        exact hmul
      have hexp : d ≤ k' := by
        change d ≤ c * 2 ^ d + c + 2 * d + 2
        omega
      have hcancel : c * 2 ^ d * n ^ d ≤ n ^ k' := by
        have hnpow : n ^ k' = n ^ (k' - d) * n ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hexp]
        rw [hnpow]
        refine Nat.mul_le_mul_right (n ^ d) ?_
        have hkmd : k' - d = c * 2 ^ d + c + d + 2 := by
          change (c * 2 ^ d + c + 2 * d + 2) - d = c * 2 ^ d + c + d + 2
          omega
        have hle : c * 2 ^ d ≤ 2 ^ (k' - d) := by
          rw [hkmd]
          have hc2 : c ≤ 2 ^ c := two_pow_ge_self c
          have hmul : c * 2 ^ d ≤ 2 ^ c * 2 ^ d :=
            Nat.mul_le_mul_right (2 ^ d) hc2
          have hadd : 2 ^ c * 2 ^ d = 2 ^ (c + d) := (pow_add 2 c d).symm
          have hexp' : c + d ≤ c * 2 ^ d + c + d + 2 := by omega
          have hpow2 : 2 ^ (c + d) ≤ 2 ^ (c * 2 ^ d + c + d + 2) :=
            pow_le_pow_right' (by decide : 1 ≤ 2) hexp'
          exact hmul.trans (hadd.trans_le hpow2)
        have h2n : 2 ^ (k' - d) ≤ n ^ (k' - d) :=
          pow_le_pow_left' hn (k' - d)
        exact hle.trans h2n
      exact hleft.trans (hcancel.trans (Nat.le_add_right (n ^ k') k'))

/-- The combined encode-sim bound is itself of the form `C (n+1)^D`. -/
theorem encodeSimTimeBound_le_const_mul_succ_pow (W : ℕ) {bound : ℕ → ℕ}
    (hb : PolynomiallyBounded bound) :
    ∃ c d : ℕ, ∀ n : ℕ,
      encodeSimTimeBound W bound n ≤ c * (n + 1) ^ d := by
  obtain ⟨c, d, hc⟩ := polynomiallyBounded_iff_le.1 hb
  refine ⟨8 * (W + 1) + 2 * c + 1, d + 2, fun n => ?_⟩
  have hone : 1 ≤ n + 1 := Nat.succ_pos n
  have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (d + 2) :=
    pow_le_pow_right' hone (by omega : 2 ≤ d + 2)
  have hd : (n + 1) ^ d ≤ (n + 1) ^ (d + 2) :=
    pow_le_pow_right' hone (by omega : d ≤ d + 2)
  have h1 : 1 ≤ (n + 1) ^ (d + 2) := Nat.one_le_pow (d + 2) (n + 1) hone
  have hbound : bound n ≤ c * (n + 1) ^ d := hc n
  have hmain :
      8 * (n + 1) ^ 2 * (W + 1) + 2 * bound n + 1 ≤
        8 * (n + 1) ^ (d + 2) * (W + 1) + 2 * (c * (n + 1) ^ d) + 1 := by
    have hA : 8 * (n + 1) ^ 2 * (W + 1) ≤ 8 * (n + 1) ^ (d + 2) * (W + 1) :=
      Nat.mul_le_mul_right (W + 1) (Nat.mul_le_mul_left 8 h2)
    have hB : 2 * bound n ≤ 2 * (c * (n + 1) ^ d) :=
      Nat.mul_le_mul_left 2 hbound
    exact Nat.add_le_add (Nat.add_le_add hA hB) (Nat.le_refl 1)
  have hpack :
      8 * (n + 1) ^ (d + 2) * (W + 1) + 2 * (c * (n + 1) ^ d) + 1 ≤
        (8 * (W + 1) + 2 * c + 1) * (n + 1) ^ (d + 2) := by
    have hA : 8 * (n + 1) ^ (d + 2) * (W + 1) =
        8 * (W + 1) * (n + 1) ^ (d + 2) := by ring
    have hB : 2 * (c * (n + 1) ^ d) ≤ 2 * c * (n + 1) ^ (d + 2) := by
      have : c * (n + 1) ^ d ≤ c * (n + 1) ^ (d + 2) :=
        Nat.mul_le_mul_left c hd
      have := Nat.mul_le_mul_left 2 this
      simpa [Nat.mul_assoc] using this
    have hC : 1 ≤ 1 * (n + 1) ^ (d + 2) := by
      simpa using h1
    have hsum :
        8 * (W + 1) * (n + 1) ^ (d + 2) +
            2 * c * (n + 1) ^ (d + 2) + 1 * (n + 1) ^ (d + 2) =
          (8 * (W + 1) + 2 * c + 1) * (n + 1) ^ (d + 2) := by
      ring
    have : 8 * (n + 1) ^ (d + 2) * (W + 1) + 2 * (c * (n + 1) ^ d) + 1 ≤
        8 * (W + 1) * (n + 1) ^ (d + 2) +
          2 * c * (n + 1) ^ (d + 2) + 1 * (n + 1) ^ (d + 2) := by
      rw [hA]
      exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hB) hC
    exact this.trans (le_of_eq hsum)
  exact hmain.trans hpack

/-- From the official initial configuration, `encodeSimTM` reaches
`qaccept` or `qreject` according to the simulated output bit, within the
combined time bound. -/
theorem run_encodeSim_outputs (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (b : Bool) {T : ℕ}
    (hout : (toSingleTapeTM tm).OutputsWithinTime
      (simEncode (k := k) (encWord σ w))
      (simEncodeOutput (k := k) (encBool b)) T) :
    ∃ t, t ≤ 8 * (w.length + 1) ^ 2 * (encWordWidth σ + 1) + 2 * T + 1 ∧
      (run (encodeSimTM (σ := σ) tm) w t).state =
        (if b then (encodeSimTM (σ := σ) tm).qaccept
          else (encodeSimTM (σ := σ) tm).qreject) := by
  obtain ⟨t0, ht0, hready⟩ := run_encode_ready_le (tm := tm) w
  obtain ⟨t1, ht1, hst⟩ :=
    runFrom_ready_outputs (tm := tm) w b hready hout
  refine ⟨t0 + t1, ?_, ?_⟩
  · have hsum : t0 + t1 ≤
        8 * (w.length + 1) ^ 2 * (encWordWidth σ + 1) + (2 * T + 1) :=
      Nat.add_le_add ht0 ht1
    have hadd : 8 * (w.length + 1) ^ 2 * (encWordWidth σ + 1) + (2 * T + 1) =
        8 * (w.length + 1) ^ 2 * (encWordWidth σ + 1) + 2 * T + 1 := by
      ac_rfl
    exact hsum.trans (le_of_eq hadd)
  have hadd :
      run (encodeSimTM (σ := σ) tm) w (t0 + t1) =
        runFrom (run (encodeSimTM (σ := σ) tm) w t0) t1 :=
    run_add (encodeSimTM (σ := σ) tm) w t0 t1
  rw [hadd, hst]

/-- A later official reject implies the computation never accepted. -/
theorem not_accepts_of_qreject (M : TuringMachine σ) (w : List σ) {t : ℕ}
    (hrej : (run M w t).state = M.qreject) :
    ¬ Accepts M w := by
  rintro ⟨m, hm⟩
  have hmHalt : (run M w m).IsHalting := isHalting_of_accept M _ hm
  have htHalt : (run M w t).IsHalting := Or.inr hrej
  by_cases hle : t ≤ m
  · have hstable := run_stable_of_halting M w t (m - t) htHalt
    have hsum : t + (m - t) = m := Nat.add_sub_of_le hle
    rw [hsum] at hstable
    rw [hstable, hrej] at hm
    exact M.accept_ne_reject hm.symm
  · have hlt : m < t := Nat.lt_of_not_ge hle
    have hstable := run_stable_of_halting M w m (t - m) hmHalt
    have hsum : m + (t - m) = t := Nat.add_sub_of_le (Nat.le_of_lt hlt)
    rw [hsum] at hstable
    rw [hstable, hm] at hrej
    exact M.accept_ne_reject hrej

/-- `encodeSimTM` accepts `w` iff the simulated Boolean is true. -/
theorem encodeSim_accepts_iff (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (b : Bool) {T : ℕ}
    (hout : (toSingleTapeTM tm).OutputsWithinTime
      (simEncode (k := k) (encWord σ w))
      (simEncodeOutput (k := k) (encBool b)) T) :
    Accepts (encodeSimTM (σ := σ) tm) w ↔ b = true := by
  obtain ⟨t, _, hst⟩ := run_encodeSim_outputs (tm := tm) w b hout
  cases b with
  | false =>
      have hrej :
          (run (encodeSimTM (σ := σ) tm) w t).state =
            (encodeSimTM (σ := σ) tm).qreject := by
        simpa using hst
      constructor
      · intro hacc
        exact False.elim
          (not_accepts_of_qreject (encodeSimTM (σ := σ) tm) w hrej hacc)
      · intro hb
        cases hb
  | true =>
      have haccst :
          (run (encodeSimTM (σ := σ) tm) w t).state =
            (encodeSimTM (σ := σ) tm).qaccept := by
        simpa using hst
      constructor
      · intro _
        rfl
      · intro _
        exact ⟨t, haccst⟩

/-- The official running time of `encodeSimTM` is at most the combined
ready-plus-simulation bound. -/
theorem tM_encodeSim_le (tm : Turing.MultiTapeTM k Bool S)
    (bound : ℕ → ℕ) (w : List σ) {b : Bool}
    (hout : (toSingleTapeTM tm).OutputsWithinTime
      (simEncode (k := k) (encWord σ w))
      (simEncodeOutput (k := k) (encBool b)) (bound w.length)) :
    tM (encodeSimTM (σ := σ) tm) w ≤
      (encodeSimTimeBound (encWordWidth σ) bound w.length : ENat) := by
  obtain ⟨t, ht, hst⟩ :=
    run_encodeSim_outputs (tm := tm) w b hout
  have hhalt : (run (encodeSimTM (σ := σ) tm) w t).IsHalting := by
    cases b with
    | false =>
        have : (run (encodeSimTM (σ := σ) tm) w t).state =
            (encodeSimTM (σ := σ) tm).qreject := by
          simpa using hst
        exact Or.inr this
    | true =>
        have : (run (encodeSimTM (σ := σ) tm) w t).state =
            (encodeSimTM (σ := σ) tm).qaccept := by
          simpa using hst
        exact Or.inl this
  have hle : tM (encodeSimTM (σ := σ) tm) w ≤ (t : ENat) :=
    (tM_le_coe_iff (encodeSimTM (σ := σ) tm) w t).2 hhalt
  have ht' : t ≤ encodeSimTimeBound (encWordWidth σ) bound w.length := by
    change t ≤ 8 * (w.length + 1) ^ 2 * (encWordWidth σ + 1) +
      2 * bound w.length + 1
    exact ht
  exact hle.trans (Nat.cast_le.mpr ht')

/-- `encodeSimTM` of a polynomially bounded official simulator runs in
Cook polynomial time. -/
theorem runsInPolynomialTime_encodeSim (tm : Turing.MultiTapeTM k Bool S)
    (f : List σ → Bool) (bound : ℕ → ℕ)
    (hbound : PolynomiallyBounded bound)
    (hout : ∀ w : List σ,
      (toSingleTapeTM tm).OutputsWithinTime
        (simEncode (k := k) (encWord σ w))
        (simEncodeOutput (k := k) (encBool (f w)))
        (bound w.length)) :
    RunsInPolynomialTime (encodeSimTM (σ := σ) tm) := by
  obtain ⟨c, d, hc⟩ :=
    encodeSimTimeBound_le_const_mul_succ_pow (encWordWidth σ) hbound
  obtain ⟨k', hk'⟩ := exists_cookBound_ge_const_mul_succ_pow c d
  refine (RunsInPolynomialTime_iff_forall_input
      (encodeSimTM (σ := σ) tm)).2 ⟨k', fun w => ?_⟩
  have htM := tM_encodeSim_le (tm := tm) bound w (b := f w) (hout w)
  have hpoly : encodeSimTimeBound (encWordWidth σ) bound w.length ≤
      w.length ^ k' + k' :=
    (hc w.length).trans (hk' w.length)
  exact htM.trans (Nat.cast_le.mpr hpoly)

/-- Every frontier polynomial-time language under `encWord` is in official `P`. -/
theorem mem_P_of_mem_cslibP {L : Language σ}
    (hL : L ∈ Cslib.Complexity.P (encWord σ)) :
    L ∈ P σ := by
  obtain ⟨f, hf, hdec⟩ := hL
  obtain ⟨k, State, hfin, hdecEq, tm, bound, hbound, hout⟩ :=
    toSingleTape_encWord_outputs hf
  let : Fintype State := hfin
  let : DecidableEq State := hdecEq
  refine ⟨encodeSimTM (σ := σ) tm, ?_, ?_⟩
  · exact runsInPolynomialTime_encodeSim (tm := tm) f bound hbound hout
  · ext w
    change Accepts (encodeSimTM (σ := σ) tm) w ↔ w ∈ L
    rw [hdec w]
    exact encodeSim_accepts_iff (tm := tm) w (f w) (hout w)

/-- Official `P` and frontier `P` under `encWord` contain the same languages. -/
theorem mem_P_iff_mem_cslibP {L : Language σ} :
    L ∈ P σ ↔ L ∈ Cslib.Complexity.P (encWord σ) :=
  ⟨mem_cslibP_of_mem_P, mem_P_of_mem_cslibP⟩

end Env
