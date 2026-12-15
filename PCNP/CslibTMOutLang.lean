/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.CslibTMPost
import PCNP.PolyBound

/-!
# Official accept/reject bit and polynomial Outputs bounds

This file packages the `toCslibOutTM` postamble for polynomial-time Cook
machines: the first official halt time is finite, the parked output bit is
exactly the official accept/reject bit, and official `OutputsWithinTime`
holds under the Cook bound `n^k + k`.

No frontier class is named here.
-/

namespace Env

open Relation

variable {σ : Type} [DecidableEq σ] [Fintype σ]

theorem outBit_eq_true_iff (M : TuringMachine σ) (q : M.Q) :
    outBit M q = true ↔ q = M.qaccept := by
  simp [outBit]

theorem exists_nat_tM_of_ne_top {M : TuringMachine σ} {w : List σ}
    (h : tM M w ≠ ⊤) : ∃ t : ℕ, tM M w = t := by
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp h
  exact ⟨t, ht.symm⟩

theorem first_halt_of_tM_eq {M : TuringMachine σ} {w : List σ} {t : ℕ}
    (h : tM M w = t) :
    (run M w t).IsHalting ∧ ∀ k < t, ¬ (run M w k).IsHalting := by
  refine ⟨(tM_le_coe_iff M w t).1 (by simp [h]), ?_⟩
  intro k hk hkhalt
  have hle : tM M w ≤ (k : ENat) := (tM_le_coe_iff M w k).2 hkhalt
  have : t ≤ k := by
    rw [h] at hle
    exact Nat.cast_le.mp hle
  exact Nat.lt_le_asymm hk this

theorem accepts_iff_final_qaccept {M : TuringMachine σ} {w : List σ} {t : ℕ}
    (ht : (run M w t).IsHalting)
    (hle : ∀ k < t, ¬ (run M w k).IsHalting) :
    Accepts M w ↔ (run M w t).state = M.qaccept := by
  constructor
  · rintro ⟨n, hn⟩
    have hnHalt : (run M w n).IsHalting := isHalting_of_accept M _ hn
    have htle : t ≤ n := by
      by_contra hlt
      exact hle n (Nat.lt_of_not_ge hlt) hnHalt
    have hstable := run_stable_of_halting M w t (n - t) ht
    have : t + (n - t) = n := Nat.add_sub_of_le htle
    rw [this] at hstable
    rw [← hstable]
    exact hn
  · intro hacc
    exact ⟨t, hacc⟩

theorem accepts_iff_outBit {M : TuringMachine σ} {w : List σ} {t : ℕ}
    (ht : (run M w t).IsHalting)
    (hle : ∀ k < t, ¬ (run M w k).IsHalting) :
    Accepts M w ↔ outBit M (run M w t).state = true := by
  rw [accepts_iff_final_qaccept ht hle, outBit_eq_true_iff]

theorem encodeInput_length (M : TuringMachine σ) (w : List σ) :
    (encodeInput M w).length = w.length := by
  simp [encodeInput, List.length_map]

theorem outBound_mono {t t' n : ℕ} (h : t ≤ t') :
    outBound t n ≤ outBound t' n := by
  unfold outBound
  omega

/-- A polynomial-time Cook machine produces its official accept/reject bit
as a cslib `OutputsWithinTime` value, within `outBound` of the Cook bound. -/
theorem toCslibOut_outputsWithinTime_of_poly {M : TuringMachine σ}
    (hM : RunsInPolynomialTime M) (w : List σ) :
    ∃ k t : ℕ, t ≤ w.length ^ k + k ∧
      (run M w t).IsHalting ∧
      (∀ j < t, ¬ (run M w j).IsHalting) ∧
      (Accepts M w ↔ outBit M (run M w t).state = true) ∧
      (toCslibOutTM M).OutputsWithinTime
        (encodeInput M w)
        [Sum.inr (outBit M (run M w t).state)]
        (outBound (w.length ^ k + k) w.length) := by
  obtain ⟨k, hk⟩ := tM_le_cookBound_of_runsInPolynomialTime hM
  have hne : tM M w ≠ ⊤ := tM_ne_top_of_runsInPolynomialTime hM w
  obtain ⟨t, htM⟩ := exists_nat_tM_of_ne_top hne
  have hfirst := first_halt_of_tM_eq (M := M) (w := w) htM
  rcases hfirst with ⟨hhalt, hle⟩
  have htBound : t ≤ w.length ^ k + k := by
    have : tM M w ≤ ((w.length ^ k + k : ℕ) : ENat) := hk w
    rw [htM] at this
    exact Nat.cast_le.mp this
  have hout := toCslibOut_outputsWithinTime M w t hhalt hle
  refine ⟨k, t, htBound, hhalt, hle, accepts_iff_outBit hhalt hle, ?_⟩
  exact RelatesWithinSteps.mono (outBound_mono htBound) hout

end Env
