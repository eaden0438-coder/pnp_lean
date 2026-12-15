/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import CslibFrontier.Computability.Complexity.Classes.P
import PCNPBridge.CookConfigStep
import PCNPBridge.Classes

/-!
# Official polynomial-time languages are in frontier `P`

Iterating `stepRaw` for the official Cook bound `n^k + k` is polynomial
time, and the resulting accept-bit is a `ComputableInPolyTime` decider
for `acceptedLanguage M` under `encWord`. Consequently every language
in `Env.P σ` lies in `Cslib.Complexity.P (encWord σ)`.

The converse membership, and the NP analogue, are not claimed here.
-/

namespace Env

open Cslib.Encoding
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {σ : Type} [DecidableEq σ] [Fintype σ]
variable {M : TuringMachine σ}

theorem iterate_stepRaw_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun w : List σ => (stepRaw M)^[w.length ^ k + k] (initRaw M w))
      (encWord σ) (encRawConfig M) :=
  iterate_of_bounded_growth (cookBound_unary k) initRaw_polyTime stepRaw_polyTime
    (growth := 4 * encWordWidth M.Γ) length_encRawConfig_stepRaw_le

/-- Accept/reject bit obtained by simulating `M` for the official Cook
bound of exponent `k`. -/
def acceptBit (M : TuringMachine σ) (k : ℕ) (w : List σ) : Bool :=
  decide (((stepRaw M)^[w.length ^ k + k] (initRaw M w)).state = M.qaccept)

theorem acceptBit_polyTime (k : ℕ) :
    ComputableInPolyTime (acceptBit M k) (encWord σ) encBool :=
  (of_finite (encIn := encFintype M.Q) (encOut := encBool)
      (fun q => decide (q = M.qaccept))).comp
    (rawConfig_state_polyTime.comp (iterate_stepRaw_polyTime k))

/-- Extra official steps after the first halt do not change the raw configuration. -/
theorem stepRaw_iterate_ge (w : List σ) {t T : ℕ}
    (ht : tM M w = t) (hle : t ≤ T) :
    (stepRaw M)^[T] (initRaw M w) = (stepRaw M)^[t] (initRaw M w) := by
  have hhalt : (run M w t).IsHalting := (first_halt_of_tM_eq (M := M) (w := w) ht).1
  have hT : T = t + (T - t) := (Nat.add_sub_of_le hle).symm
  have hstab : run M w T = run M w t := by
    rw [hT, run_stable_of_halting M w t (T - t) hhalt]
  rw [← ofOfficial_run, ← ofOfficial_run, hstab]

theorem accepts_iff_acceptBit {k : ℕ}
    (hk : ∀ w, tM M w ≤ ((w.length ^ k + k : ℕ) : ENat)) (w : List σ) :
    Accepts M w ↔ acceptBit M k w = true := by
  have hne : tM M w ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hk w)
  obtain ⟨t, ht⟩ := exists_nat_tM_of_ne_top hne
  have hle : t ≤ w.length ^ k + k := by
    have : tM M w ≤ ((w.length ^ k + k : ℕ) : ENat) := hk w
    rw [ht] at this
    exact Nat.cast_le.mp this
  have hstay := stepRaw_iterate_ge (M := M) w ht hle
  have hacc := accepts_iff_stepRaw_state (M := M) w ht
  simp [acceptBit, hstay, hacc]

/-- Every official polynomial-time language is in frontier `P` under `encWord`. -/
theorem mem_cslibP_of_mem_P {L : Language σ} (hL : L ∈ P σ) :
    L ∈ Cslib.Complexity.P (encWord σ) := by
  obtain ⟨M, hpoly, hlang⟩ := hL
  obtain ⟨k, hk⟩ := tM_le_cookBound_of_runsInPolynomialTime hpoly
  refine ⟨acceptBit M k, acceptBit_polyTime k, ?_⟩
  intro w
  rw [← hlang]
  exact accepts_iff_acceptBit (M := M) hk w

end Env
