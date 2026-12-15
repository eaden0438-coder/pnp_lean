/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.Lemmas
import PCNP.PsubsetNPSim

/-!
A trivial official Cook machine that accepts every input in one step.
Used only as a sanity instance of `Env.TuringMachine`, `RunsInPolynomialTime`,
and membership of its language in `Env.P`.
-/

namespace Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- Three official states: start, accept, reject. -/
def acceptAllQ : Type := Fin 3

/-- A machine that, from `q₀` on any scanned symbol, prints the blank,
moves right, and enters `q_accept`. Every input is accepted in one step. -/
def acceptAll : TuringMachine σ where
  Γ := Option σ
  Q := Fin 3
  embed := ⟨some, Option.some_injective σ⟩
  blank := none
  blank_not_input := fun s h => by
    exact (Option.some_ne_none s h)
  q0 := 0
  qaccept := 1
  qreject := 2
  accept_ne_reject := by
    intro h
    cases h
  δ := fun _q _s => (1, none, Dir.right)

theorem acceptAll_q0 : (acceptAll : TuringMachine σ).q0 = (0 : Fin 3) :=
  rfl

theorem acceptAll_qaccept : (acceptAll : TuringMachine σ).qaccept = (1 : Fin 3) :=
  rfl

theorem acceptAll_qreject : (acceptAll : TuringMachine σ).qreject = (2 : Fin 3) :=
  rfl

theorem acceptAll_init_state (w : List σ) :
    (init (acceptAll : TuringMachine σ) w).state = (0 : Fin 3) := by
  unfold init acceptAll
  split <;> rfl

theorem acceptAll_init_not_halting (w : List σ) :
    ¬ (run (acceptAll : TuringMachine σ) w 0).IsHalting := by
  intro h
  have hs : (run (acceptAll : TuringMachine σ) w 0).state = (0 : Fin 3) := by
    simpa [run] using acceptAll_init_state w
  have hhalt : (acceptAll : TuringMachine σ).IsHaltingState (0 : Fin 3) := by
    simpa [Config.IsHalting, hs] using h
  unfold TuringMachine.IsHaltingState acceptAll at hhalt
  rcases hhalt with h | h
  · exact Fin.zero_ne_one h
  · have : (0 : Fin 3) ≠ 2 := by intro h'; cases h'
    exact this h

theorem acceptAll_delta (q : (acceptAll : TuringMachine σ).Q)
    (s : (acceptAll : TuringMachine σ).Γ) :
    (acceptAll : TuringMachine σ).δ q s = ((1 : Fin 3), none, Dir.right) :=
  rfl

theorem acceptAll_run_one_state (w : List σ) :
    (run (acceptAll : TuringMachine σ) w 1).state =
      (acceptAll : TuringMachine σ).qaccept := by
  simp [run, Config.IsHalting, TuringMachine.IsHaltingState, acceptAll, init,
    step, applyDelta]
  split <;> try rfl
  all_goals
    simp
    split <;> rfl

theorem acceptAll_run_one_halting (w : List σ) :
    (run (acceptAll : TuringMachine σ) w 1).IsHalting := by
  unfold Config.IsHalting TuringMachine.IsHaltingState
  exact Or.inl (acceptAll_run_one_state w)

theorem acceptAll_tM (w : List σ) :
    tM (acceptAll : TuringMachine σ) w ≤ (1 : ℕ) :=
  (tM_le_coe_iff (acceptAll : TuringMachine σ) w 1).2
    (acceptAll_run_one_halting w)

theorem acceptAll_TM (n : ℕ) :
    TM (acceptAll : TuringMachine σ) n ≤ (1 : ℕ) :=
  (TM_le_iff (acceptAll : TuringMachine σ) n 1).2 fun _w _hw =>
    acceptAll_tM _

/-- The machine is bounded by Cook's `n^1 + 1`. -/
theorem acceptAll_TM_le_pow_one (n : ℕ) :
    TM (acceptAll : TuringMachine σ) n ≤ ((n ^ 1 + 1 : ℕ) : ENat) := by
  have h1 : (1 : ℕ) ≤ n ^ 1 + 1 := by
    have : 0 ≤ n ^ 1 := Nat.zero_le _
    omega
  exact (acceptAll_TM n).trans (ENat.natCast_le_natCast.mpr h1)

theorem acceptAll_runsInPolynomialTime :
    RunsInPolynomialTime (acceptAll : TuringMachine σ) :=
  ⟨1, acceptAll_TM_le_pow_one⟩

theorem acceptAll_accepts (w : List σ) :
    Accepts (acceptAll : TuringMachine σ) w :=
  ⟨1, acceptAll_run_one_state w⟩

theorem acceptedLanguage_acceptAll :
    acceptedLanguage (acceptAll : TuringMachine σ) = (Set.univ : Language σ) := by
  ext w
  constructor
  · intro
    trivial
  · intro
    exact acceptAll_accepts w

/-- The language of all strings over `σ` is in official `Env.P`. -/
theorem univ_mem_P : (Set.univ : Language σ) ∈ P σ :=
  ⟨acceptAll, acceptAll_runsInPolynomialTime, acceptedLanguage_acceptAll⟩

end Env
