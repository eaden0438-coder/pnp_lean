/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial space for TM2 machines that already run in polynomial time

A single `Turing.TM2.step` executes one finite `Stmt` through `stepAux`.
Each `push` in that statement grows one stack by one cell, so a machine
with finitely many labels has a uniform per-step stack-growth constant.
After `n` steps, every stack is at most `initial length + C * n` long.
This is the space majorant needed to interpret
`TM2ComputableInPolyTime` as a cslib `ComputableInPolyTime` certificate,
which requires an independent polynomial space bound.
-/

open Turing Turing.TM2

/-- Number of `push` constructors along any path of a TM2 statement. -/
def tm2StmtPushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => tm2StmtPushBound q + 1
  | .peek _ _ q => tm2StmtPushBound q
  | .pop _ _ q => tm2StmtPushBound q
  | .load _ q => tm2StmtPushBound q
  | .branch _ q₁ q₂ => max (tm2StmtPushBound q₁) (tm2StmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

/-- One execution of `stepAux` grows stack `k` by at most `tm2StmtPushBound q`. -/
theorem length_stk_stepAux_le {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (k : K) :
    ((stepAux q v S).stk k).length ≤ (S k).length + tm2StmtPushBound q := by
  induction q generalizing v S with
  | push k' f q ih =>
      have h := ih v (Function.update S k' (f v :: S k'))
      have hupd :
          (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
        by_cases hk : k = k'
        · subst hk; simp [Function.update_self]
        · simp [Function.update_of_ne hk]
      calc
        ((stepAux (Stmt.push k' f q) v S).stk k).length
            = ((stepAux q v (Function.update S k' (f v :: S k'))).stk k).length := by
              simp [stepAux]
          _ ≤ (Function.update S k' (f v :: S k') k).length + tm2StmtPushBound q := h
          _ ≤ (S k).length + 1 + tm2StmtPushBound q := Nat.add_le_add_right hupd _
          _ = (S k).length + tm2StmtPushBound (Stmt.push k' f q) := by
              simp [tm2StmtPushBound, Nat.add_comm, Nat.add_left_comm]
  | peek k' f q ih =>
      simpa [stepAux, tm2StmtPushBound] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      have hupd :
          (Function.update S k' (S k').tail k).length ≤ (S k).length := by
        by_cases hk : k = k'
        · subst hk
          simpa [Function.update_self, List.length_tail] using
            Nat.sub_le (S k).length 1
        · simp [Function.update_of_ne hk]
      calc
        ((stepAux (Stmt.pop k' f q) v S).stk k).length
            = ((stepAux q (f v (S k').head?)
                (Function.update S k' (S k').tail)).stk k).length := by
              simp [stepAux]
          _ ≤ (Function.update S k' (S k').tail k).length + tm2StmtPushBound q := h
          _ ≤ (S k).length + tm2StmtPushBound q := Nat.add_le_add_right hupd _
          _ = (S k).length + tm2StmtPushBound (Stmt.pop k' f q) := by
              simp [tm2StmtPushBound]
  | load a q ih =>
      simpa [stepAux, tm2StmtPushBound] using ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      cases hf : f v with
      | true =>
          have h := ih₁ v S
          calc
            ((stepAux (Stmt.branch f q₁ q₂) v S).stk k).length
                = ((stepAux q₁ v S).stk k).length := by simp [stepAux, hf]
              _ ≤ (S k).length + tm2StmtPushBound q₁ := h
              _ ≤ (S k).length + tm2StmtPushBound (Stmt.branch f q₁ q₂) :=
                Nat.add_le_add_left (Nat.le_max_left _ _) _
      | false =>
          have h := ih₂ v S
          calc
            ((stepAux (Stmt.branch f q₁ q₂) v S).stk k).length
                = ((stepAux q₂ v S).stk k).length := by simp [stepAux, hf]
              _ ≤ (S k).length + tm2StmtPushBound q₂ := h
              _ ≤ (S k).length + tm2StmtPushBound (Stmt.branch f q₁ q₂) :=
                Nat.add_le_add_left (Nat.le_max_right _ _) _
  | goto f =>
      simp [stepAux, tm2StmtPushBound]
  | halt =>
      simp [stepAux, tm2StmtPushBound]

/-- Uniform per-step push bound of a finite-control TM2 machine. -/
noncomputable def finTM2PushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  (Finset.univ : Finset tm.Λ).sup fun l => tm2StmtPushBound (tm.m l)

theorem tm2StmtPushBound_le_finTM2PushBound (tm : FinTM2) (l : tm.Λ) :
    tm2StmtPushBound (tm.m l) ≤ finTM2PushBound tm := by
  letI := tm.ΛFin
  exact Finset.le_sup (f := fun l => tm2StmtPushBound (tm.m l)) (Finset.mem_univ l)

/-- One `FinTM2.step` grows stack `k` by at most `finTM2PushBound tm`. -/
theorem length_stk_step_le (tm : FinTM2) (c : tm.Cfg) (k : tm.K)
    {c' : tm.Cfg} (h : tm.step c = some c') :
    (c'.stk k).length ≤ (c.stk k).length + finTM2PushBound tm := by
  rcases c with ⟨l, var, stk⟩
  cases l with
  | none =>
      simp [FinTM2.step, Turing.TM2.step] at h
  | some lab =>
      simp [FinTM2.step, Turing.TM2.step] at h
      have h' : (stepAux (tm.m lab) var stk : tm.Cfg) = c' :=
        Option.some_injective tm.Cfg h
      rw [← h']
      exact (length_stk_stepAux_le (tm.m lab) var stk k).trans
        (Nat.add_le_add_left (tm2StmtPushBound_le_finTM2PushBound tm lab) _)

/-- The one-step relation as an `Option` endomap, matching `EvalsTo`. -/
def finTM2StepMap (tm : FinTM2) : Option tm.Cfg → Option tm.Cfg :=
  fun c => c.bind tm.step

/-- After `n` steps, every stack is at most its initial length plus
`n * finTM2PushBound tm`. -/
theorem length_stk_iterate_step_le (tm : FinTM2) (c : tm.Cfg) (n : ℕ)
    (k : tm.K) {c' : tm.Cfg}
    (h : (finTM2StepMap tm)^[n] (some c) = some c') :
    (c'.stk k).length ≤ (c.stk k).length + n * finTM2PushBound tm := by
  induction n generalizing c' with
  | zero =>
      simp [finTM2StepMap] at h
      subst h
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at h
      cases hmid : (finTM2StepMap tm)^[n] (some c) with
      | none =>
          have : (none : Option tm.Cfg).bind tm.step = some c' := by
            simpa [hmid, finTM2StepMap] using h
          cases this
      | some cm =>
          have hstep : tm.step cm = some c' := by
            have : (some cm).bind tm.step = some c' := by
              simpa [hmid, finTM2StepMap] using h
            simpa [Option.bind] using this
          have ih' := ih (c' := cm) (by simp [hmid])
          have hst := length_stk_step_le tm cm k hstep
          calc
            (c'.stk k).length
                ≤ (cm.stk k).length + finTM2PushBound tm := hst
            _ ≤ (c.stk k).length + n * finTM2PushBound tm + finTM2PushBound tm :=
              Nat.add_le_add_right ih' _
            _ = (c.stk k).length + (n + 1) * finTM2PushBound tm := by
              ring

/-- The input stack of `initList` is the given list; every other stack is
empty. -/
theorem length_stk_initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length =
      if k = tm.k₀ then s.length else 0 := by
  dsimp [initList]
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-- Along a timed TM2 run that starts at `initList` and finishes in at most
`m` steps, every intermediate configuration has stacks of length at most
`s.length + m * finTM2PushBound tm`. -/
theorem length_stk_along_outputsInTime (tm : FinTM2)
    {s : List (tm.Γ tm.k₀)} {out : Option (List (tm.Γ tm.k₁))} {m : ℕ}
    (h : TM2OutputsInTime tm s out m) (n : ℕ) (hn : n ≤ h.steps) (k : tm.K)
    {c' : tm.Cfg}
    (hc : (finTM2StepMap tm)^[n] (some (initList tm s)) = some c') :
    (c'.stk k).length ≤ s.length + m * finTM2PushBound tm := by
  have hlen := length_stk_iterate_step_le tm (initList tm s) n k hc
  have hinit : ((initList tm s).stk k).length ≤ s.length := by
    rw [length_stk_initList]
    split_ifs <;> simp
  have hn' : n ≤ m := hn.trans h.steps_le_m
  have hmul : n * finTM2PushBound tm ≤ m * finTM2PushBound tm :=
    Nat.mul_le_mul_right _ hn'
  exact hlen.trans (Nat.add_le_add hinit hmul)
