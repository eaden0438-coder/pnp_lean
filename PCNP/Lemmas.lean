/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.Environment
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.ENat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
Internal consequences of Cook's definitions, still only about the official
environment: no compression, no cycle, and no `𝒞`.
-/

namespace Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- Once a computation has halted, later times return the same configuration. -/
theorem run_stable_of_halting (M : TuringMachine σ) (w : List σ) (n k : ℕ)
    (h : (run M w n).IsHalting) : run M w (n + k) = run M w n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, run]
      simp [ih, h]

/-- If the machine is in the accepting state, the configuration is halting. -/
theorem isHalting_of_accept (M : TuringMachine σ) (c : Config M)
    (h : c.state = M.qaccept) : c.IsHalting :=
  Or.inl h

/--
Cook's `T_M(n) ≤ B` if and only if `t_M(w) ≤ B` for every input of length `n`.
-/
theorem TM_le_iff (M : TuringMachine σ) (n : ℕ) (B : ENat) :
    TM M n ≤ B ↔ ∀ w : List σ, w.length = n → tM M w ≤ B := by
  unfold TM
  rw [sSup_le_iff]
  constructor
  · intro h w hw
    exact h _ ⟨w, hw, rfl⟩
  · intro h y hy
    rcases hy with ⟨w, hw, rfl⟩
    exact h w hw

/--
Cook's polynomial-time clause `∃ k, ∀ n, T_M(n) ≤ n^k + k` is equivalent
to the same bound on every individual input: `∃ k, ∀ w, t_M(w) ≤ |w|^k + k`.
-/
theorem RunsInPolynomialTime_iff_forall_input (M : TuringMachine σ) :
    RunsInPolynomialTime M ↔
      ∃ k : ℕ, ∀ w : List σ, tM M w ≤ ((w.length ^ k + k : ℕ) : ENat) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun w => ?_⟩
    exact (TM_le_iff M w.length _).1 (hk w.length) w rfl
  · rintro ⟨k, hk⟩
    refine ⟨k, fun n => (TM_le_iff M n _).2 ?_⟩
    intro w hw
    simpa [hw] using hk w

/-- The set of halt times is empty if and only if `t_M(w) = ∞`. -/
theorem tM_eq_top_iff (M : TuringMachine σ) (w : List σ) :
    tM M w = ⊤ ↔ ∀ n : ℕ, ¬ (run M w n).IsHalting := by
  constructor
  · intro h n hn
    have mem : (n : ENat) ∈ (fun n : ℕ => (n : ENat)) '' {n : ℕ | (run M w n).IsHalting} :=
      ⟨n, hn, rfl⟩
    have le : tM M w ≤ (n : ENat) := by
      unfold tM
      exact sInf_le mem
    rw [h] at le
    exact (not_le_of_gt (ENat.natCast_lt_top n)) le
  · intro h
    unfold tM
    simp [h]

/-- A language is in `P` exactly when it is the accepted language of some
polynomial-time machine with the same input alphabet. -/
theorem InP_iff {L : Language σ} :
    InP L ↔ ∃ M : TuringMachine σ, RunsInPolynomialTime M ∧ acceptedLanguage M = L :=
  Iff.rfl

/-- A language is in `NP` exactly when Cook's verifier clause holds. -/
theorem InNP_iff {L : Language σ} :
    InNP L ↔
      ∃ (k : ℕ) (σ₁ : Type) (_ : DecidableEq σ₁) (_ : Fintype σ₁)
        (R : List σ → List σ₁ → Prop),
          IsPolynomialTimeCheckingRelation R ∧
            ∀ w : List σ, w ∈ L ↔ ∃ y : List σ₁, y.length ≤ w.length ^ k ∧ R w y :=
  Iff.rfl

/-- The official problem is class equality of `P` and `NP` on every alphabet
of size at least two. -/
theorem PeqNP_iff :
    PeqNP ↔
      ∀ (σ : Type) [DecidableEq σ] [Fintype σ],
        1 < Fintype.card σ → P σ = NP σ :=
  Iff.rfl

/-- The same statement, written with membership. -/
theorem PeqNP_iff_mem :
    PeqNP ↔
      ∀ (σ : Type) [DecidableEq σ] [Fintype σ],
        1 < Fintype.card σ → ∀ L : Language σ, InP L ↔ InNP L := by
  refine ⟨fun h σ _ _ hσ L => ?_, fun h σ _ _ hσ => ?_⟩
  · have := h σ hσ
    simp [InP, InNP, this]
  · ext L
    exact h σ hσ L

/-- The initial segment of `w#y` before `#` is the tagged copy of `w`. -/
theorem checkWord_takeWhile_sep {σ' σ₁ : Type} [DecidableEq (CheckAlpha σ' σ₁)]
    (w : List σ') (y : List σ₁) :
    (checkWord w y).takeWhile (fun x => !decide (x = CheckAlpha.sep)) =
      w.map CheckAlpha.inl := by
  unfold checkWord
  induction w with
  | nil => simp
  | cons a w ih =>
      simp [List.takeWhile]

/-- The suffix of `w#y` after `#` is the tagged copy of `y`. -/
theorem checkWord_drop_sep {σ' σ₁ : Type} (w : List σ') (y : List σ₁) :
    (checkWord w y).drop (w.length + 1) = y.map CheckAlpha.inr := by
  unfold checkWord
  simp [List.drop_append, List.drop_succ_cons]

/-- Tagged input symbols decode back to the original string. -/
theorem filterMap_inl_map {σ' : Type} {σ₁ : Type} (w : List σ') :
    (w.map (CheckAlpha.inl : σ' → CheckAlpha σ' σ₁)).filterMap
        (fun
          | .inl s => some s
          | _ => none) = w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- Tagged certificate symbols decode back to the original string. -/
theorem filterMap_inr_map {σ' : Type} {σ₁ : Type} (y : List σ₁) :
    (y.map (CheckAlpha.inr : σ₁ → CheckAlpha σ' σ₁)).filterMap
        (fun
          | .inr t => some t
          | _ => none) = y := by
  induction y with
  | nil => simp
  | cons a y ih => simp [ih]

/-- `w#y` determines `w` and `y` uniquely. This is why we took `#` outside
both alphabets. -/
theorem checkWord_injective {σ' σ₁ : Type}
    {w w' : List σ'} {y y' : List σ₁}
    (h : checkWord w y = checkWord w' y') : w = w' ∧ y = y' := by
  classical
  have hw :
      w.map (CheckAlpha.inl : σ' → CheckAlpha σ' σ₁) =
      w'.map (CheckAlpha.inl : σ' → CheckAlpha σ' σ₁) := by
    rw [← checkWord_takeWhile_sep (σ₁ := σ₁) w y,
        ← checkWord_takeWhile_sep (σ₁ := σ₁) w' y', h]
  have hwl : w = w' := by
    have := congrArg
      (fun z : List (CheckAlpha σ' σ₁) => z.filterMap (fun
        | .inl s => some s
        | _ => none)) hw
    simpa [filterMap_inl_map] using this
  subst hwl
  have hy :
      y.map (CheckAlpha.inr : σ₁ → CheckAlpha σ' σ₁) =
      y'.map (CheckAlpha.inr : σ₁ → CheckAlpha σ' σ₁) := by
    rw [← checkWord_drop_sep (σ₁ := σ₁) w y,
        ← checkWord_drop_sep (σ₁ := σ₁) w y', h]
  have hyl : y = y' := by
    have := congrArg
      (fun z : List (CheckAlpha σ' σ₁) => z.filterMap (fun
        | .inr t => some t
        | _ => none)) hy
    simpa [filterMap_inr_map] using this
  exact ⟨rfl, hyl⟩

end Env
