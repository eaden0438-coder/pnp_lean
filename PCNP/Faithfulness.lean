/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.PsubsetNPSim
import Mathlib.Data.Fintype.Vector
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
Clause-level sanity facts for the official Cook environment, used by
`FAITHFULNESS.md`. These theorems do not introduce new definitions of
the environment; they record checkable consequences of the existing
ones (steps versus configurations, non-halting inputs are not accepted,
`T_M` is the maximum of `t_M` over `Σ^n`).
-/

namespace Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- If `t_M(w) = n` is finite, the computation is the finite sequence
`run 0, …, run n` (`n + 1` configurations) and the number of steps is
one less than the number of configurations. -/
theorem steps_eq_configs_sub_one (M : TuringMachine σ) (w : List σ) {n : ℕ}
    (h : tM M w = n) :
    (run M w n).IsHalting ∧
      (∀ m < n, ¬ (run M w m).IsHalting) ∧
      tM M w + 1 = ((n + 1 : ℕ) : ENat) := by
  refine ⟨(tM_le_coe_iff M w n).1 (by simp [h]), ?_, by simp [h]⟩
  intro m hm hmhalt
  have hle : tM M w ≤ (m : ENat) := (tM_le_coe_iff M w m).2 hmhalt
  have : n ≤ m := by
    rw [h] at hle
    exact Nat.cast_le.mp hle
  exact Nat.lt_le_asymm hm this

/-- A computation that never halts is not an accepting computation.
Cook's language machines have no other form of output. -/
theorem not_Accepts_of_tM_eq_top (M : TuringMachine σ) (w : List σ)
    (h : tM M w = ⊤) : ¬ Accepts M w := by
  rintro ⟨n, hn⟩
  exact (tM_eq_top_iff M w).1 h n (isHalting_of_accept M _ hn)

/-- Every individual running time on inputs of length `n` is at most `T_M(n)`. -/
theorem tM_le_TM (M : TuringMachine σ) (w : List σ) :
    tM M w ≤ TM M w.length :=
  (TM_le_iff M w.length (TM M w.length)).1 le_rfl w rfl

/-- When `Σ^n` is nonempty, `T_M(n)` is attained: it is the maximum of
`t_M(w)` over strings of length `n`. -/
theorem exists_word_tM_eq_TM (M : TuringMachine σ) {n : ℕ}
    (hw : ∃ w : List σ, w.length = n) :
    ∃ w : List σ, w.length = n ∧ tM M w = TM M n := by
  let S : Set ENat := tM M '' {w : List σ | w.length = n}
  have hne : S.Nonempty := by
    rcases hw with ⟨w, hw⟩
    exact ⟨tM M w, w, hw, rfl⟩
  have hfin : S.Finite := by
    have hdom : {w : List σ | w.length = n}.Finite := by
      have hrange : {w : List σ | w.length = n} =
          Set.range (fun v : List.Vector σ n => v.val) := by
        ext w
        constructor
        · intro hw
          exact ⟨⟨w, hw⟩, rfl⟩
        · rintro ⟨v, rfl⟩
          exact v.property
      rw [hrange]
      exact Set.finite_range _
    exact hdom.image _
  have hmem : sSup S ∈ S := hne.csSup_mem hfin
  rcases hmem with ⟨w, hwlen, hwval⟩
  exact ⟨w, hwlen, hwval⟩

end Env
