/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Foundation.FirstOrder.SetTheory.Universe
import PCNPStep2.OmegaArith

/-!
# The isomorphism `ω ≅ ℕ` in `Universe`

`Universe.ofNat` (defined by iterated `insert`) coincides with the
`SetTheory.ofNat` coercion, and `Universe.omega` coincides with the
Zermelo set `ω`. Consequently every element of `ω` in `Universe` is a
standard numeral, and the arithmetic operations of `OmegaArith` on
those numerals are the images of `ℕ` operations.
-/

open FFL.FirstOrder
open FFL.FirstOrder.SetTheory

universe u

namespace PCNPStep2

lemma universe_empty_eq : Universe.empty.{u} = (∅ : Universe.{u}) := by
  refine mem_ext_iff.mpr fun z => ?_
  constructor
  · intro hz
    exact (Universe.mem_empty_iff (x := z) hz).elim
  · intro hz
    exact (not_mem_empty hz).elim

lemma universe_insert_eq (x y : Universe.{u}) :
    x.insert y = (insert x y : Universe.{u}) := by
  refine mem_ext_iff.mpr fun z => ?_
  simp [Universe.mem_insert_iff, mem_insert]

lemma universe_ofNat_eq_cast (n : ℕ) :
    Universe.ofNat n = (n : Universe.{u}) := by
  induction n with
  | zero =>
    simp [Universe.ofNat, universe_empty_eq, zero_def]
  | succ n ih =>
    simp [Universe.ofNat, universe_insert_eq, ih, num_succ_def, SetTheory.succ]

lemma universe_omega_isInductive : IsInductive (Universe.omega.{u}) :=
  ⟨by
      simpa [universe_empty_eq] using Universe.empty_mem_omega,
    fun y hy => by
      have : y.insert y ∈ Universe.omega.{u} := Universe.omega_succ hy
      rwa [universe_insert_eq, ← SetTheory.succ] at this⟩

lemma universe_omega_eq_ω : Universe.omega.{u} = (ω : Universe.{u}) := by
  refine mem_ext_iff.mpr fun x => ?_
  constructor
  · intro hx
    have : ∃ n : ℕ, Universe.ofNat n = x := by
      simpa [Universe.omega, Universe.mem_mk, Set.mem_range] using hx
    obtain ⟨n, rfl⟩ := this
    rw [universe_ofNat_eq_cast]
    exact ofNat_mem_ω n
  · intro hx
    exact universe_omega_isInductive.ω_subset x hx

/-- Every element of `ω` in `Universe` is a standard von Neumann
numeral. This is the Universe-specific half of the isomorphism (an
arbitrary model of `𝗭` may have nonstandard elements of `ω`). -/
lemma mem_ω_iff_exists_universe_ofNat (x : Universe.{u}) :
    x ∈ (ω : Universe.{u}) ↔ ∃ n : ℕ, x = Universe.ofNat n := by
  rw [← universe_omega_eq_ω]
  simp [Universe.omega, Universe.mem_mk, Set.mem_range, eq_comm]

lemma mem_ω_iff_exists_cast (x : Universe.{u}) :
    x ∈ (ω : Universe.{u}) ↔ ∃ n : ℕ, x = (n : Universe.{u}) := by
  rw [mem_ω_iff_exists_universe_ofNat]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, universe_ofNat_eq_cast n⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, (universe_ofNat_eq_cast n).symm⟩

lemma universe_ofNat_injective :
    Function.Injective (Universe.ofNat : ℕ → Universe.{u}) := by
  intro m n h
  apply ofNat_injective (V := Universe.{u})
  simpa [universe_ofNat_eq_cast] using h

lemma universe_ofNat_mem_iff {m n : ℕ} :
    (Universe.ofNat m : Universe.{u}) ∈ (Universe.ofNat n : Universe.{u}) ↔ m < n := by
  have h := ofNat_mem_ofNat_iff (V := Universe.{u}) (m := m) (n := n)
  rw [universe_ofNat_eq_cast m, universe_ofNat_eq_cast n]
  exact h

lemma universe_add_ofNat (m n : ℕ) :
    add (Universe.ofNat m : Universe.{u}) (Universe.ofNat n) =
      Universe.ofNat (m + n) := by
  simpa only [universe_ofNat_eq_cast] using add_ofNat (V := Universe.{u}) m n

lemma universe_mul_ofNat (m n : ℕ) :
    mul (Universe.ofNat m : Universe.{u}) (Universe.ofNat n) =
      Universe.ofNat (m * n) := by
  simpa only [universe_ofNat_eq_cast] using mul_ofNat (V := Universe.{u}) m n

end PCNPStep2
