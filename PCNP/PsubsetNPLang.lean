/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.PsubsetNPSim
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Language and time of `verifierTM`; `P ⊆ NP`

Ill-formed inputs to `verifierTM M` are rejected in at most `|z| + 2`
steps. Combined with the well-formed simulation already proved in
`PsubsetNPSim`, this identifies the language of the verifier with
Cook's checking language for `R(w, y) := (y = [] ∧ Accepts M w)`, and
gives a polynomial time bound, hence `Env.P_subset_NP`.
-/

namespace Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-! ### Classification of inputs -/

/-- True precisely on the `inl` constructor. -/
def isInl : CheckAlpha σ Unit → Bool
  | .inl _ => true
  | _ => false

theorem isInl_iff (x : CheckAlpha σ Unit) :
    isInl x = true ↔ ∃ a, x = .inl a := by
  cases x <;> simp [isInl]

theorem isInl_false_iff (x : CheckAlpha σ Unit) :
    isInl x = false ↔ ∀ a, x ≠ .inl a := by
  cases x <;> simp [isInl]

/-- First index that is not `.inl`, or `z.length` if every symbol is `.inl`. -/
def firstNonInl (z : List (CheckAlpha σ Unit)) : ℕ :=
  z.findIdx (fun x => !isInl x)

theorem firstNonInl_le_length (z : List (CheckAlpha σ Unit)) :
    firstNonInl z ≤ z.length :=
  List.findIdx_le_length

theorem firstNonInl_all_inl (z : List (CheckAlpha σ Unit)) {j : ℕ}
    (hj : j < firstNonInl z) :
    ∃ a, z[j]'(hj.trans_le (firstNonInl_le_length z)) = .inl a := by
  have h := List.not_of_lt_findIdx (p := fun x => !isInl x) hj
  have : isInl (z[j]'(hj.trans_le (firstNonInl_le_length z))) = true := by
    simpa using h
  exact (isInl_iff _).1 this

theorem firstNonInl_eq_length_iff (z : List (CheckAlpha σ Unit)) :
    firstNonInl z = z.length ↔ ∀ x ∈ z, ∃ a, x = .inl a := by
  unfold firstNonInl
  rw [List.findIdx_eq_length]
  constructor
  · intro h x hx
    have := h x hx
    have : isInl x = true := by simpa using this
    exact (isInl_iff x).1 this
  · intro h x hx
    have : isInl x = true := (isInl_iff x).2 (h x hx)
    simp [this]

theorem firstNonInl_get {z : List (CheckAlpha σ Unit)}
    (h : firstNonInl z < z.length) :
    ∀ a, z[firstNonInl z] ≠ .inl a := by
  have hp : (!isInl (z[firstNonInl z])) = true :=
    List.findIdx_getElem (p := fun x => !isInl x) (w := h)
  intro a ha
  rw [ha] at hp
  simp [isInl] at hp

theorem firstNonInl_sep_or_inr {z : List (CheckAlpha σ Unit)}
    (h : firstNonInl z < z.length) :
    z[firstNonInl z] = CheckAlpha.sep ∨
      ∃ u, z[firstNonInl z] = CheckAlpha.inr u := by
  have hnot := firstNonInl_get (z := z) h
  revert hnot
  cases z[firstNonInl z] with
  | inl a =>
      intro hnot
      exact (hnot a rfl).elim
  | inr u =>
      intro _
      exact Or.inr ⟨u, rfl⟩
  | sep =>
      intro _
      exact Or.inl rfl

/-- Decode a list known to consist only of `.inl` symbols. -/
def decodeInls (xs : List (CheckAlpha σ Unit)) : List σ :=
  xs.filterMap fun
    | .inl a => some a
    | _ => none

theorem map_inl_decodeInls (xs : List (CheckAlpha σ Unit))
    (h : ∀ x ∈ xs, ∃ a, x = .inl a) :
    xs = (decodeInls xs).map CheckAlpha.inl := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rcases h x (by simp) with ⟨a, rfl⟩
      have ih' := ih (fun y hy => h y (by simp [hy]))
      change CheckAlpha.inl a :: xs =
        (decodeInls (CheckAlpha.inl a :: xs)).map CheckAlpha.inl
      have hdec : decodeInls (CheckAlpha.inl a :: xs) = a :: decodeInls xs :=
        rfl
      rw [hdec, List.map_cons]
      exact congrArg (List.cons _) ih' 

theorem firstNonInl_emptyCert (w : List σ) :
    firstNonInl (emptyCert w) = w.length := by
  rw [emptyCert_eq]
  unfold firstNonInl
  rw [List.findIdx_append]
  have hmap :
      (w.map (CheckAlpha.inl : σ → CheckAlpha σ Unit)).findIdx
        (fun x => !isInl x) =
        w.length := by
    have hlen :
        (w.map (CheckAlpha.inl : σ → CheckAlpha σ Unit)).length = w.length :=
      List.length_map _
    rw [← hlen, List.findIdx_eq_length]
    intro x hx
    rcases List.mem_map.1 hx with ⟨a, _, rfl⟩
    simp [isInl]
  rw [hmap]
  have : ¬ (w.length < (w.map (CheckAlpha.inl : σ → CheckAlpha σ Unit)).length) := by
    simp
  rw [ite_eq_right this, List.findIdx_singleton]
  simp [isInl]

theorem take_firstNonInl_all_inl (z : List (CheckAlpha σ Unit)) :
    ∀ x ∈ z.take (firstNonInl z), ∃ a, x = .inl a := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hj' : j < firstNonInl z := by
    simpa [List.length_take, Nat.min_eq_left (firstNonInl_le_length z)] using hj
  have ⟨a, ha⟩ := firstNonInl_all_inl z hj'
  refine ⟨a, ?_⟩
  rw [List.getElem_take]
  exact ha


theorem mem_take_le {α : Type*} {l : List α} {m n : ℕ} {x : α}
    (hx : x ∈ l.take m) (h : m ≤ n) : x ∈ l.take n := by
  have : l.take m = (l.take n).take m := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [this] at hx
  exact List.mem_of_mem_take hx

theorem eq_emptyCert_iff (z : List (CheckAlpha σ Unit)) :
    (∃ w, z = emptyCert w) ↔
      ∃ hi : firstNonInl z < z.length,
        z[firstNonInl z] = CheckAlpha.sep ∧ firstNonInl z + 1 = z.length := by
  constructor
  · rintro ⟨w, rfl⟩
    have hlen : firstNonInl (emptyCert w) < (emptyCert w).length := by
      rw [firstNonInl_emptyCert, emptyCert_length]
      omega
    refine ⟨hlen, ?_, ?_⟩
    · have hidx :
          (emptyCert w)[w.length]'(by rw [emptyCert_length]; omega) =
            CheckAlpha.sep := by
        simp [emptyCert_eq, List.getElem_append_right]
      -- Transport the index along `firstNonInl (emptyCert w) = w.length`.
      convert hidx
      exact firstNonInl_emptyCert w
    · rw [firstNonInl_emptyCert, emptyCert_length]
  · rintro ⟨hi, hsep, hend⟩
    let w := decodeInls (z.take (firstNonInl z))
    refine ⟨w, ?_⟩
    have htake : z.take (firstNonInl z) = w.map CheckAlpha.inl :=
      map_inl_decodeInls _ (take_firstNonInl_all_inl z)
    have hdrop :
        z.drop (firstNonInl z) = [CheckAlpha.sep] := by
      have hcons :
          z.drop (firstNonInl z) =
            z[firstNonInl z] :: z.drop (firstNonInl z + 1) :=
        List.drop_eq_getElem_cons hi
      have hnil : z.drop (firstNonInl z + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      rw [hcons, hsep, hnil]
    rw [emptyCert_eq, ← List.take_append_drop (firstNonInl z) z, htake, hdrop]

/-! ### Generic scan of a prefix of `inl` symbols -/

theorem init_verifierTM (M : TuringMachine σ) (z : List (CheckAlpha σ Unit)) :
    (init (verifierTM M) z).state = .scan ∧
    (init (verifierTM M) z).leftRev = [] ∧
    (init (verifierTM M) z).right =
      if hz : z = [] then [(verifierTM M).blank]
      else z.map (verifierTM M).embed := by
  unfold init
  split_ifs with hz
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem step_scan_sep_cont (M : TuringMachine σ) (c : Config (verifierTM M))
    (hnh : ¬ c.IsHalting)
    (hs : c.state = .scan)
    (hsym : c.scanned = (verifierTM M).embed .sep)
    (htail : c.right.tail ≠ []) :
    step (verifierTM M) c hnh =
      { leftRev := (verifierTM M).embed .sep :: c.leftRev
        state := .afterSep
        right := c.right.tail
        right_ne := htail } := by
  have hδ : (verifierTM M).δ c.state c.scanned =
      (.afterSep, (verifierTM M).embed .sep, .right) := by
    rw [hs, hsym, show (verifierTM M).δ = verifierDelta M from rfl]
    rfl
  rw [step_eq_applyDelta, hδ]
  exact applyDelta_right (M := verifierTM M) c htail

theorem isHalting_of_reject {τ : Type} [DecidableEq τ] [Fintype τ]
    (M : TuringMachine τ) (c : Config M)
    (h : c.state = M.qreject) : c.IsHalting :=
  Or.inr h

/-- After `k ≤ |z|` steps of scanning a prefix of only `inl` symbols, the
machine is still in `scan`, the written tape is the embedded input, and
the head is on the `k`-th symbol (or a fresh blank if `k = |z|`). -/
theorem run_scan_inls (M : TuringMachine σ) (z : List (CheckAlpha σ Unit)) :
    ∀ k, k ≤ z.length →
      (∀ x ∈ z.take k, ∃ s, x = .inl s) →
      (run (verifierTM M) z k).state = .scan ∧
      (run (verifierTM M) z k).leftRev =
        ((z.take k).map (verifierTM M).embed).reverse ∧
      (run (verifierTM M) z k).right =
        if k = z.length then [(verifierTM M).blank]
        else (z.drop k).map (verifierTM M).embed := by
  intro k
  induction k with
  | zero =>
      intro _ _
      obtain ⟨hs, hl, hr⟩ := init_verifierTM M z
      have h0 : run (verifierTM M) z 0 = init (verifierTM M) z := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [h0]; exact hs
      · rw [h0, hl]
        rfl
      · by_cases hz : z = []
        · subst hz
          rw [h0, ite_eq_left (by rfl)]
          simpa using hr
        · have hne : (0 : ℕ) ≠ z.length :=
            Nat.ne_of_lt (List.length_pos_of_ne_nil hz)
          rw [ite_eq_right hne, List.drop_zero, h0]
          simpa [hz] using hr
  | succ k ih =>
      intro hk hall
      have hk' : k ≤ z.length := Nat.le_of_succ_le hk
      have hk_lt : k < z.length := Nat.lt_of_succ_le hk
      have hallk : ∀ x ∈ z.take k, ∃ s, x = .inl s := by
        intro x hx
        exact hall x (mem_take_le hx (Nat.le_succ k))
      obtain ⟨hs, hl, hr⟩ := ih hk' hallk
      have hnh : ¬ (run (verifierTM M) z k).IsHalting :=
        not_isHalting_scan M _ hs
      have hrun := run_succ_of_not_halting (verifierTM M) z k hnh
      have hrk :
          (run (verifierTM M) z k).right =
            (z.drop k).map (verifierTM M).embed := by
        have : k ≠ z.length := Nat.ne_of_lt hk_lt
        simpa [this] using hr
      have hdrop :
          z.drop k = z[k] :: z.drop (k + 1) :=
        List.drop_eq_getElem_cons hk_lt
      have ⟨a, ha⟩ : ∃ a, z[k] = .inl a := by
        have hmem : z[k] ∈ z.take (k + 1) := by
          rw [List.take_succ_eq_append_getElem hk_lt]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        exact hall _ hmem
      have hsym : (run (verifierTM M) z k).scanned =
          (verifierTM M).embed (.inl a) :=
        scanned_eq_of_right_cons _
          (by rw [hrk, hdrop, ha, List.map_cons])
      by_cases hend : k + 1 = z.length
      · have htail : (run (verifierTM M) z k).right.tail = [] := by
          rw [hrk, hdrop, List.map_cons, List.tail_cons]
          have : z.drop (k + 1) = [] :=
            List.drop_eq_nil_of_le (Nat.le_of_eq hend.symm)
          simp [this]
        have hstep :=
          step_scan_inl_end (M := M) (run (verifierTM M) z k) hnh hs
            hsym htail
        refine ⟨?_, ?_, ?_⟩
        · rw [hrun, hstep]
        · rw [hrun, hstep, hl, List.take_succ_eq_append_getElem hk_lt, ha,
            List.map_append, List.map_cons, List.map_nil,
            List.reverse_append, List.reverse_singleton]
          rfl
        · rw [hrun, hstep, ite_eq_left hend]
      · have hlen : k + 1 < z.length := Nat.lt_of_le_of_ne hk hend
        have htail : (run (verifierTM M) z k).right.tail ≠ [] := by
          rw [hrk, hdrop, List.map_cons, List.tail_cons]
          have : 0 < (z.drop (k + 1)).length := by
            rw [List.length_drop]
            omega
          exact List.ne_nil_of_length_pos (by simpa using this)
        have hstep :=
          step_scan_inl (M := M) (run (verifierTM M) z k) hnh hs hsym htail
        refine ⟨?_, ?_, ?_⟩
        · rw [hrun, hstep]
        · rw [hrun, hstep, hl, List.take_succ_eq_append_getElem hk_lt, ha,
            List.map_append, List.map_cons, List.map_nil,
            List.reverse_append, List.reverse_singleton]
          rfl
        · have : k + 1 ≠ z.length := Nat.ne_of_lt hlen
          rw [hrun, hstep, ite_eq_right this]
          change (run (verifierTM M) z k).right.tail =
            (z.drop (k + 1)).map (verifierTM M).embed
          rw [hrk, hdrop, List.map_cons]
          rfl

/-! ### Linear rejection of ill-formed inputs -/

theorem not_accepts_of_reject_run {τ : Type} [DecidableEq τ] [Fintype τ]
    (M : TuringMachine τ) (z : List τ) (n : ℕ)
    (hrej : (run M z n).state = M.qreject)
    (hpre : ∀ k < n, (run M z k).state ≠ M.qaccept) :
    ¬ Accepts M z := by
  rintro ⟨m, hm⟩
  cases lt_or_ge m n with
  | inl hlt => exact hpre m hlt hm
  | inr hge =>
      have hhalt : (run M z n).IsHalting := isHalting_of_reject M _ hrej
      have hstable := run_stable_of_halting M z n (m - n) hhalt
      have hsum : n + (m - n) = m := by omega
      rw [hsum] at hstable
      rw [hstable, hrej] at hm
      exact M.accept_ne_reject hm.symm

theorem verifierTM_embed_ne_blank (M : TuringMachine σ)
    (a : CheckAlpha σ Unit) :
    (verifierTM M).embed a ≠ (verifierTM M).blank :=
  (verifierTM M).blank_not_input a

theorem run_all_inl (M : TuringMachine σ) (z : List (CheckAlpha σ Unit))
    (h : firstNonInl z = z.length) :
    (run (verifierTM M) z (z.length + 1)).state = (verifierTM M).qreject ∧
    (∀ k ≤ z.length, (run (verifierTM M) z k).state = .scan) := by
  have hall : ∀ x ∈ z, ∃ a, x = .inl a := (firstNonInl_eq_length_iff z).1 h
  have hscan :=
    run_scan_inls M z z.length le_rfl (by simpa [List.take_length] using hall)
  have hs : (run (verifierTM M) z z.length).state = .scan := hscan.1
  have hr : (run (verifierTM M) z z.length).right = [(verifierTM M).blank] := by
    simpa using hscan.2.2
  have hnh : ¬ (run (verifierTM M) z z.length).IsHalting :=
    not_isHalting_scan M _ hs
  have hrun := run_succ_of_not_halting (verifierTM M) z z.length hnh
  have hsym_blank : (run (verifierTM M) z z.length).scanned =
      (verifierTM M).blank :=
    scanned_eq_of_right_cons _
      (show (run (verifierTM M) z z.length).right =
          (verifierTM M).blank :: [] from hr)
  have hrej :
      ¬ (∃ a, (run (verifierTM M) z z.length).scanned =
            (verifierTM M).embed (.inl a)) ∧
        (run (verifierTM M) z z.length).scanned ≠
          (verifierTM M).embed .sep := by
    rw [hsym_blank]
    exact ⟨fun ⟨a, ha⟩ => (verifierTM_embed_ne_blank M (.inl a) ha.symm).elim,
      fun hsep => (verifierTM_embed_ne_blank M .sep hsep.symm).elim⟩
  have hstep :=
    step_scan_reject (M := M) (run (verifierTM M) z z.length) hnh hs hrej
  constructor
  · rw [hrun, hstep, applyDelta_right_state_reject]
  · intro k hk
    exact (run_scan_inls M z k hk (fun x hx =>
      hall x (List.mem_of_mem_take hx))).1

theorem not_accepts_all_inl (M : TuringMachine σ)
    (z : List (CheckAlpha σ Unit)) (h : firstNonInl z = z.length) :
    ¬ Accepts (verifierTM M) z := by
  obtain ⟨hrej, hscan⟩ := run_all_inl M z h
  apply not_accepts_of_reject_run (verifierTM M) z (z.length + 1) hrej
  intro k hk
  have hk' : k ≤ z.length := Nat.le_of_lt_succ hk
  have hs := hscan k hk'
  intro hacc
  rw [hs, verifierTM_qaccept] at hacc
  cases hacc

theorem tM_le_all_inl (M : TuringMachine σ)
    (z : List (CheckAlpha σ Unit)) (h : firstNonInl z = z.length) :
    tM (verifierTM M) z ≤ (z.length + 1 : ℕ) :=
  (tM_le_coe_iff _ _ _).2
    (isHalting_of_reject _ _ (run_all_inl M z h).1)

theorem run_inr_reject (M : TuringMachine σ) (z : List (CheckAlpha σ Unit))
    (hi : firstNonInl z < z.length)
    (hinr : ∃ u, z[firstNonInl z] = .inr u) :
    (run (verifierTM M) z (firstNonInl z + 1)).state =
      (verifierTM M).qreject ∧
    (∀ k ≤ firstNonInl z, (run (verifierTM M) z k).state = .scan) := by
  set i := firstNonInl z
  have hall := take_firstNonInl_all_inl z
  have hscan := run_scan_inls M z i (Nat.le_of_lt hi) hall
  have hs : (run (verifierTM M) z i).state = .scan := hscan.1
  have hr : (run (verifierTM M) z i).right =
      (z.drop i).map (verifierTM M).embed := by
    have : i ≠ z.length := Nat.ne_of_lt hi
    simpa [this] using hscan.2.2
  have hdrop : z.drop i = z[i] :: z.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  obtain ⟨u, hu⟩ := hinr
  have hsym : (run (verifierTM M) z i).scanned =
      (verifierTM M).embed (.inr u) :=
    scanned_eq_of_right_cons _ (by rw [hr, hdrop, hu, List.map_cons])
  have hnh : ¬ (run (verifierTM M) z i).IsHalting :=
    not_isHalting_scan M _ hs
  have hrun := run_succ_of_not_halting (verifierTM M) z i hnh
  have hrej :
      ¬ (∃ a, (run (verifierTM M) z i).scanned =
            (verifierTM M).embed (.inl a)) ∧
        (run (verifierTM M) z i).scanned ≠
          (verifierTM M).embed .sep := by
    rw [hsym]
    constructor
    · rintro ⟨a, ha⟩
      have : (CheckAlpha.inr u : CheckAlpha σ Unit) = .inl a :=
        (verifierTM M).embed.injective ha
      cases this
    · intro hsep
      have : (CheckAlpha.inr u : CheckAlpha σ Unit) = .sep :=
        (verifierTM M).embed.injective hsep
      cases this
  have hstep := step_scan_reject (M := M) (run (verifierTM M) z i) hnh hs hrej
  constructor
  · rw [hrun, hstep, applyDelta_right_state_reject]
  · intro k hk
    exact (run_scan_inls M z k (hk.trans (Nat.le_of_lt hi))
      (fun x hx => hall x (mem_take_le hx hk))).1

theorem not_accepts_inr (M : TuringMachine σ)
    (z : List (CheckAlpha σ Unit)) (hi : firstNonInl z < z.length)
    (hinr : ∃ u, z[firstNonInl z] = .inr u) :
    ¬ Accepts (verifierTM M) z := by
  obtain ⟨hrej, hscan⟩ := run_inr_reject M z hi hinr
  apply not_accepts_of_reject_run (verifierTM M) z (firstNonInl z + 1) hrej
  intro k hk
  have hk' : k ≤ firstNonInl z := Nat.le_of_lt_succ hk
  have hs := hscan k hk'
  intro hacc
  rw [hs, verifierTM_qaccept] at hacc
  cases hacc

theorem tM_le_inr (M : TuringMachine σ)
    (z : List (CheckAlpha σ Unit)) (hi : firstNonInl z < z.length)
    (hinr : ∃ u, z[firstNonInl z] = .inr u) :
    tM (verifierTM M) z ≤ (z.length + 2 : ℕ) := by
  have hle : firstNonInl z + 1 ≤ z.length + 2 := by omega
  have := (tM_le_coe_iff _ _ _).2
    (isHalting_of_reject _ _ (run_inr_reject M z hi hinr).1)
  exact this.trans (by exact_mod_cast hle)

theorem run_sep_not_last (M : TuringMachine σ) (z : List (CheckAlpha σ Unit))
    (hi : firstNonInl z < z.length)
    (hsep : z[firstNonInl z] = .sep)
    (hnotlast : firstNonInl z + 1 < z.length) :
    (run (verifierTM M) z (firstNonInl z + 2)).state =
      (verifierTM M).qreject ∧
    (run (verifierTM M) z (firstNonInl z + 1)).state = .afterSep ∧
    (∀ k ≤ firstNonInl z, (run (verifierTM M) z k).state = .scan) := by
  set i := firstNonInl z
  have hall := take_firstNonInl_all_inl z
  have hscan := run_scan_inls M z i (Nat.le_of_lt hi) hall
  have hs : (run (verifierTM M) z i).state = .scan := hscan.1
  have hr : (run (verifierTM M) z i).right =
      (z.drop i).map (verifierTM M).embed := by
    have : i ≠ z.length := Nat.ne_of_lt hi
    simpa [this] using hscan.2.2
  have hdrop : z.drop i = z[i] :: z.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hsym : (run (verifierTM M) z i).scanned =
      (verifierTM M).embed .sep :=
    scanned_eq_of_right_cons _ (by rw [hr, hdrop, hsep, List.map_cons])
  have hnh : ¬ (run (verifierTM M) z i).IsHalting :=
    not_isHalting_scan M _ hs
  have hrun := run_succ_of_not_halting (verifierTM M) z i hnh
  have htail : (run (verifierTM M) z i).right.tail ≠ [] := by
    rw [hr, hdrop, List.map_cons, List.tail_cons]
    have : 0 < (z.drop (i + 1)).length := by
      rw [List.length_drop]
      omega
    exact List.ne_nil_of_length_pos (by simpa using this)
  have hstep :=
    step_scan_sep_cont (M := M) (run (verifierTM M) z i) hnh hs hsym htail
  have hs1 : (run (verifierTM M) z (i + 1)).state = .afterSep := by
    rw [hrun, hstep]
  have hr1 : (run (verifierTM M) z (i + 1)).right =
      (z.drop (i + 1)).map (verifierTM M).embed := by
    rw [hrun, hstep]
    change (run (verifierTM M) z i).right.tail =
      (z.drop (i + 1)).map (verifierTM M).embed
    rw [hr, hdrop, List.map_cons]
    rfl
  have hdrop1 : z.drop (i + 1) =
      z[i + 1]'(hnotlast) :: z.drop (i + 2) :=
    List.drop_eq_getElem_cons hnotlast
  have hsym1 : (run (verifierTM M) z (i + 1)).scanned =
      (verifierTM M).embed (z[i + 1]) :=
    scanned_eq_of_right_cons _ (by rw [hr1, hdrop1, List.map_cons])
  have hnh1 : ¬ (run (verifierTM M) z (i + 1)).IsHalting :=
    not_isHalting_afterSep M _ hs1
  have hrun1 := run_succ_of_not_halting (verifierTM M) z (i + 1) hnh1
  have hneblank :
      (run (verifierTM M) z (i + 1)).scanned ≠ (verifierTM M).blank := by
    rw [hsym1]
    exact fun h => (verifierTM_embed_ne_blank M _ h).elim
  have hstep1 :=
    step_afterSep_reject (M := M) (run (verifierTM M) z (i + 1)) hnh1 hs1
      hneblank
  refine ⟨?_, hs1, ?_⟩
  · rw [hrun1, hstep1, applyDelta_right_state_reject]
  · intro k hk
    exact (run_scan_inls M z k (hk.trans (Nat.le_of_lt hi))
      (fun x hx => hall x (mem_take_le hx hk))).1

theorem not_accepts_sep_not_last (M : TuringMachine σ)
    (z : List (CheckAlpha σ Unit)) (hi : firstNonInl z < z.length)
    (hsep : z[firstNonInl z] = .sep)
    (hnotlast : firstNonInl z + 1 < z.length) :
    ¬ Accepts (verifierTM M) z := by
  obtain ⟨hrej, hs1, hscan⟩ := run_sep_not_last M z hi hsep hnotlast
  apply not_accepts_of_reject_run (verifierTM M) z (firstNonInl z + 2) hrej
  intro k hk
  have hacc_scan : ∀ t ≤ firstNonInl z,
      (run (verifierTM M) z t).state ≠ (verifierTM M).qaccept := by
    intro t ht hs
    have := hscan t ht
    rw [this, verifierTM_qaccept] at hs
    cases hs
  cases Nat.lt_or_ge k (firstNonInl z + 1) with
  | inl hlt =>
      have : k ≤ firstNonInl z := Nat.le_of_lt_succ hlt
      exact hacc_scan k this
  | inr hge =>
      have : k = firstNonInl z + 1 := by omega
      subst this
      intro hacc
      rw [hs1, verifierTM_qaccept] at hacc
      cases hacc

theorem tM_le_sep_not_last (M : TuringMachine σ)
    (z : List (CheckAlpha σ Unit)) (hi : firstNonInl z < z.length)
    (hsep : z[firstNonInl z] = .sep)
    (hnotlast : firstNonInl z + 1 < z.length) :
    tM (verifierTM M) z ≤ (z.length + 2 : ℕ) := by
  have hle : firstNonInl z + 2 ≤ z.length + 2 := by omega
  have := (tM_le_coe_iff _ _ _).2
    (isHalting_of_reject _ _ (run_sep_not_last M z hi hsep hnotlast).1)
  exact this.trans (by exact_mod_cast hle)

/-- An input that is not of the form `w#` (empty certificate) is not
accepted, and is rejected in at most `|z| + 2` steps. -/
theorem verifierTM_of_not_emptyCert (M : TuringMachine σ)
    (z : List (CheckAlpha σ Unit)) (h : ¬ ∃ w, z = emptyCert w) :
    ¬ Accepts (verifierTM M) z ∧
      tM (verifierTM M) z ≤ (z.length + 2 : ℕ) := by
  rw [eq_emptyCert_iff] at h
  by_cases hlen : firstNonInl z < z.length
  · rcases firstNonInl_sep_or_inr hlen with hsep | hinr
    · have hnotlast : firstNonInl z + 1 < z.length := by
        have : ¬ (z[firstNonInl z] = CheckAlpha.sep ∧
            firstNonInl z + 1 = z.length) := by
          intro h'
          exact h ⟨hlen, h'⟩
        have : firstNonInl z + 1 ≠ z.length := by
          intro heq
          exact this ⟨hsep, heq⟩
        omega
      exact ⟨not_accepts_sep_not_last M z hlen hsep hnotlast,
        tM_le_sep_not_last M z hlen hsep hnotlast⟩
    · exact ⟨not_accepts_inr M z hlen hinr, tM_le_inr M z hlen hinr⟩
  · have heq : firstNonInl z = z.length :=
      le_antisymm (firstNonInl_le_length z) (Nat.not_lt.mp hlen)
    exact ⟨not_accepts_all_inl M z heq,
      (tM_le_all_inl M z heq).trans (by exact_mod_cast (Nat.le_succ _))⟩

/-! ### Language of the verifier -/

theorem checkingLanguage_emptyCert (M : TuringMachine σ) :
    checkingLanguage (fun w (y : List Unit) => y = [] ∧ Accepts M w) =
      {z | ∃ w, z = emptyCert w ∧ Accepts M w} := by
  ext z
  constructor
  · rintro ⟨w, y, hz, hy, hA⟩
    subst hy
    refine ⟨w, ?_, hA⟩
    simpa [emptyCert] using hz
  · rintro ⟨w, hz, hA⟩
    exact ⟨w, [], by simpa [emptyCert] using hz, rfl, hA⟩

theorem acceptedLanguage_verifierTM (M : TuringMachine σ) :
    acceptedLanguage (verifierTM M) =
      checkingLanguage (fun w (y : List Unit) => y = [] ∧ Accepts M w) := by
  rw [checkingLanguage_emptyCert]
  ext z
  constructor
  · intro hA
    have : ∃ w, z = emptyCert w := by
      by_contra h
      exact (verifierTM_of_not_emptyCert M z h).1 hA
    rcases this with ⟨w, rfl⟩
    exact ⟨w, rfl, (verifierTM_accepts_emptyCert M w).1 hA⟩
  · rintro ⟨w, rfl, hA⟩
    exact (verifierTM_accepts_emptyCert M w).2 hA

/-! ### Polynomial time of the verifier -/

theorem tM_verifier_le (M : TuringMachine σ) (hM : RunsInPolynomialTime M)
    {k : ℕ} (hk : ∀ w : List σ, tM M w ≤ ((w.length ^ k + k : ℕ) : ENat))
    (z : List (CheckAlpha σ Unit)) :
    tM (verifierTM M) z ≤
      ((z.length ^ k + k + 2 * z.length + 4 : ℕ) : ENat) := by
  by_cases hform : ∃ w, z = emptyCert w
  · rcases hform with ⟨w, rfl⟩
    have hfin : tM M w ≠ ⊤ := tM_ne_top_of_runsInPolynomialTime hM w
    obtain ⟨t, ht'⟩ := ENat.ne_top_iff_exists.mp hfin
    have ht : tM M w = t := ht'.symm
    have htbound : t ≤ w.length ^ k + k := by
      have := hk w
      rw [ht] at this
      exact ENat.natCast_le_natCast.mp this
    have : tM (verifierTM M) (emptyCert w) =
        ((2 * w.length + 4 + t : ℕ) : ENat) := by
      rw [tM_verifier_emptyCert, ht]
      simp [ENat.natCast_add]
    have hlen : w.length ≤ (emptyCert w).length := by
      rw [emptyCert_length]; omega
    have hpow : w.length ^ k ≤ (emptyCert w).length ^ k :=
      Nat.pow_le_pow_left hlen k
    have hlin : 2 * w.length + 4 ≤ 2 * (emptyCert w).length + 4 := by
      rw [emptyCert_length]; omega
    have hnat :
        2 * w.length + 4 + t ≤
          (emptyCert w).length ^ k + k + 2 * (emptyCert w).length + 4 := by
      calc
        2 * w.length + 4 + t
            ≤ 2 * w.length + 4 + (w.length ^ k + k) := Nat.add_le_add_left htbound _
        _ = w.length ^ k + k + (2 * w.length + 4) := by ring
        _ ≤ (emptyCert w).length ^ k + k + (2 * (emptyCert w).length + 4) :=
          Nat.add_le_add (Nat.add_le_add_right hpow _) hlin
        _ = (emptyCert w).length ^ k + k + 2 * (emptyCert w).length + 4 := by
            ring
    rw [this]
    exact_mod_cast hnat
  · have hle := (verifierTM_of_not_emptyCert M z hform).2
    have hnat : z.length + 2 ≤ z.length ^ k + k + 2 * z.length + 4 := by
      have : z.length ≤ 2 * z.length := by omega
      have : 0 ≤ z.length ^ k + k := Nat.zero_le _
      omega
    exact hle.trans (by exact_mod_cast hnat)

theorem runsInPolynomialTime_verifierTM (M : TuringMachine σ)
    (h : RunsInPolynomialTime M) :
    RunsInPolynomialTime (verifierTM M) := by
  obtain ⟨k, hk⟩ := tM_le_cookBound_of_runsInPolynomialTime h
  refine runsInPolynomialTime_of_TM_le_cookBound_add_affine
    (k := k) (a := 2) (b := 4) ?_
  intro n
  rw [TM_le_iff]
  intro z hz
  simpa [hz] using tM_verifier_le M h hk z

/-! ### `P ⊆ NP` -/

/--
Cook, §1: “It is easy to see that `P ⊆ NP`. For if `L` is in `P`, we may
take `k = 0` and the checking relation `R` to be simply membership in
`L` (so `y` is always the empty string).”
-/
theorem P_subset_NP : P σ ⊆ NP σ := by
  intro L hL
  rcases hL with ⟨M, hpoly, hL⟩
  refine ⟨0, Unit, inferInstance, inferInstance,
    fun w y => y = [] ∧ Accepts M w, ?_, ?_⟩
  · exact ⟨verifierTM M, runsInPolynomialTime_verifierTM M hpoly,
      acceptedLanguage_verifierTM M⟩
  · intro w
    simp only [← hL, acceptedLanguage, Set.mem_setOf_eq]
    constructor
    · intro hA
      exact ⟨[], by simp, rfl, hA⟩
    · rintro ⟨y, _, rfl, hA⟩
      exact hA

end Env
