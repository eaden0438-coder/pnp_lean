/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.PsubsetNP
import PCNPBridge.EncodeSimTM

/-!
# Preamble of `encodeSimTM`: writing the origin cell

This file proves the first phase of `encodeSimTM`: the machine walks to
the end of the official input, writes the simulator origin cell, and
returns onto that cell in state `seekLeft true`. Later shuttle phases,
the lifted simulation, the output-bit postamble, the polynomial bound,
and membership transfer are not claimed here.
-/

namespace Env

open MultiToSingle

variable {σ : Type} [DecidableEq σ] [Fintype σ]
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq σ] in
theorem not_accept_findEnd : PreState.findEnd (σ := σ) ≠ .accept := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_reject_findEnd : PreState.findEnd (σ := σ) ≠ .reject := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_accept_afterOrigin : PreState.afterOrigin (σ := σ) ≠ .accept := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_reject_afterOrigin : PreState.afterOrigin (σ := σ) ≠ .reject := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_accept_seekLeft (first : Bool) :
    PreState.seekLeft (σ := σ) first ≠ .accept := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_reject_seekLeft (first : Bool) :
    PreState.seekLeft (σ := σ) first ≠ .reject := by
  intro h; cases h

theorem encodeSimTM_δ (tm : Turing.MultiTapeTM k Bool S) :
    (encodeSimTM (σ := σ) tm).δ = encodeSimDelta tm :=
  rfl

/-- After `i ≤ |w|` steps, `encodeSimTM` is still in `findEnd`, having
moved right across the first `i` official symbols (or sitting on the
padded blank, if `i = |w|`). -/
theorem run_findEnd (tm : Turing.MultiTapeTM k Bool S) (w : List σ) :
    ∀ i, i ≤ w.length →
      ¬ (run (encodeSimTM (σ := σ) tm) w i).IsHalting ∧
      (run (encodeSimTM (σ := σ) tm) w i).state = .pre .findEnd ∧
      (run (encodeSimTM (σ := σ) tm) w i).leftRev =
        ((w.map (EncodeSimΓ.orig (k := k))).take i).reverse ∧
      (run (encodeSimTM (σ := σ) tm) w i).right =
        if i = w.length then [.cell none]
        else (w.map (EncodeSimΓ.orig (k := k))).drop i := by
  intro i hi
  induction i with
  | zero =>
      cases w with
      | nil =>
          rw [show run (encodeSimTM (σ := σ) tm) [] 0 =
              init (encodeSimTM (σ := σ) tm) [] from rfl,
            init_encodeSimTM_nil]
          refine ⟨?_, rfl, rfl, rfl⟩
          exact not_isHalting_pre (σ := σ) tm _ rfl
            ⟨not_accept_findEnd, not_reject_findEnd⟩
      | cons a ws =>
          rw [show run (encodeSimTM (σ := σ) tm) (a :: ws) 0 =
              init (encodeSimTM (σ := σ) tm) (a :: ws) from rfl,
            init_encodeSimTM_cons]
          refine ⟨?_, rfl, rfl, ?_⟩
          · exact not_isHalting_pre (σ := σ) tm _ rfl
              ⟨not_accept_findEnd, not_reject_findEnd⟩
          · rfl
  | succ i ih =>
      have hi' : i < w.length := Nat.succ_le_iff.mp hi
      have ih' := ih (Nat.le_of_lt hi')
      rcases ih' with ⟨hnh, hst, hleft, hright⟩
      have hne : i ≠ w.length := ne_of_lt hi'
      have hright' :
          (run (encodeSimTM (σ := σ) tm) w i).right =
            (w.map (EncodeSimΓ.orig (k := k))).drop i := by
        simpa [hne] using hright
      have hdrop :
          (w.map (EncodeSimΓ.orig (k := k))).drop i =
            EncodeSimΓ.orig (k := k) (w[i]'(hi')) ::
              (w.map (EncodeSimΓ.orig (k := k))).drop (i + 1) := by
        have hlen : i < (w.map (EncodeSimΓ.orig (k := k))).length := by simpa
        rw [List.drop_eq_getElem_cons hlen]
        simp
      have hscanned :
          (run (encodeSimTM (σ := σ) tm) w i).scanned =
            .orig (w[i]'(hi')) :=
        scanned_eq_of_right_cons _ (hright'.trans hdrop)
      have hδ :
          (encodeSimTM (σ := σ) tm).δ
              (run (encodeSimTM (σ := σ) tm) w i).state
              (run (encodeSimTM (σ := σ) tm) w i).scanned =
            (.pre .findEnd, .orig (w[i]'(hi')), .right) := by
        rw [encodeSimTM_δ, hst, hscanned, encodeSimDelta_findEnd_orig]
        rfl
      have hstep :
          run (encodeSimTM (σ := σ) tm) w (i + 1) =
            step (encodeSimTM (σ := σ) tm)
              (run (encodeSimTM (σ := σ) tm) w i) hnh :=
        run_succ_of_not_halting _ _ _ hnh
      by_cases hlast : i + 1 = w.length
      · have htail : (run (encodeSimTM (σ := σ) tm) w i).right.tail = [] := by
          rw [hright', hdrop, hlast]
          have hnil : (w.map (EncodeSimΓ.orig (k := k))).drop w.length = [] := by
            have : (w.map (EncodeSimΓ.orig (k := k))).length = w.length :=
              List.length_map (EncodeSimΓ.orig (k := k))
            rw [← this, List.drop_length]
          rw [hnil]
          simp [List.tail]
          rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right_end (hy := htail)]
          exact not_isHalting_pre (σ := σ) tm _ rfl
            ⟨not_accept_findEnd, not_reject_findEnd⟩
        · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right_end (hy := htail)]
        · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right_end (hy := htail)]
          have ht : i < (w.map (EncodeSimΓ.orig (k := k))).length := by simpa
          rw [hleft, List.take_succ_eq_append_getElem ht, List.reverse_append]
          simp [List.getElem_map]
          rfl
        · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right_end (hy := htail)]
          simp [hlast, encodeSimTM_blank]
          rfl
      · have htail : (run (encodeSimTM (σ := σ) tm) w i).right.tail ≠ [] := by
          have ht' : (run (encodeSimTM (σ := σ) tm) w i).right.tail =
              (w.map (EncodeSimΓ.orig (k := k))).drop (i + 1) := by
            rw [hright', hdrop]; rfl
          rw [ht']
          intro h
          have : (w.map (EncodeSimΓ.orig (k := k))).length ≤ i + 1 :=
            List.drop_eq_nil_iff.mp h
          have hlen : (w.map (EncodeSimΓ.orig (k := k))).length = w.length :=
            List.length_map (EncodeSimΓ.orig (k := k))
          omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right (hy := htail)]
          exact not_isHalting_pre (σ := σ) tm _ rfl
            ⟨not_accept_findEnd, not_reject_findEnd⟩
        · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right (hy := htail)]
        · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right (hy := htail)]
          have ht : i < (w.map (EncodeSimΓ.orig (k := k))).length := by simpa
          rw [hleft, List.take_succ_eq_append_getElem ht, List.reverse_append]
          simp [List.getElem_map]
          rfl
        · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right (hy := htail)]
          simp [hlast, hright', hdrop]
          rfl

/-- At time `|w|` the head sits on a padded blank just past the input. -/
theorem run_findEnd_end (tm : Turing.MultiTapeTM k Bool S) (w : List σ) :
    ¬ (run (encodeSimTM (σ := σ) tm) w w.length).IsHalting ∧
    (run (encodeSimTM (σ := σ) tm) w w.length).state = .pre .findEnd ∧
    (run (encodeSimTM (σ := σ) tm) w w.length).leftRev =
      (w.map (EncodeSimΓ.orig (k := k))).reverse ∧
    (run (encodeSimTM (σ := σ) tm) w w.length).right = [.cell none] := by
  obtain ⟨h1, h2, h3, h4⟩ := run_findEnd tm w w.length le_rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · have htake :
        (w.map (EncodeSimΓ.orig (k := k))).take w.length =
          w.map (EncodeSimΓ.orig (k := k)) := by
      have hlen : (w.map (EncodeSimΓ.orig (k := k))).length = w.length :=
        List.length_map (EncodeSimΓ.orig (k := k))
      rw [← hlen, List.take_length]
    exact h3.trans (congrArg List.reverse htake)
  · rw [ite_eq_left rfl] at h4
    exact h4

/-- One step after reaching the end, the origin cell is written and the
head has moved right onto a padded blank. -/
theorem run_afterOrigin (tm : Turing.MultiTapeTM k Bool S) (w : List σ) :
    ¬ (run (encodeSimTM (σ := σ) tm) w (w.length + 1)).IsHalting ∧
    (run (encodeSimTM (σ := σ) tm) w (w.length + 1)).state =
      .pre .afterOrigin ∧
    (run (encodeSimTM (σ := σ) tm) w (w.length + 1)).leftRev =
      .cell (some (originCell k)) ::
        (w.map (EncodeSimΓ.orig (k := k))).reverse ∧
    (run (encodeSimTM (σ := σ) tm) w (w.length + 1)).right = [.cell none] := by
  obtain ⟨hnh, hst, hleft, hright⟩ := run_findEnd_end tm w
  have hscanned :
      (run (encodeSimTM (σ := σ) tm) w w.length).scanned = .cell none :=
    scanned_eq_of_right_cons _ hright
  have hδ :
      (encodeSimTM (σ := σ) tm).δ
          (run (encodeSimTM (σ := σ) tm) w w.length).state
          (run (encodeSimTM (σ := σ) tm) w w.length).scanned =
        (.pre .afterOrigin, .cell (some (originCell k)), .right) := by
    rw [encodeSimTM_δ, hst, hscanned, encodeSimDelta_findEnd_blank]
    rfl
  have hstep :
      run (encodeSimTM (σ := σ) tm) w (w.length + 1) =
        step (encodeSimTM (σ := σ) tm)
          (run (encodeSimTM (σ := σ) tm) w w.length) hnh :=
    run_succ_of_not_halting _ _ _ hnh
  have htail : (run (encodeSimTM (σ := σ) tm) w w.length).right.tail = [] := by
    simp [hright]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right_end (hy := htail)]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_afterOrigin, not_reject_afterOrigin⟩
  · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right_end (hy := htail)]
  · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right_end (hy := htail)]
    simp [hleft]; rfl
  · rw [hstep, step_eq_applyDelta, hδ, applyDelta_right_end (hy := htail)]
    simp [encodeSimTM_blank]

/-- Two steps after reaching the end, the head is back on the origin cell
in state `seekLeft true`, with the official input immediately to its left. -/
theorem run_seekLeft_start (tm : Turing.MultiTapeTM k Bool S) (w : List σ) :
    ¬ (run (encodeSimTM (σ := σ) tm) w (w.length + 2)).IsHalting ∧
    (run (encodeSimTM (σ := σ) tm) w (w.length + 2)).state =
      .pre (.seekLeft true) ∧
    (run (encodeSimTM (σ := σ) tm) w (w.length + 2)).leftRev =
      (w.map (EncodeSimΓ.orig (k := k))).reverse ∧
    (run (encodeSimTM (σ := σ) tm) w (w.length + 2)).right =
      [.cell (some (originCell k)), .cell none] := by
  obtain ⟨hnh, hst, hleft, hright⟩ := run_afterOrigin tm w
  have hscanned :
      (run (encodeSimTM (σ := σ) tm) w (w.length + 1)).scanned = .cell none :=
    scanned_eq_of_right_cons _ hright
  have hδ :
      (encodeSimTM (σ := σ) tm).δ
          (run (encodeSimTM (σ := σ) tm) w (w.length + 1)).state
          (run (encodeSimTM (σ := σ) tm) w (w.length + 1)).scanned =
        (.pre (.seekLeft true), .cell none, .left) := by
    rw [encodeSimTM_δ, hst, hscanned, encodeSimDelta_afterOrigin]
    rfl
  have hstep :
      run (encodeSimTM (σ := σ) tm) w (w.length + 2) =
        step (encodeSimTM (σ := σ) tm)
          (run (encodeSimTM (σ := σ) tm) w (w.length + 1)) hnh :=
    run_succ_of_not_halting _ _ _ hnh
  have hleft' :
      (run (encodeSimTM (σ := σ) tm) w (w.length + 1)).leftRev =
        .cell (some (originCell k)) ::
          (w.map (EncodeSimΓ.orig (k := k))).reverse :=
    hleft
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_eq_applyDelta, hδ, applyDelta_left (hleft := hleft')]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_seekLeft true, not_reject_seekLeft true⟩
  · rw [hstep, step_eq_applyDelta, hδ, applyDelta_left (hleft := hleft')]
  · rw [hstep, step_eq_applyDelta, hδ, applyDelta_left (hleft := hleft')]
  · rw [hstep, step_eq_applyDelta, hδ, applyDelta_left (hleft := hleft')]
    simp [hright]
    rfl

end Env
