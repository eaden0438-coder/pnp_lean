/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.EncodeSimPreamble

/-!
# Shuttle of `encodeSimTM`: writing `simEncode (encWord w)`

This file continues the preamble: from `seekLeft` on the origin cell,
the machine copies each official symbol into simulator bit-cells and
finishes with a right-end cell, leaving the head on the origin. The
lifted simulation, the output-bit postamble, the polynomial bound, and
membership transfer are not claimed here.
-/

namespace Env

open MultiToSingle

variable {σ : Type} [DecidableEq σ] [Fintype σ]
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq σ] in
theorem not_accept_inspect (first : Bool) :
    PreState.inspect (σ := σ) first ≠ .accept := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_reject_inspect (first : Bool) :
    PreState.inspect (σ := σ) first ≠ .reject := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_accept_writeRightSeek (first : Bool) :
    PreState.writeRightSeek (σ := σ) first ≠ .accept := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_reject_writeRightSeek (first : Bool) :
    PreState.writeRightSeek (σ := σ) first ≠ .reject := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_accept_backToOrigin :
    PreState.backToOrigin (σ := σ) ≠ .accept := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_reject_backToOrigin :
    PreState.backToOrigin (σ := σ) ≠ .reject := by
  intro h; cases h

/-- Simulator bit-columns for a Boolean word, with the input head on index 0. -/
def bitCells (k : ℕ) (bits : List Bool) : List (EncodeSimΓ σ k) :=
  bits.mapIdx fun i b => .cell (some (bitCell k b (decide (i = 0))))

/-- Left of the origin after `j` official symbols have been encoded:
the remaining input, then `j` blanks where symbols were erased. -/
def shuttleLeftRev (w : List σ) (j : ℕ) : List (EncodeSimΓ σ k) :=
  ((w.drop j).map (EncodeSimΓ.orig (k := k))).reverse ++
    List.replicate j (.cell none)

/-- Right of the head (inclusive) after `j` official symbols have been
encoded. For `j = 0` a padded blank remains to the right of the origin. -/
noncomputable def shuttleRight (w : List σ) (j : ℕ) : List (EncodeSimΓ σ k) :=
  .cell (some (originCell k)) ::
    if j = 0 then [.cell none]
    else bitCells (k := k) (encWord σ (w.take j))

omit [DecidableEq σ] [Fintype σ] in
theorem shuttleLeftRev_zero (w : List σ) :
    shuttleLeftRev (k := k) w 0 =
      (w.map (EncodeSimΓ.orig (k := k))).reverse := by
  simp [shuttleLeftRev]

omit [DecidableEq σ] in
theorem shuttleRight_zero (w : List σ) :
    shuttleRight (k := k) w 0 =
      [.cell (some (originCell k)), .cell none] :=
  rfl

/-- The configuration reached in `run_seekLeft_start` is the mid-encoding
at `j = 0`. -/
theorem run_shuttle_mid_zero (tm : Turing.MultiTapeTM k Bool S) (w : List σ) :
    ¬ (run (encodeSimTM (σ := σ) tm) w (w.length + 2)).IsHalting ∧
    (run (encodeSimTM (σ := σ) tm) w (w.length + 2)).state =
      .pre (.seekLeft true) ∧
    (run (encodeSimTM (σ := σ) tm) w (w.length + 2)).leftRev =
      shuttleLeftRev (k := k) w 0 ∧
    (run (encodeSimTM (σ := σ) tm) w (w.length + 2)).right =
      shuttleRight (k := k) w 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := run_seekLeft_start tm w
  exact ⟨h1, h2, h3.trans (shuttleLeftRev_zero w).symm,
    h4.trans (shuttleRight_zero w).symm⟩

/-! ### Empty input: write the right mark and return onto the origin -/

/-- For the empty word, six steps after `seekLeft` starts, the machine is
in `backToOrigin` on the origin cell, with `simEncode []` written (a
left and right padded blank may remain). -/
theorem run_empty_ready (tm : Turing.MultiTapeTM k Bool S) :
    let c := run (encodeSimTM (σ := σ) tm) ([] : List σ) 8
    ¬ c.IsHalting ∧
    c.state = .pre .backToOrigin ∧
    c.leftRev = [.cell none] ∧
    c.right =
      [.cell (some (originCell k)), .cell (some (rightCell k true)),
        .cell none] := by
  -- time 2 is seekLeft start
  obtain ⟨hnh2, hst2, hleft2, hright2⟩ := run_shuttle_mid_zero tm ([] : List σ)
  have htime : ([] : List σ).length + 2 = 2 := rfl
  rw [htime] at hnh2 hst2 hleft2 hright2
  -- step 3: seekLeft on origin, move left off the left end
  have hsc2 :
      (run (encodeSimTM (σ := σ) tm) [] 2).scanned =
        .cell (some (originCell k)) :=
    scanned_eq_of_right_cons _ hright2
  have hδ2 :
      (encodeSimTM (σ := σ) tm).δ
          (run (encodeSimTM (σ := σ) tm) [] 2).state
          (run (encodeSimTM (σ := σ) tm) [] 2).scanned =
        (.pre (.seekLeft true), .cell (some (originCell k)), .left) := by
    rw [encodeSimTM_δ, hst2, hsc2, encodeSimDelta_seekLeft_origin]
    rfl
  have hstep2 :
      run (encodeSimTM (σ := σ) tm) [] 3 =
        step (encodeSimTM (σ := σ) tm)
          (run (encodeSimTM (σ := σ) tm) [] 2) hnh2 :=
    run_succ_of_not_halting _ _ _ hnh2
  have hleft2' : (run (encodeSimTM (σ := σ) tm) [] 2).leftRev = [] := by
    rw [hleft2, shuttleLeftRev]
    simp
    rfl
  have h3 :
      ¬ (run (encodeSimTM (σ := σ) tm) [] 3).IsHalting ∧
      (run (encodeSimTM (σ := σ) tm) [] 3).state = .pre (.seekLeft true) ∧
      (run (encodeSimTM (σ := σ) tm) [] 3).leftRev = [] ∧
      (run (encodeSimTM (σ := σ) tm) [] 3).right =
        [.cell none, .cell (some (originCell k)), .cell none] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep2, step_eq_applyDelta, hδ2, applyDelta_left_end (hleft := hleft2')]
      exact not_isHalting_pre (σ := σ) tm _ rfl
        ⟨not_accept_seekLeft true, not_reject_seekLeft true⟩
    · rw [hstep2, step_eq_applyDelta, hδ2, applyDelta_left_end (hleft := hleft2')]
    · rw [hstep2, step_eq_applyDelta, hδ2, applyDelta_left_end (hleft := hleft2')]
    · rw [hstep2, step_eq_applyDelta, hδ2, applyDelta_left_end (hleft := hleft2')]
      simp [hright2, shuttleRight, encodeSimTM_blank]
      rfl
  rcases h3 with ⟨hnh3, hst3, hleft3, hright3⟩
  -- step 4: seekLeft on blank → inspect, move right onto origin
  have hsc3 :
      (run (encodeSimTM (σ := σ) tm) [] 3).scanned = .cell none :=
    scanned_eq_of_right_cons _ hright3
  have hδ3 :
      (encodeSimTM (σ := σ) tm).δ
          (run (encodeSimTM (σ := σ) tm) [] 3).state
          (run (encodeSimTM (σ := σ) tm) [] 3).scanned =
        (.pre (.inspect true), .cell none, .right) := by
    rw [encodeSimTM_δ, hst3, hsc3, encodeSimDelta_seekLeft_blank]
    rfl
  have hstep3 :
      run (encodeSimTM (σ := σ) tm) [] 4 =
        step (encodeSimTM (σ := σ) tm)
          (run (encodeSimTM (σ := σ) tm) [] 3) hnh3 :=
    run_succ_of_not_halting _ _ _ hnh3
  have htail3 : (run (encodeSimTM (σ := σ) tm) [] 3).right.tail ≠ [] := by
    rw [hright3]
    exact List.cons_ne_nil _ _
  have h4 :
      ¬ (run (encodeSimTM (σ := σ) tm) [] 4).IsHalting ∧
      (run (encodeSimTM (σ := σ) tm) [] 4).state = .pre (.inspect true) ∧
      (run (encodeSimTM (σ := σ) tm) [] 4).leftRev = [.cell none] ∧
      (run (encodeSimTM (σ := σ) tm) [] 4).right =
        [.cell (some (originCell k)), .cell none] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep3, step_eq_applyDelta, hδ3, applyDelta_right (hy := htail3)]
      exact not_isHalting_pre (σ := σ) tm _ rfl
        ⟨not_accept_inspect true, not_reject_inspect true⟩
    · rw [hstep3, step_eq_applyDelta, hδ3, applyDelta_right (hy := htail3)]
    · rw [hstep3, step_eq_applyDelta, hδ3, applyDelta_right (hy := htail3)]
      simp [hleft3]
    · rw [hstep3, step_eq_applyDelta, hδ3, applyDelta_right (hy := htail3)]
      simp [hright3]
      rfl
  rcases h4 with ⟨hnh4, hst4, hleft4, hright4⟩
  -- step 5: inspect on origin → writeRightSeek, move right onto blank
  have hsc4 :
      (run (encodeSimTM (σ := σ) tm) [] 4).scanned =
        .cell (some (originCell k)) :=
    scanned_eq_of_right_cons _ hright4
  have hδ4 :
      (encodeSimTM (σ := σ) tm).δ
          (run (encodeSimTM (σ := σ) tm) [] 4).state
          (run (encodeSimTM (σ := σ) tm) [] 4).scanned =
        (.pre (.writeRightSeek true), .cell (some (originCell k)), .right) := by
    rw [encodeSimTM_δ, hst4, hsc4, encodeSimDelta_inspect_origin]
    rfl
  have hstep4 :
      run (encodeSimTM (σ := σ) tm) [] 5 =
        step (encodeSimTM (σ := σ) tm)
          (run (encodeSimTM (σ := σ) tm) [] 4) hnh4 :=
    run_succ_of_not_halting _ _ _ hnh4
  have htail4 : (run (encodeSimTM (σ := σ) tm) [] 4).right.tail ≠ [] := by
    rw [hright4]
    exact List.cons_ne_nil _ _
  have h5 :
      ¬ (run (encodeSimTM (σ := σ) tm) [] 5).IsHalting ∧
      (run (encodeSimTM (σ := σ) tm) [] 5).state =
        .pre (.writeRightSeek true) ∧
      (run (encodeSimTM (σ := σ) tm) [] 5).leftRev =
        [.cell (some (originCell k)), .cell none] ∧
      (run (encodeSimTM (σ := σ) tm) [] 5).right = [.cell none] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep4, step_eq_applyDelta, hδ4, applyDelta_right (hy := htail4)]
      exact not_isHalting_pre (σ := σ) tm _ rfl
        ⟨not_accept_writeRightSeek true, not_reject_writeRightSeek true⟩
    · rw [hstep4, step_eq_applyDelta, hδ4, applyDelta_right (hy := htail4)]
    · rw [hstep4, step_eq_applyDelta, hδ4, applyDelta_right (hy := htail4)]
      simp [hleft4]
    · rw [hstep4, step_eq_applyDelta, hδ4, applyDelta_right (hy := htail4)]
      simp [hright4]
      rfl
  rcases h5 with ⟨hnh5, hst5, hleft5, hright5⟩
  -- step 6: write rightCell (empty word carries the input head), move right
  have hsc5 :
      (run (encodeSimTM (σ := σ) tm) [] 5).scanned = .cell none :=
    scanned_eq_of_right_cons _ hright5
  have hδ5 :
      (encodeSimTM (σ := σ) tm).δ
          (run (encodeSimTM (σ := σ) tm) [] 5).state
          (run (encodeSimTM (σ := σ) tm) [] 5).scanned =
        (.pre .backToOrigin, .cell (some (rightCell k true)), .right) := by
    rw [encodeSimTM_δ, hst5, hsc5, encodeSimDelta_writeRightSeek_blank]
    rfl
  have hstep5 :
      run (encodeSimTM (σ := σ) tm) [] 6 =
        step (encodeSimTM (σ := σ) tm)
          (run (encodeSimTM (σ := σ) tm) [] 5) hnh5 :=
    run_succ_of_not_halting _ _ _ hnh5
  have htail5 : (run (encodeSimTM (σ := σ) tm) [] 5).right.tail = [] := by
    simp [hright5]
    rfl
  have h6 :
      ¬ (run (encodeSimTM (σ := σ) tm) [] 6).IsHalting ∧
      (run (encodeSimTM (σ := σ) tm) [] 6).state = .pre .backToOrigin ∧
      (run (encodeSimTM (σ := σ) tm) [] 6).leftRev =
        [.cell (some (rightCell k true)), .cell (some (originCell k)),
          .cell none] ∧
      (run (encodeSimTM (σ := σ) tm) [] 6).right = [.cell none] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep5, step_eq_applyDelta, hδ5, applyDelta_right_end (hy := htail5)]
      exact not_isHalting_pre (σ := σ) tm _ rfl
        ⟨not_accept_backToOrigin, not_reject_backToOrigin⟩
    · rw [hstep5, step_eq_applyDelta, hδ5, applyDelta_right_end (hy := htail5)]
    · rw [hstep5, step_eq_applyDelta, hδ5, applyDelta_right_end (hy := htail5)]
      simp [hleft5]
    · rw [hstep5, step_eq_applyDelta, hδ5, applyDelta_right_end (hy := htail5)]
      simp [encodeSimTM_blank]
  rcases h6 with ⟨hnh6, hst6, hleft6, hright6⟩
  -- step 7: backToOrigin on the padded blank, move left onto rightCell
  have hsc6 :
      (run (encodeSimTM (σ := σ) tm) [] 6).scanned = .cell none :=
    scanned_eq_of_right_cons _ hright6
  have hδ6 :
      (encodeSimTM (σ := σ) tm).δ
          (run (encodeSimTM (σ := σ) tm) [] 6).state
          (run (encodeSimTM (σ := σ) tm) [] 6).scanned =
        (.pre .backToOrigin, .cell none, .left) := by
    rw [encodeSimTM_δ, hst6, hsc6, encodeSimDelta_backToOrigin_not_origin]
    · rfl
    · exact isOriginCell_blank
  have hstep6 :
      run (encodeSimTM (σ := σ) tm) [] 7 =
        step (encodeSimTM (σ := σ) tm)
          (run (encodeSimTM (σ := σ) tm) [] 6) hnh6 :=
    run_succ_of_not_halting _ _ _ hnh6
  have hleft6' :
      (run (encodeSimTM (σ := σ) tm) [] 6).leftRev =
        .cell (some (rightCell k true)) ::
          [.cell (some (originCell k)), .cell none] := by
    simpa using hleft6
  have h7 :
      ¬ (run (encodeSimTM (σ := σ) tm) [] 7).IsHalting ∧
      (run (encodeSimTM (σ := σ) tm) [] 7).state = .pre .backToOrigin ∧
      (run (encodeSimTM (σ := σ) tm) [] 7).leftRev =
        [.cell (some (originCell k)), .cell none] ∧
      (run (encodeSimTM (σ := σ) tm) [] 7).right =
        [.cell (some (rightCell k true)), .cell none] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep6, step_eq_applyDelta, hδ6, applyDelta_left (hleft := hleft6')]
      exact not_isHalting_pre (σ := σ) tm _ rfl
        ⟨not_accept_backToOrigin, not_reject_backToOrigin⟩
    · rw [hstep6, step_eq_applyDelta, hδ6, applyDelta_left (hleft := hleft6')]
    · rw [hstep6, step_eq_applyDelta, hδ6, applyDelta_left (hleft := hleft6')]
    · rw [hstep6, step_eq_applyDelta, hδ6, applyDelta_left (hleft := hleft6')]
      simp [hright6]
      rfl
  rcases h7 with ⟨hnh7, hst7, hleft7, hright7⟩
  -- step 8: backToOrigin on rightCell, move left onto origin
  have hsc7 :
      (run (encodeSimTM (σ := σ) tm) [] 7).scanned =
        .cell (some (rightCell k true)) :=
    scanned_eq_of_right_cons _ hright7
  have hδ7 :
      (encodeSimTM (σ := σ) tm).δ
          (run (encodeSimTM (σ := σ) tm) [] 7).state
          (run (encodeSimTM (σ := σ) tm) [] 7).scanned =
        (.pre .backToOrigin, .cell (some (rightCell k true)), .left) := by
    rw [encodeSimTM_δ, hst7, hsc7]
    refine encodeSimDelta_backToOrigin_not_origin (σ := σ) tm _ ?_
    simp [isOriginCell, rightCell]
  have hstep7 :
      run (encodeSimTM (σ := σ) tm) [] 8 =
        step (encodeSimTM (σ := σ) tm)
          (run (encodeSimTM (σ := σ) tm) [] 7) hnh7 :=
    run_succ_of_not_halting _ _ _ hnh7
  have hleft7' :
      (run (encodeSimTM (σ := σ) tm) [] 7).leftRev =
        .cell (some (originCell k)) :: [.cell none] := by
    simpa using hleft7
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep7, step_eq_applyDelta, hδ7, applyDelta_left (hleft := hleft7')]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_backToOrigin, not_reject_backToOrigin⟩
  · rw [hstep7, step_eq_applyDelta, hδ7, applyDelta_left (hleft := hleft7')]
  · rw [hstep7, step_eq_applyDelta, hδ7, applyDelta_left (hleft := hleft7')]
  · rw [hstep7, step_eq_applyDelta, hδ7, applyDelta_left (hleft := hleft7')]
    simp [hright7]
    rfl

/-- Lift a simulator word to official `encodeSimTM` tape symbols. -/
def encodeSimCells (cs : List (SimCell k Bool)) : List (EncodeSimΓ σ k) :=
  cs.map fun c => .cell (some c)

omit [DecidableEq σ] in
theorem encodeSimCells_simEncode_nil :
    encodeSimCells (σ := σ)
        (simEncode (k := k) (encWord σ ([] : List σ))) =
      [.cell (some (originCell k)), .cell (some (rightCell k true))] := by
  have hlen : (encWord σ ([] : List σ)).length = 0 := by
    simp [encWord_nil]
  have hz : originCell k = initialCell (k := k) (encWord σ ([] : List σ)) 0 :=
    originCell_eq_initialCell_zero k _
  have h1 : rightCell k true =
      initialCell (k := k) (encWord σ ([] : List σ)) 1 := by
    have h := rightCell_eq_initialCell_last k (encWord σ ([] : List σ))
    rw [hlen] at h
    exact h
  simp [encodeSimCells, simEncode, hlen, hz, h1, List.range_succ, List.range_zero]

/-- After the empty-word shuttle, the cells from the origin through the
right mark are exactly `simEncode (encWord σ [])`. -/
theorem run_empty_ready_simEncode (tm : Turing.MultiTapeTM k Bool S) :
    (run (encodeSimTM (σ := σ) tm) ([] : List σ) 8).scanned =
      .cell (some (originCell k)) ∧
    (run (encodeSimTM (σ := σ) tm) ([] : List σ) 8).right.take 2 =
      encodeSimCells (σ := σ)
        (simEncode (k := k) (encWord σ ([] : List σ))) := by
  obtain ⟨_, _, _, hright⟩ := run_empty_ready (σ := σ) (k := k) tm
  refine ⟨scanned_eq_of_right_cons _ hright, ?_⟩
  rw [hright, encodeSimCells_simEncode_nil (σ := σ) (k := k)]
  rfl


/-! ### Iteration from an arbitrary official configuration -/

def runFrom {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) : ℕ → Config M
  | 0 => c
  | n + 1 =>
      let c' := runFrom c n
      if h : c'.IsHalting then c' else step M c' (fun hh => h hh)

theorem runFrom_zero {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) : runFrom c 0 = c :=
  rfl

theorem runFrom_succ_of_not_halting {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (n : ℕ)
    (h : ¬ (runFrom c n).IsHalting) :
    runFrom c (n + 1) = step M (runFrom c n) h := by
  simp [runFrom, h]

theorem run_eq_runFrom {τ : Type} [DecidableEq τ] [Fintype τ]
    (M : TuringMachine τ) (w : List τ) (n : ℕ) :
    run M w n = runFrom (init M w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [run, runFrom, ih]

theorem runFrom_add {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} (c : Config M) (n m : ℕ) :
    runFrom c (n + m) = runFrom (runFrom c n) m := by
  induction m with
  | zero => simp [runFrom]
  | succ m ih =>
      simp [runFrom, Nat.add_succ, ih]

theorem run_add {τ : Type} [DecidableEq τ] [Fintype τ]
    (M : TuringMachine τ) (w : List τ) (n m : ℕ) :
    run M w (n + m) = runFrom (run M w n) m := by
  rw [run_eq_runFrom, run_eq_runFrom, runFrom_add]

theorem step_encode (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (hnh : ¬ c.IsHalting) :
    step (encodeSimTM (σ := σ) tm) c hnh =
      applyDelta (encodeSimTM (σ := σ) tm) c
        (encodeSimDelta (σ := σ) tm c.state c.scanned).1
        (encodeSimDelta (σ := σ) tm c.state c.scanned).2.1
        (encodeSimDelta (σ := σ) tm c.state c.scanned).2.2 := by
  rw [step_eq_applyDelta, encodeSimTM_δ]

theorem step_encode_of (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (hnh : ¬ c.IsHalting)
    {q' : EncodeSimState σ k S} {s' : EncodeSimΓ σ k} {dir : Dir}
    (hδ : encodeSimDelta (σ := σ) tm c.state c.scanned = (q', s', dir)) :
    step (encodeSimTM (σ := σ) tm) c hnh =
      applyDelta (encodeSimTM (σ := σ) tm) c q' s' dir := by
  rw [step_encode, hδ]

omit [DecidableEq σ] in
theorem not_accept_toEnd (a : σ) (first : Bool) :
    PreState.toEnd (σ := σ) a first ≠ .accept := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_reject_toEnd (a : σ) (first : Bool) :
    PreState.toEnd (σ := σ) a first ≠ .reject := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_accept_writeBit (a : σ) (i : Fin (encWordWidth σ)) (first : Bool) :
    PreState.writeBit (σ := σ) a i first ≠ .accept := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_reject_writeBit (a : σ) (i : Fin (encWordWidth σ)) (first : Bool) :
    PreState.writeBit (σ := σ) a i first ≠ .reject := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_accept_toOrigin : PreState.toOrigin (σ := σ) ≠ .accept := by
  intro h; cases h

omit [DecidableEq σ] in
theorem not_reject_toOrigin : PreState.toOrigin (σ := σ) ≠ .reject := by
  intro h; cases h

/-! ### Mid-encoding predicate -/

/-- Mid-encoding after `j` official symbols have been written. An extra
block of left-end blanks may remain after the first left-end bounce
(`j = 0`); later phases never inspect those trailing blanks. -/
def IsShuttleMid (tm : Turing.MultiTapeTM k Bool S) (w : List σ)
    (j : ℕ) (c : Config (encodeSimTM (σ := σ) tm)) : Prop :=
  j ≤ w.length ∧
  ¬ c.IsHalting ∧
  c.state = .pre (.seekLeft (decide (j = 0))) ∧
  (∃ e, c.leftRev =
    shuttleLeftRev (k := k) w j ++ List.replicate e (.cell none)) ∧
  c.right = shuttleRight (k := k) w j

theorem isShuttleMid_zero (tm : Turing.MultiTapeTM k Bool S) (w : List σ) :
    IsShuttleMid tm w 0
      (run (encodeSimTM (σ := σ) tm) w (w.length + 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := run_shuttle_mid_zero tm w
  refine ⟨Nat.zero_le _, h1, h2, ⟨0, ?_⟩, h4⟩
  rw [h3]
  exact (List.append_nil _).symm

/-! ### `seekLeft` walk from the origin across remaining official symbols -/

/-- One step of `seekLeft` on the origin with an empty left tape. -/
theorem runFrom_seekLeft_off_origin_end (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.seekLeft first))
    (hleft : c.leftRev = [])
    (hright : c.right = .cell (some (originCell k)) :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.seekLeft first) ∧
    (runFrom c 1).leftRev = [] ∧
    (runFrom c 1).right =
      .cell none :: .cell (some (originCell k)) :: ys := by
  have hsc : c.scanned = .cell (some (originCell k)) :=
    scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.seekLeft first), .cell (some (originCell k)), .left) := by
    rw [hst, hsc, encodeSimDelta_seekLeft_origin]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_seekLeft first, not_reject_seekLeft first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft, hright, encodeSimTM_blank]
    try rfl

/-- One step of `seekLeft` on the origin with a nonempty left tape. -/
theorem runFrom_seekLeft_off_origin_cons (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (b : EncodeSimΓ σ k) (rest ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.seekLeft first))
    (hleft : c.leftRev = b :: rest)
    (hright : c.right = .cell (some (originCell k)) :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.seekLeft first) ∧
    (runFrom c 1).leftRev = rest ∧
    (runFrom c 1).right = b :: .cell (some (originCell k)) :: ys := by
  have hsc : c.scanned = .cell (some (originCell k)) :=
    scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.seekLeft first), .cell (some (originCell k)), .left) := by
    rw [hst, hsc, encodeSimDelta_seekLeft_origin]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_seekLeft first, not_reject_seekLeft first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft, hright, encodeSimTM_blank]
    try rfl

/-- One step of `seekLeft` on an official symbol with an empty left tape. -/
theorem runFrom_seekLeft_on_orig_end (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (a : σ) (ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.seekLeft first))
    (hleft : c.leftRev = [])
    (hright : c.right = .orig a :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.seekLeft first) ∧
    (runFrom c 1).leftRev = [] ∧
    (runFrom c 1).right = .cell none :: .orig a :: ys := by
  have hsc : c.scanned = .orig a := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.seekLeft first), .orig a, .left) := by
    rw [hst, hsc, encodeSimDelta_seekLeft_orig]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_seekLeft first, not_reject_seekLeft first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft, hright, encodeSimTM_blank]
    try rfl

/-- One step of `seekLeft` on an official symbol with a nonempty left tape. -/
theorem runFrom_seekLeft_on_orig_cons (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (a : σ) (b : EncodeSimΓ σ k) (rest ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.seekLeft first))
    (hleft : c.leftRev = b :: rest)
    (hright : c.right = .orig a :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.seekLeft first) ∧
    (runFrom c 1).leftRev = rest ∧
    (runFrom c 1).right = b :: .orig a :: ys := by
  have hsc : c.scanned = .orig a := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.seekLeft first), .orig a, .left) := by
    rw [hst, hsc, encodeSimDelta_seekLeft_orig]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_seekLeft first, not_reject_seekLeft first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft, hright, encodeSimTM_blank]
    try rfl


omit [DecidableEq σ] [Fintype σ] in
theorem reverse_map_orig_of_concat (xs : List σ) (a : σ) :
    ((xs ++ [a]).map (EncodeSimΓ.orig (k := k))).reverse =
      EncodeSimΓ.orig (k := k) a ::
        (xs.map (EncodeSimΓ.orig (k := k))).reverse := by
  simp [List.map_append, List.reverse_append]

omit [DecidableEq σ] [Fintype σ] in
omit [DecidableEq σ] [Fintype σ] in
theorem reverse_map_orig_getLast (xs : List σ) (h : xs ≠ []) :
    (xs.map (EncodeSimΓ.orig (k := k))).reverse =
      EncodeSimΓ.orig (k := k) (xs.getLast h) ::
        ((xs.take (xs.length - 1)).map (EncodeSimΓ.orig (k := k))).reverse := by
  conv => lhs; rw [← List.take_append_getLast xs h]
  exact reverse_map_orig_of_concat _ _

omit [DecidableEq σ] [Fintype σ] in
theorem drop_pred_length_eq_getLast (xs : List σ) (h : xs ≠ []) :
    xs.drop (xs.length - 1) = [xs.getLast h] := by
  have hpos : 0 < xs.length := List.length_pos_iff.mpr h
  have hlt : xs.length - 1 < xs.length := Nat.sub_one_lt (Nat.ne_zero_of_lt hpos)
  rw [List.drop_eq_getElem_cons hlt, Nat.sub_add_cancel hpos, List.drop_length,
    List.getLast_eq_getElem]

/-- Starting on official symbol `a` with official symbols `pre` to the left,
`seekLeft` walks to the leftmost of `pre ++ [a]`. -/
theorem runFrom_seekLeft_walk_on_orig (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (pre : List σ) (a : σ) (rest suffix : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.seekLeft first))
    (hleft : c.leftRev =
      (pre.map (EncodeSimΓ.orig (k := k))).reverse ++ rest)
    (hright : c.right = .orig a :: suffix) :
    ¬ (runFrom c pre.length).IsHalting ∧
    (runFrom c pre.length).state = .pre (.seekLeft first) ∧
    (runFrom c pre.length).leftRev = rest ∧
    (runFrom c pre.length).right =
      (pre ++ [a]).map (EncodeSimΓ.orig (k := k)) ++ suffix := by
  induction pre using List.reverseRecOn generalizing c a suffix with
  | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [runFrom_zero] using hnh
      · simpa [runFrom_zero] using hst
      · simpa [runFrom_zero] using hleft
      · simpa [runFrom_zero] using hright
  | append_singleton pre b ih =>
      have hcons :
          c.leftRev =
            EncodeSimΓ.orig (k := k) b ::
              ((pre.map (EncodeSimΓ.orig (k := k))).reverse ++ rest) := by
        rw [hleft, reverse_map_orig_of_concat]
        rfl
      have hone :=
        runFrom_seekLeft_on_orig_cons (tm := tm) (c := c) first a
          (.orig b)
          ((pre.map (EncodeSimΓ.orig (k := k))).reverse ++ rest)
          suffix hnh hst hcons hright
      have hih :=
        ih (c := runFrom c 1) (a := b)
          (suffix := EncodeSimΓ.orig (k := k) a :: suffix)
          hone.1 hone.2.1 hone.2.2.1 (by
            exact hone.2.2.2)
      have hadd :
          runFrom c (pre ++ [b]).length =
            runFrom (runFrom c 1) pre.length := by
        simp
        rw [Nat.add_comm]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c 1 pre.length
      rw [hadd]
      refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
      rw [hih.2.2.2]
      simp [List.map_append]
      rfl

/-- After `|xs|` left-moves of `seekLeft` from the origin, the remaining
official symbols sit to the right of the head (or the head is still on
the origin, if `xs` is empty). -/
theorem runFrom_seekLeft_walk (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (xs : List σ) (rest ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.seekLeft first))
    (hleft : c.leftRev =
      (xs.map (EncodeSimΓ.orig (k := k))).reverse ++ rest)
    (hright : c.right = .cell (some (originCell k)) :: ys) :
    ¬ (runFrom c xs.length).IsHalting ∧
    (runFrom c xs.length).state = .pre (.seekLeft first) ∧
    (runFrom c xs.length).leftRev = rest ∧
    (runFrom c xs.length).right =
      xs.map (EncodeSimΓ.orig (k := k)) ++
        .cell (some (originCell k)) :: ys := by
  if hxs : xs = [] then
      subst hxs
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [runFrom_zero] using hnh
      · simpa [runFrom_zero] using hst
      · simpa [runFrom_zero] using hleft
      · simpa [runFrom_zero] using hright
  else
      have hxsne : xs ≠ [] := hxs
      have hcons :
          c.leftRev =
            EncodeSimΓ.orig (k := k) (xs.getLast hxsne) ::
              (((xs.take (xs.length - 1)).map
                (EncodeSimΓ.orig (k := k))).reverse ++ rest) := by
        rw [hleft, reverse_map_orig_getLast xs hxsne]
        rfl
      have hone :=
        runFrom_seekLeft_off_origin_cons (tm := tm) (c := c) first
          (.orig (xs.getLast hxsne))
          (((xs.take (xs.length - 1)).map
            (EncodeSimΓ.orig (k := k))).reverse ++ rest)
          ys hnh hst hcons hright
      have hwalk :=
        runFrom_seekLeft_walk_on_orig (tm := tm) (c := runFrom c 1) first
          (xs.take (xs.length - 1)) (xs.getLast hxsne) rest
          (.cell (some (originCell k)) :: ys)
          hone.1 hone.2.1 hone.2.2.1 (by
            exact hone.2.2.2)
      have hadd :
          runFrom c xs.length =
            runFrom (runFrom c 1) (xs.take (xs.length - 1)).length := by
        have hpos : 0 < xs.length := List.length_pos_iff.mpr hxsne
        have htake : (xs.take (xs.length - 1)).length = xs.length - 1 :=
          List.length_take_of_le (Nat.sub_le _ _)
        have hlen : xs.length = 1 + (xs.length - 1) := by omega
        conv => lhs; rw [hlen]
        conv => rhs; rw [htake]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c 1 (xs.length - 1)
      rw [hadd]
      refine ⟨hwalk.1, hwalk.2.1, hwalk.2.2.1, ?_⟩
      rw [hwalk.2.2.2, List.take_append_getLast xs hxsne]

theorem runFrom_seekLeft_on_blank (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.seekLeft first))
    (hright : c.right = .cell none :: ys)
    (hys : ys ≠ []) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.inspect first) ∧
    (runFrom c 1).leftRev = .cell none :: c.leftRev ∧
    (runFrom c 1).right = ys := by
  have hsc : c.scanned = .cell none := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.inspect first), .cell none, .right) := by
    rw [hst, hsc, encodeSimDelta_seekLeft_blank]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail ≠ [] := by
    rw [hright]
    exact hys
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_inspect first, not_reject_inspect first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    try rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rw [hright]
    rfl

/-- One `seekLeft` step from the cell reached by `runFrom_seekLeft_walk`
lands on a blank immediately to the left (a fresh end-of-tape blank when
the left tape is empty). -/
theorem runFrom_seekLeft_step_onto_blank (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (xs : List σ) (n : ℕ) (ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.seekLeft first))
    (hleft : c.leftRev = List.replicate n (.cell none))
    (hright : c.right =
      xs.map (EncodeSimΓ.orig (k := k)) ++
        .cell (some (originCell k)) :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.seekLeft first) ∧
    (runFrom c 1).leftRev = List.replicate (n - 1) (.cell none) ∧
    (runFrom c 1).right =
      .cell none ::
        (xs.map (EncodeSimΓ.orig (k := k)) ++
          .cell (some (originCell k)) :: ys) := by
  if hxs : xs = [] then
    subst hxs
    have hr : c.right = .cell (some (originCell k)) :: ys := by
      simpa using hright
    if hn : n = 0 then
      subst hn
      have hl : c.leftRev = [] := by simpa using hleft
      simpa [List.replicate] using
        runFrom_seekLeft_off_origin_end (tm := tm) (c := c) first ys
          hnh hst hl hr
    else
      have hrep :
          List.replicate n (EncodeSimΓ.cell (σ := σ) (k := k) none) =
            EncodeSimΓ.cell (σ := σ) (k := k) none ::
              List.replicate (n - 1)
                (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
        have hn' : n = n - 1 + 1 := by omega
        rw [hn']
        exact List.replicate_succ
      have hl :
          c.leftRev =
            .cell none :: List.replicate (n - 1) (.cell none) :=
        hleft.trans hrep
      exact
        runFrom_seekLeft_off_origin_cons (tm := tm) (c := c) first
          (.cell none) (List.replicate (n - 1) (.cell none)) ys
          hnh hst hl hr
  else
    obtain ⟨a, xs', rfl⟩ := List.exists_cons_of_ne_nil hxs
    have hr :
        c.right =
          .orig a ::
            (xs'.map (EncodeSimΓ.orig (k := k)) ++
              .cell (some (originCell k)) :: ys) := by
      rw [hright, List.map_cons]
      rfl
    if hn : n = 0 then
      subst hn
      have hl : c.leftRev = [] := by simpa using hleft
      simpa [List.replicate, List.map_cons] using
        runFrom_seekLeft_on_orig_end (tm := tm) (c := c) first a
          (xs'.map (EncodeSimΓ.orig (k := k)) ++
            .cell (some (originCell k)) :: ys)
          hnh hst hl hr
    else
      have hrep :
          List.replicate n (EncodeSimΓ.cell (σ := σ) (k := k) none) =
            EncodeSimΓ.cell (σ := σ) (k := k) none ::
              List.replicate (n - 1)
                (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
        have hn' : n = n - 1 + 1 := by omega
        rw [hn']
        exact List.replicate_succ
      have hl :
          c.leftRev =
            .cell none :: List.replicate (n - 1) (.cell none) :=
        hleft.trans hrep
      have hstep :=
        runFrom_seekLeft_on_orig_cons (tm := tm) (c := c) first a
          (.cell none) (List.replicate (n - 1) (.cell none))
          (xs'.map (EncodeSimΓ.orig (k := k)) ++
            .cell (some (originCell k)) :: ys)
          hnh hst hl hr
      refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
      rw [hstep.2.2.2, List.map_cons]
      rfl

/-- From a mid-style `seekLeft` configuration, `xs.length + 2` steps
turn around on the first blank to the left of the remaining official
symbols and re-enter `inspect` on the leftmost remaining official
symbol (or on the origin, if none remain). When the left tape was
empty, a single end-of-tape blank is created. -/
theorem runFrom_seekLeft_to_inspect (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (xs : List σ) (n : ℕ) (ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.seekLeft first))
    (hleft : c.leftRev =
      (xs.map (EncodeSimΓ.orig (k := k))).reverse ++
        List.replicate n (.cell none))
    (hright : c.right = .cell (some (originCell k)) :: ys) :
    ¬ (runFrom c (xs.length + 2)).IsHalting ∧
    (runFrom c (xs.length + 2)).state = .pre (.inspect first) ∧
    (runFrom c (xs.length + 2)).leftRev =
      List.replicate (n - 1 + 1) (.cell none) ∧
    (runFrom c (xs.length + 2)).right =
      xs.map (EncodeSimΓ.orig (k := k)) ++
        .cell (some (originCell k)) :: ys := by
  have hwalk :=
    runFrom_seekLeft_walk (tm := tm) (c := c) first xs
      (List.replicate n (.cell none)) ys hnh hst hleft hright
  have honto :=
    runFrom_seekLeft_step_onto_blank (tm := tm)
      (c := runFrom c xs.length) first xs n ys
      hwalk.1 hwalk.2.1 hwalk.2.2.1 hwalk.2.2.2
  have htail :
      (xs.map (EncodeSimΓ.orig (k := k)) ++
        .cell (some (originCell k)) :: ys) ≠ [] := by
    simp
  have hon :=
    runFrom_seekLeft_on_blank (tm := tm)
      (c := runFrom (runFrom c xs.length) 1) first
      (xs.map (EncodeSimΓ.orig (k := k)) ++
        .cell (some (originCell k)) :: ys)
      honto.1 honto.2.1 honto.2.2.2 htail
  have hadd :
      runFrom c (xs.length + 2) =
        runFrom (runFrom (runFrom c xs.length) 1) 1 := by
    have h1 : runFrom c (xs.length + 1) =
        runFrom (runFrom c xs.length) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c xs.length 1
    have h2 : runFrom c (xs.length + 2) =
        runFrom (runFrom c (xs.length + 1)) 1 := by
      have : xs.length + 2 = xs.length + 1 + 1 := rfl
      rw [this]
      exact runFrom_add (M := encodeSimTM (σ := σ) tm) c (xs.length + 1) 1
    rw [h2, h1]
  rw [hadd]
  refine ⟨hon.1, hon.2.1, ?_, hon.2.2.2⟩
  rw [hon.2.2.1, honto.2.2.1]
  exact List.replicate_succ.symm

/-! ### Encoding layout used by one-symbol shuttle steps -/

theorem encWord_append (u v : List σ) :
    encWord σ (u ++ v) = encWord σ u ++ encWord σ v := by
  simpa [encWord_apply] using Cslib.Encoding.encList_append (encFintype σ) u v

theorem encWord_concat_singleton (u : List σ) (a : σ) :
    encWord σ (u ++ [a]) = encWord σ u ++ symbolCode σ a := by
  have ha : encWord σ [a] = symbolCode σ a := by
    rw [encWord_eq_flatMap_symbolCode]
    simp [symbolCode]
  rw [encWord_append, ha]

omit [DecidableEq σ] [Fintype σ] in
theorem ne_cell_none_of_mem_bitCells (bits : List Bool)
    {s : EncodeSimΓ σ k} (hs : s ∈ bitCells (k := k) bits) :
    s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none := by
  simp [bitCells] at hs
  rcases hs with ⟨i, b, _, rfl⟩
  intro h
  cases h

omit [DecidableEq σ] [Fintype σ] in
theorem ne_cell_none_orig (a : σ) :
    EncodeSimΓ.orig (k := k) a ≠ EncodeSimΓ.cell (σ := σ) (k := k) none := by
  intro h
  cases h

omit [DecidableEq σ] [Fintype σ] in
theorem ne_cell_none_origin :
    EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ≠
      EncodeSimΓ.cell (σ := σ) (k := k) none := by
  intro h
  cases h

omit [DecidableEq σ] [Fintype σ] in
theorem ne_cell_none_bit (b isHead : Bool) :
    EncodeSimΓ.cell (σ := σ) (k := k) (some (bitCell k b isHead)) ≠
      EncodeSimΓ.cell (σ := σ) (k := k) none := by
  intro h
  cases h

/-- One `inspect` step on an official symbol erases it and enters `toEnd`. -/
theorem runFrom_inspect_orig (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (a : σ) (L ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.inspect first))
    (hleft : c.leftRev = L)
    (hright : c.right = .orig a :: ys)
    (hys : ys ≠ []) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.toEnd a first) ∧
    (runFrom c 1).leftRev =
      EncodeSimΓ.cell (σ := σ) (k := k) none :: L ∧
    (runFrom c 1).right = ys := by
  have hsc : c.scanned = .orig a := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.toEnd a first), .cell none, .right) := by
    rw [hst, hsc, encodeSimDelta_inspect_orig]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail ≠ [] := by
    rw [hright]
    exact hys
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_toEnd a first, not_reject_toEnd a first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rw [hright]
    rfl

/-- One `inspect` step on the origin enters `writeRightSeek`. -/
theorem runFrom_inspect_origin (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (L ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.inspect first))
    (hleft : c.leftRev = L)
    (hright : c.right = .cell (some (originCell k)) :: ys)
    (hys : ys ≠ []) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.writeRightSeek first) ∧
    (runFrom c 1).leftRev = .cell (some (originCell k)) :: L ∧
    (runFrom c 1).right = ys := by
  have hsc : c.scanned = .cell (some (originCell k)) :=
    scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.writeRightSeek first), .cell (some (originCell k)), .right) := by
    rw [hst, hsc, encodeSimDelta_inspect_origin]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail ≠ [] := by
    rw [hright]
    exact hys
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_writeRightSeek first, not_reject_writeRightSeek first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rw [hright]
    rfl

/-- One `toEnd` step across a non-blank cell with a nonempty tail. -/
theorem runFrom_toEnd_skip_one (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (s : EncodeSimΓ σ k) (L ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.toEnd a first))
    (hleft : c.leftRev = L)
    (hright : c.right = s :: ys)
    (hs : s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none)
    (hys : ys ≠ []) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.toEnd a first) ∧
    (runFrom c 1).leftRev = s :: L ∧
    (runFrom c 1).right = ys := by
  have hsc : c.scanned = s := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.toEnd a first), s, .right) := by
    rw [hst, hsc]
    cases s with
    | orig _ => rw [encodeSimDelta_toEnd_orig]
    | cell c =>
        cases c with
        | none => exact (hs rfl).elim
        | some _ =>
            exact encodeSimDelta_toEnd_cell (σ := σ) tm a first _
              (by intro h; cases h)
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail ≠ [] := by
    rw [hright]
    exact hys
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_toEnd a first, not_reject_toEnd a first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rw [hright]
    rfl

/-- One `toEnd` step across a non-blank last cell, creating a trailing blank. -/
theorem runFrom_toEnd_skip_one_end (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (s : EncodeSimΓ σ k) (L : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.toEnd a first))
    (hleft : c.leftRev = L)
    (hright : c.right = [s])
    (hs : s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.toEnd a first) ∧
    (runFrom c 1).leftRev = s :: L ∧
    (runFrom c 1).right =
      [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  have hsc : c.scanned = s := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.toEnd a first), s, .right) := by
    rw [hst, hsc]
    cases s with
    | orig _ => rw [encodeSimDelta_toEnd_orig]
    | cell c =>
        cases c with
        | none => exact (hs rfl).elim
        | some _ =>
            exact encodeSimDelta_toEnd_cell (σ := σ) tm a first _
              (by intro h; cases h)
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail = [] := by
    simp [hright]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_toEnd a first, not_reject_toEnd a first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank]
    rfl

/-- `toEnd` walks a block of non-blank cells that is followed by a
nonempty `rest`, and stops on `rest`. -/
theorem runFrom_toEnd_skip (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (cs rest L : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.toEnd a first))
    (hleft : c.leftRev = L)
    (hright : c.right = cs ++ rest)
    (hall : ∀ s ∈ cs, s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none)
    (hrest : rest ≠ []) :
    ¬ (runFrom c cs.length).IsHalting ∧
    (runFrom c cs.length).state = .pre (.toEnd a first) ∧
    (runFrom c cs.length).leftRev = cs.reverse ++ L ∧
    (runFrom c cs.length).right = rest := by
  induction cs generalizing c L with
  | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [runFrom_zero] using hnh
      · simpa [runFrom_zero] using hst
      · simpa [runFrom_zero] using hleft
      · simpa [runFrom_zero] using hright
  | cons s cs ih =>
      have hs : s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none :=
        hall s (by simp)
      have hrest' : cs ++ rest ≠ [] := by
        cases cs with
        | nil => simpa using hrest
        | cons _ _ => simp
      have hone :=
        runFrom_toEnd_skip_one (tm := tm) (c := c) a first s L (cs ++ rest)
          hnh hst hleft (by simpa using hright) hs hrest'
      have hih :=
        ih (c := runFrom c 1) (L := s :: L) hone.1 hone.2.1
          hone.2.2.1 (by exact hone.2.2.2)
          (fun t ht => hall t (by simp [ht]))
      have hadd :
          runFrom c (s :: cs).length = runFrom (runFrom c 1) cs.length := by
        simp
        rw [Nat.add_comm]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c 1 cs.length
      rw [hadd]
      refine ⟨hih.1, hih.2.1, ?_, hih.2.2.2⟩
      rw [hih.2.2.1]
      simp [List.reverse_cons, List.append_assoc]
      rfl

/-- `toEnd` walks a nonempty block of non-blank cells all the way to the
right end and sits on a fresh blank. -/
theorem runFrom_toEnd_skip_end (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (cs L : List (EncodeSimΓ σ k))
    (hcs : cs ≠ [])
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.toEnd a first))
    (hleft : c.leftRev = L)
    (hright : c.right = cs)
    (hall : ∀ s ∈ cs, s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none) :
    ¬ (runFrom c cs.length).IsHalting ∧
    (runFrom c cs.length).state = .pre (.toEnd a first) ∧
    (runFrom c cs.length).leftRev = cs.reverse ++ L ∧
    (runFrom c cs.length).right =
      [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  have hsplit := (List.dropLast_append_getLast hcs).symm
  have hpre :=
    runFrom_toEnd_skip (tm := tm) (c := c) a first
      cs.dropLast [cs.getLast hcs] L
      hnh hst hleft (by rw [hright]; exact hsplit)
      (fun t ht => hall t (List.dropLast_subset cs ht))
      (List.cons_ne_nil _ _)
  have hone :=
    runFrom_toEnd_skip_one_end (tm := tm)
      (c := runFrom c cs.dropLast.length) a first (cs.getLast hcs)
      (cs.dropLast.reverse ++ L)
      hpre.1 hpre.2.1 hpre.2.2.1 (by rw [hpre.2.2.2])
      (hall _ (List.getLast_mem hcs))
  have hadd :
      runFrom c cs.length =
        runFrom (runFrom c cs.dropLast.length) 1 := by
    have hlen : cs.length = cs.dropLast.length + 1 := by
      rw [List.length_dropLast]
      exact (Nat.sub_add_cancel (List.length_pos_iff.mpr hcs)).symm
    rw [hlen]
    exact runFrom_add (M := encodeSimTM (σ := σ) tm) c
      cs.dropLast.length 1
  rw [hadd]
  refine ⟨hone.1, hone.2.1, ?_, hone.2.2.2⟩
  rw [hone.2.2.1]
  have hrs : cs.reverse = cs.getLast hcs :: cs.dropLast.reverse := by
    conv => lhs; rw [← List.dropLast_append_getLast hcs]
    simp [List.reverse_append]
  rw [hrs]
  rfl

/-! ### Writing one official symbol's bits -/

/-- Official cells produced when writing `symbolCode σ a`. The input-head
flag is set only on the first bit, and only when `first` is true. -/
noncomputable def symbolCells (a : σ) (first : Bool) :
    List (EncodeSimΓ σ k) :=
  (symbolCode σ a).mapIdx fun i b =>
    .cell (some (bitCell k b (if i = 0 then first else false)))

omit [DecidableEq σ] in
theorem length_symbolCells (a : σ) (first : Bool) :
    (symbolCells (k := k) a first).length = encWordWidth σ := by
  simp [symbolCells, length_symbolCode]

omit [DecidableEq σ] in
theorem symbolCells_eq_bitCells_of_first (a : σ) :
    symbolCells (k := k) a true = bitCells (k := k) (symbolCode σ a) := by
  unfold symbolCells bitCells
  congr 1
  funext i b
  cases (Nat.decEq i 0) <;> simp

/-- First `toEnd` step on a trailing blank: if the symbol is wider than
one bit, write bit 0 and continue in `writeBit`; otherwise enter
`toOrigin` and move left. -/
theorem runFrom_toEnd_write_first_continue (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (L : List (EncodeSimΓ σ k))
    (hW : 1 < encWordWidth σ)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.toEnd a first))
    (hleft : c.leftRev = L)
    (hright : c.right = [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    let i0 : Fin (encWordWidth σ) := ⟨0, encWordWidth_pos σ⟩
    let written : EncodeSimΓ σ k :=
      .cell (some (bitCell k (symbolCodeBit a i0) first))
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.writeBit a ⟨1, hW⟩ false) ∧
    (runFrom c 1).leftRev = written :: L ∧
    (runFrom c 1).right =
      [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  have hsc : c.scanned = .cell none := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.writeBit a ⟨1, hW⟩ false),
          .cell (some (bitCell k (symbolCodeBit a ⟨0, encWordWidth_pos σ⟩) first)),
          .right) := by
    rw [hst, hsc, encodeSimDelta_toEnd_blank]
    simp [hW]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail = [] := by
    simp [hright]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_writeBit a ⟨1, hW⟩ false,
        not_reject_writeBit a ⟨1, hW⟩ false⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank]
    rfl

theorem runFrom_toEnd_write_first_done (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (b : EncodeSimΓ σ k) (L : List (EncodeSimΓ σ k))
    (hW : encWordWidth σ = 1)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.toEnd a first))
    (hleft : c.leftRev = b :: L)
    (hright : c.right = [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    let i0 : Fin (encWordWidth σ) := ⟨0, encWordWidth_pos σ⟩
    let written : EncodeSimΓ σ k :=
      .cell (some (bitCell k (symbolCodeBit a i0) first))
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre .toOrigin ∧
    (runFrom c 1).leftRev = L ∧
    (runFrom c 1).right = b :: written ::
      ([] : List (EncodeSimΓ σ k)) := by
  have hsc : c.scanned = .cell none := scanned_eq_of_right_cons _ hright
  have hnotlt : ¬ 1 < encWordWidth σ := by
    omega
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre .toOrigin,
          .cell (some (bitCell k (symbolCodeBit a ⟨0, encWordWidth_pos σ⟩) first)),
          .left) := by
    rw [hst, hsc, encodeSimDelta_toEnd_blank]
    simp [hnotlt]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_toOrigin, not_reject_toOrigin⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft, hright]
    rfl

/-- A non-final `writeBit` step writes the current bit, moves right onto a
fresh blank, and continues with the next index. -/
theorem runFrom_writeBit_continue (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ)
    (i : Fin (encWordWidth σ)) (first : Bool)
    (L : List (EncodeSimΓ σ k))
    (hi : i.val + 1 < encWordWidth σ)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.writeBit a i first))
    (hleft : c.leftRev = L)
    (hright : c.right = [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    let written : EncodeSimΓ σ k :=
      .cell (some (bitCell k (symbolCodeBit a i) first))
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.writeBit a ⟨i.val + 1, hi⟩ false) ∧
    (runFrom c 1).leftRev = written :: L ∧
    (runFrom c 1).right =
      [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  have hsc : c.scanned = .cell none := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.writeBit a ⟨i.val + 1, hi⟩ false),
          .cell (some (bitCell k (symbolCodeBit a i) first)),
          .right) := by
    rw [hst, hsc, encodeSimDelta_writeBit]
    simp [hi]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail = [] := by
    simp [hright]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_writeBit a ⟨i.val + 1, hi⟩ false,
        not_reject_writeBit a ⟨i.val + 1, hi⟩ false⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank]
    rfl

/-- The last `writeBit` step writes the final bit, enters `toOrigin`, and
moves left onto the previously written cell. -/
theorem runFrom_writeBit_last (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ)
    (i : Fin (encWordWidth σ)) (first : Bool)
    (b : EncodeSimΓ σ k) (L : List (EncodeSimΓ σ k))
    (hi : ¬ i.val + 1 < encWordWidth σ)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.writeBit a i first))
    (hleft : c.leftRev = b :: L)
    (hright : c.right = [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    let written : EncodeSimΓ σ k :=
      .cell (some (bitCell k (symbolCodeBit a i) first))
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre .toOrigin ∧
    (runFrom c 1).leftRev = L ∧
    (runFrom c 1).right = b :: written ::
      ([] : List (EncodeSimΓ σ k)) := by
  have hsc : c.scanned = .cell none := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre .toOrigin,
          .cell (some (bitCell k (symbolCodeBit a i) first)),
          .left) := by
    rw [hst, hsc, encodeSimDelta_writeBit]
    simp [hi]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_toOrigin, not_reject_toOrigin⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft, hright]
    rfl

omit [DecidableEq σ] in
theorem symbolCells_get (a : σ) (first : Bool)
    (i : ℕ) (hi : i < encWordWidth σ) :
    (symbolCells (k := k) a first)[i]'(by
        rw [length_symbolCells]; exact hi) =
      .cell (some (bitCell k (symbolCodeBit a ⟨i, hi⟩)
        (if i = 0 then first else false))) := by
  simp [symbolCells, symbolCodeBit, length_symbolCode, List.getElem_mapIdx]

omit [DecidableEq σ] in
theorem symbolCells_take_succ (a : σ) (first : Bool)
    (i : ℕ) (hi : i < encWordWidth σ) :
    (symbolCells (k := k) a first).take (i + 1) =
      (symbolCells (k := k) a first).take i ++
        [(symbolCells (k := k) a first)[i]'(by
          rw [length_symbolCells]; exact hi)] :=
  List.take_succ_eq_append_getElem (by
    rw [length_symbolCells]
    exact hi)

omit [DecidableEq σ] in
theorem symbolCells_take_reverse_cons (a : σ) (first : Bool)
    (i : ℕ) (hi0 : 0 < i) (hi : i ≤ encWordWidth σ) :
    ((symbolCells (k := k) a first).take i).reverse =
      (symbolCells (k := k) a first)[i - 1]'(by
          rw [length_symbolCells]; omega) ::
        ((symbolCells (k := k) a first).take (i - 1)).reverse := by
  have hsplit :
      (symbolCells (k := k) a first).take i =
        (symbolCells (k := k) a first).take (i - 1) ++
          [(symbolCells (k := k) a first)[i - 1]'(by
            rw [length_symbolCells]; omega)] := by
    conv => lhs; rw [← Nat.sub_add_cancel hi0]
    exact List.take_succ_eq_append_getElem (by
      rw [length_symbolCells]; omega)
  rw [hsplit, List.reverse_append]
  simp

omit [DecidableEq σ] in
theorem symbolCells_drop_pred_last (a : σ) (first : Bool)
    (i : ℕ) (hi0 : 0 < i) (hi : i < encWordWidth σ)
    (hlast : ¬ i + 1 < encWordWidth σ) :
    (symbolCells (k := k) a first).drop (i - 1) =
      [(symbolCells (k := k) a first)[i - 1]'(by
          rw [length_symbolCells]; omega),
        (symbolCells (k := k) a first)[i]'(by
          rw [length_symbolCells]; exact hi)] := by
  have hlen : (symbolCells (k := k) a first).length = encWordWidth σ :=
    length_symbolCells a first
  have hW : encWordWidth σ = i + 1 := by omega
  have hlt1 : i - 1 < (symbolCells (k := k) a first).length := by
    rw [hlen]; omega
  have hlt2 : i < (symbolCells (k := k) a first).length := by
    rw [hlen]; exact hi
  have hsucc : i - 1 + 1 = i := by omega
  rw [List.drop_eq_getElem_cons hlt1, hsucc, List.drop_eq_getElem_cons hlt2]
  have hnil : (symbolCells (k := k) a first).drop (i + 1) = [] := by
    rw [List.drop_eq_nil_iff, hlen]
    omega
  rw [hnil]

/-- From `writeBit` at a positive Nat index on a trailing blank, the
remaining bits (including the current one) are written in
`encWordWidth - i` steps, ending in `toOrigin` with the head on the
second-to-last new cell. -/
theorem runFrom_writeBit_finish_from (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (L : List (EncodeSimΓ σ k))
    (i : ℕ) (hi : i < encWordWidth σ) (hi0 : 0 < i)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.writeBit a ⟨i, hi⟩ false))
    (hleft : c.leftRev =
      ((symbolCells (k := k) a first).take i).reverse ++ L)
    (hright : c.right =
      [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    ¬ (runFrom c (encWordWidth σ - i)).IsHalting ∧
    (runFrom c (encWordWidth σ - i)).state = .pre .toOrigin ∧
    (runFrom c (encWordWidth σ - i)).leftRev =
      ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
        L ∧
    (runFrom c (encWordWidth σ - i)).right =
      (symbolCells (k := k) a first).drop (encWordWidth σ - 2) := by
  if hcont : i + 1 < encWordWidth σ then
    have hone :=
      runFrom_writeBit_continue (tm := tm) (c := c) a ⟨i, hi⟩ false
        (((symbolCells (k := k) a first).take i).reverse ++ L)
        hcont hnh hst hleft hright
    have hleft' :
        (runFrom c 1).leftRev =
          ((symbolCells (k := k) a first).take (i + 1)).reverse ++ L := by
      rw [hone.2.2.1, symbolCells_take_succ a first i hi,
        List.reverse_append, symbolCells_get a first i hi]
      have hif : (if i = 0 then first else false) = false := by
        simp [Nat.ne_of_gt hi0]
      simp [hif]
      rfl
    have hih :=
      runFrom_writeBit_finish_from (tm := tm) (c := runFrom c 1) a first L
        (i + 1) hcont (Nat.succ_pos _) hone.1 hone.2.1 hleft' hone.2.2.2
    have hadd :
        runFrom c (encWordWidth σ - i) =
          runFrom (runFrom c 1) (encWordWidth σ - (i + 1)) := by
      have hsum :
          encWordWidth σ - i = 1 + (encWordWidth σ - (i + 1)) := by
        omega
      rw [hsum]
      exact runFrom_add (M := encodeSimTM (σ := σ) tm) c 1
        (encWordWidth σ - (i + 1))
    rw [hadd]
    exact hih
  else
    have hW : encWordWidth σ = i + 1 := by omega
    have ht : encWordWidth σ - i = 1 := by omega
    have hidx : encWordWidth σ - 2 = i - 1 := by omega
    have htakei :
        ((symbolCells (k := k) a first).take i).reverse ++ L =
          (symbolCells (k := k) a first)[i - 1]'(by
              rw [length_symbolCells]; omega) ::
            (((symbolCells (k := k) a first).take (i - 1)).reverse ++ L) := by
      rw [symbolCells_take_reverse_cons a first i hi0 (Nat.le_of_lt hi)]
      rfl
    have hone :=
      runFrom_writeBit_last (tm := tm) (c := c) a ⟨i, hi⟩ false
        ((symbolCells (k := k) a first)[i - 1]'(by
            rw [length_symbolCells]; omega))
        (((symbolCells (k := k) a first).take (i - 1)).reverse ++ L)
        hcont hnh hst (hleft.trans htakei) hright
    rw [ht]
    refine ⟨hone.1, hone.2.1, ?_, ?_⟩
    · rw [hone.2.2.1, hidx]
    · rw [hone.2.2.2, hidx, symbolCells_drop_pred_last a first i hi0 hi hcont,
        symbolCells_get a first i hi]
      have hif : (if i = 0 then first else false) = false := by
        simp [Nat.ne_of_gt hi0]
      simp [hif]
      rfl

termination_by encWordWidth σ - i

/-- Width-one symbol: a single `toEnd` write enters `toOrigin` on the
cell that was immediately to the left of the blank. -/
theorem runFrom_write_symbol_width_one (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (b : EncodeSimΓ σ k) (L : List (EncodeSimΓ σ k))
    (hW : encWordWidth σ = 1)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.toEnd a first))
    (hleft : c.leftRev = b :: L)
    (hright : c.right = [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    ¬ (runFrom c (encWordWidth σ)).IsHalting ∧
    (runFrom c (encWordWidth σ)).state = .pre .toOrigin ∧
    (runFrom c (encWordWidth σ)).leftRev = L ∧
    (runFrom c (encWordWidth σ)).right =
      b :: symbolCells (k := k) a first := by
  have hone :=
    runFrom_toEnd_write_first_done (tm := tm) (c := c) a first b L
      hW hnh hst hleft hright
  have ht : encWordWidth σ = 1 := hW
  rw [ht]
  refine ⟨hone.1, hone.2.1, hone.2.2.1, ?_⟩
  rw [hone.2.2.2]
  have hcells :
      symbolCells (k := k) a first =
        [.cell (some (bitCell k (symbolCodeBit a ⟨0, encWordWidth_pos σ⟩) first))] := by
    have hlen : (symbolCells (k := k) a first).length = 1 := by
      rw [length_symbolCells, hW]
    obtain ⟨s, hs⟩ := List.length_eq_one_iff.mp hlen
    have h0 : 0 < encWordWidth σ := encWordWidth_pos σ
    have hg := symbolCells_get (k := k) a first 0 h0
    have hs0 : s = (symbolCells (k := k) a first)[0]'(by
        rw [length_symbolCells, hW]; exact Nat.zero_lt_one) := by
      simp [hs]
    rw [hs, hs0, hg]
    rfl
  rw [hcells]

/-- Width at least two: write bit 0, then finish the remaining bits. -/
theorem runFrom_write_symbol_width_ge_two (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (b : EncodeSimΓ σ k) (L : List (EncodeSimΓ σ k))
    (hW : 1 < encWordWidth σ)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.toEnd a first))
    (hleft : c.leftRev = b :: L)
    (hright : c.right = [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    ¬ (runFrom c (encWordWidth σ)).IsHalting ∧
    (runFrom c (encWordWidth σ)).state = .pre .toOrigin ∧
    (runFrom c (encWordWidth σ)).leftRev =
      ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
        (b :: L) ∧
    (runFrom c (encWordWidth σ)).right =
      (symbolCells (k := k) a first).drop (encWordWidth σ - 2) := by
  have hone :=
    runFrom_toEnd_write_first_continue (tm := tm) (c := c) a first (b :: L)
      hW hnh hst hleft hright
  have hleft1 :
      (runFrom c 1).leftRev =
        ((symbolCells (k := k) a first).take 1).reverse ++ (b :: L) := by
    rw [hone.2.2.1, symbolCells_take_succ a first 0 (Nat.lt_of_succ_lt hW),
      symbolCells_get a first 0 (encWordWidth_pos σ)]
    simp
    rfl
  have hfin :=
    runFrom_writeBit_finish_from (tm := tm) (c := runFrom c 1) a first
      (b :: L) 1 hW (by exact Nat.succ_pos 0) hone.1 hone.2.1 hleft1
      hone.2.2.2
  have hadd :
      runFrom c (encWordWidth σ) =
        runFrom (runFrom c 1) (encWordWidth σ - 1) := by
    have hsum : encWordWidth σ = 1 + (encWordWidth σ - 1) := by omega
    conv => lhs; rw [hsum]
    exact runFrom_add (M := encodeSimTM (σ := σ) tm) c 1
      (encWordWidth σ - 1)
  rw [hadd]
  exact hfin

/-! ### Returning through `toOrigin` onto the origin, then into `seekLeft` -/

omit [DecidableEq σ] [Fintype σ] in
theorem isOriginCell_bit (b isHead : Bool) :
    isOriginCell (EncodeSimΓ.cell (σ := σ) (k := k) (some (bitCell k b isHead))) =
      false :=
  rfl

omit [DecidableEq σ] in
theorem isOriginCell_of_mem_symbolCells (a : σ) (first : Bool)
    {s : EncodeSimΓ σ k} (hs : s ∈ symbolCells (k := k) a first) :
    isOriginCell s = false := by
  simp [symbolCells] at hs
  rcases hs with ⟨i, _, rfl⟩
  exact isOriginCell_bit _ _

omit [DecidableEq σ] [Fintype σ] in
theorem isOriginCell_of_mem_bitCells (bits : List Bool)
    {s : EncodeSimΓ σ k} (hs : s ∈ bitCells (k := k) bits) :
    isOriginCell s = false := by
  simp [bitCells] at hs
  rcases hs with ⟨i, _, rfl⟩
  exact isOriginCell_bit _ _

theorem runFrom_toOrigin_not_origin_cons (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (s b : EncodeSimΓ σ k) (L ys : List (EncodeSimΓ σ k))
    (hs : isOriginCell s = false)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .toOrigin)
    (hleft : c.leftRev = b :: L)
    (hright : c.right = s :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre .toOrigin ∧
    (runFrom c 1).leftRev = L ∧
    (runFrom c 1).right = b :: s :: ys := by
  have hsc : c.scanned = s := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre .toOrigin, s, .left) := by
    rw [hst, hsc, encodeSimDelta_toOrigin_not_origin (hs := hs)]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_toOrigin, not_reject_toOrigin⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft, hright]
    rfl

theorem runFrom_toOrigin_on_origin_cons (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (b : EncodeSimΓ σ k) (L ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .toOrigin)
    (hleft : c.leftRev = b :: L)
    (hright : c.right = .cell (some (originCell k)) :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.seekLeft false) ∧
    (runFrom c 1).leftRev = L ∧
    (runFrom c 1).right = b :: .cell (some (originCell k)) :: ys := by
  have hsc : c.scanned = .cell (some (originCell k)) :=
    scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.seekLeft false), .cell (some (originCell k)), .left) := by
    rw [hst, hsc, encodeSimDelta_toOrigin_origin]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_seekLeft false, not_reject_seekLeft false⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft, hright]
    rfl

/-- One `toOrigin` step onto the origin from a non-origin cell whose
immediate left neighbour is the origin. -/
theorem runFrom_toOrigin_onto_origin (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (s : EncodeSimΓ σ k) (rest ys : List (EncodeSimΓ σ k))
    (hs : isOriginCell s = false)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .toOrigin)
    (hleft : c.leftRev = .cell (some (originCell k)) :: rest)
    (hright : c.right = s :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre .toOrigin ∧
    (runFrom c 1).leftRev = rest ∧
    (runFrom c 1).right =
      .cell (some (originCell k)) :: s :: ys := by
  simpa using
    runFrom_toOrigin_not_origin_cons (tm := tm) (c := c) s
      (.cell (some (originCell k))) rest ys hs hnh hst hleft hright

/-- Walk left through a (possibly empty) block of non-origin cells that
sits immediately to the left of the origin; after `|xs| + 1` steps the
head is on the origin. -/
theorem runFrom_toOrigin_skip_to_origin (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (s : EncodeSimΓ σ k) (xs rest ys : List (EncodeSimΓ σ k))
    (hs : isOriginCell s = false)
    (hall : ∀ t ∈ xs, isOriginCell t = false)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .toOrigin)
    (hleft : c.leftRev = xs ++ (.cell (some (originCell k)) :: rest))
    (hright : c.right = s :: ys) :
    ¬ (runFrom c (xs.length + 1)).IsHalting ∧
    (runFrom c (xs.length + 1)).state = .pre .toOrigin ∧
    (runFrom c (xs.length + 1)).leftRev = rest ∧
    (runFrom c (xs.length + 1)).right =
      .cell (some (originCell k)) :: (xs.reverse ++ s :: ys) := by
  induction xs generalizing c s ys with
  | nil =>
      have hone :=
        runFrom_toOrigin_onto_origin (tm := tm) (c := c) s rest ys
          hs hnh hst (by simpa using hleft) hright
      exact hone
  | cons x xs ih =>
      have hx : isOriginCell x = false := hall x (by simp)
      have hone :=
        runFrom_toOrigin_not_origin_cons (tm := tm) (c := c) s x
          (xs ++ (.cell (some (originCell k)) :: rest)) ys
          hs hnh hst (by simpa using hleft) hright
      have hih :=
        ih (c := runFrom c 1) (s := x)
          (ys := s :: ys) hx
          (fun t ht => hall t (by simp [ht]))
          hone.1 hone.2.1 hone.2.2.1 (by
            rw [hone.2.2.2])
      have hadd :
          runFrom c ((x :: xs).length + 1) =
            runFrom (runFrom c 1) (xs.length + 1) := by
        have hlen : (x :: xs).length + 1 = 1 + (xs.length + 1) := by
          simp [Nat.add_comm, Nat.add_left_comm]
        rw [hlen]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c 1
          (xs.length + 1)
      rw [hadd]
      refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
      rw [hih.2.2.2]
      simp [List.reverse_cons, List.append_assoc]
      rfl

/-- After arriving on the origin in `toOrigin`, one more step enters
`seekLeft false` on the cell immediately to the left of the origin. -/
theorem runFrom_toOrigin_leave_origin (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (b : EncodeSimΓ σ k) (L ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .toOrigin)
    (hleft : c.leftRev = b :: L)
    (hright : c.right = .cell (some (originCell k)) :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.seekLeft false) ∧
    (runFrom c 1).leftRev = L ∧
    (runFrom c 1).right = b :: .cell (some (originCell k)) :: ys :=
  runFrom_toOrigin_on_origin_cons (tm := tm) (c := c) b L ys hnh hst hleft hright

omit [DecidableEq σ] in
theorem bitCells_append_of_ne_nil (xs ys : List Bool) (hxs : xs ≠ []) :
    bitCells (k := k) (xs ++ ys) =
      bitCells (k := k) xs ++
        (ys.map fun b =>
          EncodeSimΓ.cell (σ := σ) (k := k) (some (bitCell k b false))) := by
  apply List.ext_getElem
  · simp [bitCells, List.length_mapIdx]
  · intro i hi hi'
    if hilt : i < xs.length then
      have hileft : i < (xs ++ ys).length := by simp; omega
      simp [bitCells, List.getElem_mapIdx, List.getElem_append_left, hilt,
        hileft]
    else
      have hle : xs.length ≤ i := Nat.not_lt.mp hilt
      have hi0 : i ≠ 0 := by
        have : 0 < xs.length := List.length_pos_iff.mpr hxs
        omega
      have hiright : i < (xs ++ ys).length := by
        simpa [bitCells, List.length_mapIdx] using hi
      simp [bitCells, List.getElem_mapIdx, List.getElem_append_right, hilt,
        hle, hiright, hi0]

omit [DecidableEq σ] in
theorem bitCells_append_symbol (prev : List Bool) (a : σ) :
    bitCells (k := k) (prev ++ symbolCode σ a) =
      if h : prev = [] then symbolCells (k := k) a true
      else bitCells (k := k) prev ++ symbolCells (k := k) a false := by
  if hprev : prev = [] then
    subst hprev
    simp [symbolCells_eq_bitCells_of_first]
  else
    rw [dif_neg hprev, bitCells_append_of_ne_nil _ _ hprev]
    congr 1
    unfold symbolCells
    apply List.ext_getElem
    · simp [List.length_mapIdx]
    · intro i hi hi'
      simp [List.getElem_mapIdx, List.getElem_map]

/-! ### Parked mid-encoding after a completed symbol (head already left of origin) -/

/-- After `j > 0` official symbols have been written, `toOrigin` has
already stepped left off the origin: the head sits on the rightmost
remaining official symbol, or on the newest erasure blank if none
remain. -/
def IsShuttleParked (tm : Turing.MultiTapeTM k Bool S) (w : List σ)
    (j : ℕ) (c : Config (encodeSimTM (σ := σ) tm)) : Prop :=
  0 < j ∧ j ≤ w.length ∧
  ¬ c.IsHalting ∧
  c.state = .pre (.seekLeft false) ∧
  ∃ e head rest,
    shuttleLeftRev (k := k) w j ++ List.replicate e (.cell none) =
      head :: rest ∧
    c.leftRev = rest ∧
    c.right = head :: shuttleRight (k := k) w j

omit [DecidableEq σ] in
theorem shuttleRight_succ (w : List σ) (j : ℕ) (hj : j < w.length) :
    shuttleRight (k := k) w (j + 1) =
      .cell (some (originCell k)) ::
        bitCells (k := k) (encWord σ (w.take j ++ [w[j]'(hj)])) := by
  unfold shuttleRight
  rw [if_neg (Nat.succ_ne_zero j), List.take_succ_eq_append_getElem hj]

theorem shuttleRight_succ_bitCells (w : List σ) (j : ℕ) (a : σ)
    (xs : List σ) (hw : w.drop j = a :: xs) :
    shuttleRight (k := k) w (j + 1) =
      .cell (some (originCell k)) ::
        bitCells (k := k) (encWord σ (w.take j) ++ symbolCode σ a) := by
  have hj : j < w.length := by
    have : 0 < (w.drop j).length := by simp [hw]
    simpa using this
  have ha : w[j]'(hj) = a := by
    have hdrop := List.drop_eq_getElem_cons (l := w) hj
    rw [hw] at hdrop
    exact (List.cons.inj hdrop).1.symm
  rw [shuttleRight_succ w j hj, ha, encWord_concat_singleton]

/-- From a width-one write (already sitting on the origin in `toOrigin`),
one step parks immediately to the left of the origin, with `symbolCells`
as the new bits. -/
theorem runFrom_park_after_write_width_one (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (b : EncodeSimΓ σ k) (L : List (EncodeSimΓ σ k))
    (hW : encWordWidth σ = 1)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .toOrigin)
    (hleft : c.leftRev = b :: L)
    (hright : c.right = .cell (some (originCell k)) ::
      symbolCells (k := k) a first) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.seekLeft false) ∧
    (runFrom c 1).leftRev = L ∧
    (runFrom c 1).right =
      b :: .cell (some (originCell k)) ::
        symbolCells (k := k) a first :=
  runFrom_toOrigin_leave_origin (tm := tm) (c := c) b L
    (symbolCells (k := k) a first) hnh hst hleft hright

/-- From a width-at-least-two write (head on the second-to-last new bit,
origin still on the left tape), walk back onto the origin and park. -/
theorem runFrom_park_after_write_width_ge_two (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (L : List (EncodeSimΓ σ k))
    (hW : 1 < encWordWidth σ)
    (hL : L ≠ [])
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .toOrigin)
    (hleft : c.leftRev =
      ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
        (.cell (some (originCell k)) :: L))
    (hright : c.right =
      (symbolCells (k := k) a first).drop (encWordWidth σ - 2)) :
    ¬ (runFrom c (encWordWidth σ)).IsHalting ∧
    (runFrom c (encWordWidth σ)).state = .pre (.seekLeft false) ∧
    ∃ b L', L = b :: L' ∧
      (runFrom c (encWordWidth σ)).leftRev = L' ∧
      (runFrom c (encWordWidth σ)).right =
        b :: .cell (some (originCell k)) ::
          symbolCells (k := k) a first := by
  have hlen : (symbolCells (k := k) a first).length = encWordWidth σ :=
    length_symbolCells a first
  have hlt : encWordWidth σ - 2 < (symbolCells (k := k) a first).length := by
    rw [hlen]; omega
  have hscons := List.drop_eq_getElem_cons (l := symbolCells (k := k) a first)
    (i := encWordWidth σ - 2) hlt
  have hs : isOriginCell
      ((symbolCells (k := k) a first)[encWordWidth σ - 2]'(hlt)) = false :=
    isOriginCell_of_mem_symbolCells a first
      (List.getElem_mem _)
  have hall :
      ∀ t ∈ ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse,
        isOriginCell t = false := by
    intro t ht
    exact isOriginCell_of_mem_symbolCells a first
      (List.mem_of_mem_take (List.mem_reverse.mp ht))
  have hskip :=
    runFrom_toOrigin_skip_to_origin (tm := tm) (c := c)
      ((symbolCells (k := k) a first)[encWordWidth σ - 2]'(hlt))
      ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse
      L
      ((symbolCells (k := k) a first).drop (encWordWidth σ - 2 + 1))
      hs hall hnh hst hleft (by
        rw [hright, hscons])
  obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  have hleave :=
    runFrom_toOrigin_leave_origin (tm := tm)
      (c := runFrom c
        (((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse.length +
          1))
      b L' (symbolCells (k := k) a first)
      hskip.1 hskip.2.1 (by
        rw [hskip.2.2.1]) (by
        rw [hskip.2.2.2, List.reverse_reverse, ← hscons, List.take_append_drop])
  have htake_len :
      ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse.length =
        encWordWidth σ - 2 := by
    rw [List.length_reverse, List.length_take_of_le]
    rw [hlen]
    exact Nat.sub_le _ _
  have hadd :
      runFrom c (encWordWidth σ) =
        runFrom (runFrom c ((encWordWidth σ - 2) + 1)) 1 := by
    have hsum : encWordWidth σ = (encWordWidth σ - 2 + 1) + 1 := by omega
    conv => lhs; rw [hsum]
    exact runFrom_add (M := encodeSimTM (σ := σ) tm) c
      (encWordWidth σ - 2 + 1) 1
  have htimes :
      ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse.length +
          1 =
        encWordWidth σ - 2 + 1 := by
    rw [htake_len]
  rw [hadd, ← htimes]
  refine ⟨hleave.1, hleave.2.1, ⟨b, L', rfl, hleave.2.2.1, ?_⟩⟩
  exact hleave.2.2.2

omit [DecidableEq σ] [Fintype σ] in
theorem shuttleLeftRev_one (a : σ) (xs : List σ) :
    shuttleLeftRev (k := k) (a :: xs) 1 =
      (xs.map (EncodeSimΓ.orig (k := k))).reverse ++
        [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  simp [shuttleLeftRev]

/-- From mid-encoding at `j = 0` on a nonempty word, the shuttle reaches
`toEnd` on a trailing blank with the origin immediately to the left,
ready to write the first symbol. -/
theorem runFrom_mid_zero_to_write_ready (tm : Turing.MultiTapeTM k Bool S)
    (a : σ) (xs : List σ)
    (c : Config (encodeSimTM (σ := σ) tm))
    (hmid : IsShuttleMid tm (a :: xs) 0 c) :
    ∃ e, ¬ (runFrom c
        ((a :: xs).length + 2 + 1 + (xs.length + 1))).IsHalting ∧
      (runFrom c
        ((a :: xs).length + 2 + 1 + (xs.length + 1))).state =
        .pre (.toEnd a true) ∧
      (runFrom c
        ((a :: xs).length + 2 + 1 + (xs.length + 1))).leftRev =
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          ((xs.map (EncodeSimΓ.orig (k := k))).reverse ++
            EncodeSimΓ.cell (σ := σ) (k := k) none ::
              List.replicate (e - 1 + 1)
                (EncodeSimΓ.cell (σ := σ) (k := k) none)) ∧
      (runFrom c
        ((a :: xs).length + 2 + 1 + (xs.length + 1))).right =
        [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  obtain ⟨_, hnh, hst, ⟨e, hleft⟩, hright⟩ := hmid
  refine ⟨e, ?_⟩
  have hleft0 :
      c.leftRev =
        ((a :: xs).map (EncodeSimΓ.orig (k := k))).reverse ++
          List.replicate e (.cell none) := by
    rw [hleft, shuttleLeftRev_zero]
  have hright0 :
      c.right =
        .cell (some (originCell k)) ::
          [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
    rw [hright, shuttleRight_zero]
  have hinsp :=
    runFrom_seekLeft_to_inspect (tm := tm) (c := c) true (a :: xs) e
      [EncodeSimΓ.cell (σ := σ) (k := k) none]
      hnh hst hleft0 hright0
  have hstep :=
    runFrom_inspect_orig (tm := tm)
      (c := runFrom c ((a :: xs).length + 2)) true a
      (List.replicate (e - 1 + 1) (.cell none))
      (xs.map (EncodeSimΓ.orig (k := k)) ++
        .cell (some (originCell k)) ::
          [EncodeSimΓ.cell (σ := σ) (k := k) none])
      hinsp.1 hinsp.2.1 hinsp.2.2.1 (by
        rw [hinsp.2.2.2, List.map_cons]
        rfl)
      (by simp)
  have hall :
      ∀ s ∈ xs.map (EncodeSimΓ.orig (k := k)) ++
          [.cell (some (originCell k))],
        s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none := by
    intro s hs
    cases List.mem_append.mp hs with
    | inl h =>
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
        exact ne_cell_none_orig b
    | inr h =>
        simp at h
        cases h
        exact ne_cell_none_origin
  have hskip :=
    runFrom_toEnd_skip (tm := tm)
      (c := runFrom (runFrom c ((a :: xs).length + 2)) 1) a true
      (xs.map (EncodeSimΓ.orig (k := k)) ++
        [.cell (some (originCell k))])
      [EncodeSimΓ.cell (σ := σ) (k := k) none]
      (EncodeSimΓ.cell (σ := σ) (k := k) none ::
        List.replicate (e - 1 + 1) (.cell none))
      hstep.1 hstep.2.1 hstep.2.2.1 (by
        rw [hstep.2.2.2]
        simp
        rfl)
      hall (List.cons_ne_nil _ _)
  have hadd :
      runFrom c ((a :: xs).length + 2 + 1 + (xs.length + 1)) =
        runFrom (runFrom (runFrom c ((a :: xs).length + 2)) 1)
          (xs.length + 1) := by
    have h1 :
        runFrom c ((a :: xs).length + 2 + 1) =
          runFrom (runFrom c ((a :: xs).length + 2)) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c
        ((a :: xs).length + 2) 1
    have h2 :
        runFrom c ((a :: xs).length + 2 + 1 + (xs.length + 1)) =
          runFrom (runFrom c ((a :: xs).length + 2 + 1))
            (xs.length + 1) :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c
        ((a :: xs).length + 2 + 1) (xs.length + 1)
    rw [h2, h1]
  have hcs :
      (xs.map (EncodeSimΓ.orig (k := k)) ++
          [EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k))]).length =
        xs.length + 1 := by
    simp
  rw [hadd, ← hcs]
  refine ⟨hskip.1, hskip.2.1, ?_, hskip.2.2.2⟩
  rw [hskip.2.2.1]
  simp [List.reverse_append]
  rfl

end Env
