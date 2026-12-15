/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.CslibTM

/-!
# Official Outputs postamble and halt-tape agreement

This file closes the two Milestone B leftovers that `PCNP.CslibTM`
names and leaves unproved.

* `fromCslibHaltTM` is the same stay-simulation as `fromCslibTM`, except
  that a cslib halt follows the last official movement, or a
  write-right / restore-left pair when the last cslib transition stays.
  The halted Cook tape then agrees with the cslib halt tape. Live work
  and undo steps are unchanged.

* `toCslibOutTM` is a wrapper around the Cook-to-cslib simulation. After
  the first official halt it erases the work tape and parks the head on
  `BiTape.mk₁ [bit]`, so official `Outputs` / `OutputsWithinTime` holds.
  The accept/reject bit is taken from the Cook halt state. Live work
  steps of `toCslibTM` are not modified.

Neither definition is a typal equality with Cook's machine or with
cslib `SingleTapeTM`.
-/

namespace Env

open Cslib.Turing

variable {α : Type} [Inhabited α] [Fintype α] [DecidableEq α]

/-! ### Integer view of `optionMove` -/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

theorem biTapeAt_write_optionMove_none {β : Type} (t : BiTape β) (s : Option β)
    (i : ℤ) :
    biTapeAt ((t.write s).optionMove none) i =
      if i = 0 then s else biTapeAt t i := by
  simp [BiTape.optionMove, biTapeAt_write]

theorem biTapeAt_write_optionMove_right {β : Type} (t : BiTape β) (s : Option β)
    (i : ℤ) :
    biTapeAt ((t.write s).optionMove (some Turing.Dir.right)) i =
      if i = -1 then s else biTapeAt t (i + 1) := by
  simpa [BiTape.optionMove] using biTapeAt_write_move t s Turing.Dir.right i

theorem biTapeAt_write_optionMove_left {β : Type} (t : BiTape β) (s : Option β)
    (i : ℤ) :
    biTapeAt ((t.write s).optionMove (some Turing.Dir.left)) i =
      if i = 1 then s else biTapeAt t (i - 1) := by
  simpa [BiTape.optionMove] using biTapeAt_write_move t s Turing.Dir.left i

theorem biTape_write_head {β : Type} (t : BiTape β) : t.write t.head = t := by
  cases t
  rfl

theorem biTape_write_eq_head {β : Type} (t : BiTape β) (s : Option β)
    (h : t.head = s) : t.write s = t := by
  rw [← h, biTape_write_head]

/-! ### Halt-tape stay-simulator (`fromCslibHaltTM`) -/

/-- States of `fromCslibHaltTM`. `haltUndo` is the mid-stay restore used
only on a cslib halt whose last transition stays. -/
inductive FromQH (S : Type) where
  | work (q : S)
  | undo (q : S)
  | haltUndo
  | accept
  | reject
  deriving DecidableEq, Repr, Inhabited

def fromQHEquiv (S : Type) : S ⊕ S ⊕ Unit ⊕ Bool ≃ FromQH S where
  toFun
    | .inl q => .work q
    | .inr (.inl q) => .undo q
    | .inr (.inr (.inl ())) => .haltUndo
    | .inr (.inr (.inr false)) => .accept
    | .inr (.inr (.inr true)) => .reject
  invFun
    | .work q => .inl q
    | .undo q => .inr (.inl q)
    | .haltUndo => .inr (.inr (.inl ()))
    | .accept => .inr (.inr (.inr false))
    | .reject => .inr (.inr (.inr true))
  left_inv := by
    intro x
    rcases x with q | q | u | b
    · rfl
    · rfl
    · cases u; rfl
    · cases b <;> rfl
  right_inv := by
    intro x
    cases x <;> rfl

instance {S : Type} [Fintype S] : Fintype (FromQH S) :=
  Fintype.ofEquiv (S ⊕ S ⊕ Unit ⊕ Bool) (fromQHEquiv S)

/-- Transition of the halt-tape stay-simulator. Live work and undo
behaviour matches `fromCslibδ`. A cslib halt with a move follows that
move into `accept`; a cslib halt that stays is a write-and-right into
`haltUndo`, then a restore-and-left into `accept`. -/
def fromCslibHaltδ (tm : SingleTapeTM α) (q : FromQH tm.State) (cell : Option α) :
    FromQH tm.State × Option α × Dir :=
  match q with
  | .work s =>
      let stmt := (tm.tr s cell).1
      let qn := (tm.tr s cell).2
      match qn, stmt.movement with
      | none, some d => (.accept, stmt.symbol, ofCslibDir d)
      | none, none => (.haltUndo, stmt.symbol, .right)
      | some s', some d => (.work s', stmt.symbol, ofCslibDir d)
      | some s', none => (.undo s', stmt.symbol, .right)
  | .undo s => (.work s, cell, .left)
  | .haltUndo => (.accept, cell, .left)
  | .accept => (.accept, cell, .right)
  | .reject => (.reject, cell, .right)

/-- Official Cook machine simulating a cslib `SingleTapeTM`, with
halt-tape agreement on the last step. -/
def fromCslibHaltTM (tm : SingleTapeTM α) [DecidableEq tm.State] :
    TuringMachine α where
  Γ := Option α
  Q := FromQH tm.State
  embed := Function.Embedding.some
  blank := none
  blank_not_input := fun s => Option.some_ne_none s
  q0 := .work tm.q₀
  qaccept := .accept
  qreject := .reject
  accept_ne_reject := by intro h; cases h
  δ := fromCslibHaltδ tm

/-- Work-phase representation for `fromCslibHaltTM`. -/
def RepresentsWorkH {tm : SingleTapeTM α} [DecidableEq tm.State]
    (cfg : tm.Cfg) (c : Config (fromCslibHaltTM tm)) : Prop :=
  (∃ q, cfg.state = some q ∧ c.state = FromQH.work q) ∧
    ∀ i : ℤ, biTapeAt cfg.BiTape i = tapeAt c i

theorem representsWorkH_init (tm : SingleTapeTM α) [DecidableEq tm.State]
    (w : List α) :
    RepresentsWorkH (SingleTapeTM.initCfg tm w) (init (fromCslibHaltTM tm) w) := by
  refine ⟨?_, ?_⟩
  · refine ⟨tm.q₀, ?_, ?_⟩
    · rfl
    · rw [init_state]; rfl
  · intro i
    change biTapeAt (BiTape.mk₁ w) i = tapeAt (init (fromCslibHaltTM tm) w) i
    rw [biTapeAt_mk₁, tapeAt_init]
    by_cases hcond : 0 ≤ i ∧ i.toNat < w.length
    · rw [dite_eq_left hcond, dite_eq_left hcond]
      rfl
    · rw [dite_eq_right hcond, dite_eq_right hcond]
      rfl

theorem fromCslibHalt_work_not_halting {tm : SingleTapeTM α}
    [DecidableEq tm.State] {c : Config (fromCslibHaltTM tm)} {q : tm.State}
    (h : c.state = FromQH.work q) : ¬ c.IsHalting := by
  intro hh
  have hacc : c.state = (fromCslibHaltTM tm).qaccept ∨
      c.state = (fromCslibHaltTM tm).qreject := hh
  rw [h] at hacc
  rcases hacc with h' | h' <;> cases h'

theorem fromCslibHalt_undo_not_halting {tm : SingleTapeTM α}
    [DecidableEq tm.State] {c : Config (fromCslibHaltTM tm)} {q : tm.State}
    (h : c.state = FromQH.undo q) : ¬ c.IsHalting := by
  intro hh
  have hacc : c.state = (fromCslibHaltTM tm).qaccept ∨
      c.state = (fromCslibHaltTM tm).qreject := hh
  rw [h] at hacc
  rcases hacc with h' | h' <;> cases h'

theorem fromCslibHalt_haltUndo_not_halting {tm : SingleTapeTM α}
    [DecidableEq tm.State] {c : Config (fromCslibHaltTM tm)}
    (h : c.state = FromQH.haltUndo) : ¬ c.IsHalting := by
  intro hh
  have hacc : c.state = (fromCslibHaltTM tm).qaccept ∨
      c.state = (fromCslibHaltTM tm).qreject := hh
  rw [h] at hacc
  rcases hacc with h' | h' <;> cases h'

theorem representsWorkH_head {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibHaltTM tm)}
    (h : RepresentsWorkH (tm := tm) cfg c) :
    cfg.BiTape.head = c.scanned := by
  have := h.2 0
  rwa [biTapeAt_zero, tapeAt_zero] at this

theorem representsWorkH_not_halting {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibHaltTM tm)}
    (h : RepresentsWorkH (tm := tm) cfg c) : ¬ c.IsHalting := by
  obtain ⟨s, _, hc⟩ := h.1
  exact fromCslibHalt_work_not_halting hc

theorem representsWorkH_state {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibHaltTM tm)} {q : tm.State}
    (h : RepresentsWorkH (tm := tm) cfg c) (hs : cfg.state = some q) :
    c.state = FromQH.work q := by
  obtain ⟨s, hs', hc⟩ := h.1
  have : s = q := Option.some.inj (hs'.symm.trans hs)
  rwa [this] at hc

theorem fromCslibHalt_δ_eq (tm : SingleTapeTM α) [DecidableEq tm.State] :
    (fromCslibHaltTM tm).δ = fromCslibHaltδ tm :=
  rfl

theorem fromCslibHaltδ_work_halt_move {tm : SingleTapeTM α}
    (s : tm.State) (cell : Option α) (d : Turing.Dir)
    (h : (tm.tr s cell).2 = none)
    (hd : (tm.tr s cell).1.movement = some d) :
    fromCslibHaltδ tm (.work s) cell =
      (.accept, (tm.tr s cell).1.symbol, ofCslibDir d) := by
  unfold fromCslibHaltδ
  simp [h, hd]

theorem fromCslibHaltδ_work_halt_stay {tm : SingleTapeTM α}
    (s : tm.State) (cell : Option α)
    (h : (tm.tr s cell).2 = none)
    (hd : (tm.tr s cell).1.movement = none) :
    fromCslibHaltδ tm (.work s) cell =
      (.haltUndo, (tm.tr s cell).1.symbol, .right) := by
  unfold fromCslibHaltδ
  simp [h, hd]

theorem fromCslibHaltδ_haltUndo (tm : SingleTapeTM α) (cell : Option α) :
    fromCslibHaltδ tm .haltUndo cell = (.accept, cell, .left) :=
  rfl

/-- The cslib successor configuration on a transition into `none`. -/
def cslibHaltCfg {tm : SingleTapeTM α} (cfg : tm.Cfg) {q : tm.State}
    (hs : cfg.state = some q) : tm.Cfg :=
  have _ := hs
  ⟨none, (cfg.BiTape.write (tm.tr q cfg.BiTape.head).1.symbol).optionMove
    (tm.tr q cfg.BiTape.head).1.movement⟩

theorem cslib_step_halt {tm : SingleTapeTM α} {cfg : tm.Cfg} {q : tm.State}
    (hs : cfg.state = some q)
    (htr : (tm.tr q cfg.BiTape.head).2 = none) :
    tm.step cfg = some (cslibHaltCfg (hs := hs)) := by
  cases cfg with
  | mk st tape =>
      have : st = some q := hs
      subst st
      unfold SingleTapeTM.step cslibHaltCfg
      simp [htr]

/-- If the last cslib transition moves, one official step enters
`q_accept` and the integer tapes agree with the cslib halt tape. -/
theorem fromCslibHalt_step_halt_move {tm : SingleTapeTM α}
    [DecidableEq tm.State] {cfg : tm.Cfg} {c : Config (fromCslibHaltTM tm)}
    {q : tm.State} {d : Turing.Dir}
    (h : RepresentsWorkH (tm := tm) cfg c)
    (hs : cfg.state = some q)
    (htr : (tm.tr q cfg.BiTape.head).2 = none)
    (hd : (tm.tr q cfg.BiTape.head).1.movement = some d) :
    let s' := (tm.tr q cfg.BiTape.head).1.symbol
    let c' := step (fromCslibHaltTM tm) c (representsWorkH_not_halting h)
    c'.state = (fromCslibHaltTM tm).qaccept ∧
      tm.step cfg = some (cslibHaltCfg (hs := hs)) ∧
      ∀ i : ℤ, tapeAt c' i = biTapeAt (cslibHaltCfg (hs := hs)).BiTape i := by
  intro s' c'
  have hc := representsWorkH_state h hs
  have hhead := representsWorkH_head (tm := tm) h
  have hδ : (fromCslibHaltTM tm).δ c.state c.scanned =
      ((FromQH.accept : (fromCslibHaltTM tm).Q),
        (s' : (fromCslibHaltTM tm).Γ), ofCslibDir d) := by
    rw [fromCslibHalt_δ_eq, hc, ← hhead,
      fromCslibHaltδ_work_halt_move (h := htr) (hd := hd)]
  have hcook : c' =
      applyDelta (fromCslibHaltTM tm) c
        (FromQH.accept : (fromCslibHaltTM tm).Q)
        (s' : (fromCslibHaltTM tm).Γ) (ofCslibDir d) := by
    dsimp [c']
    rw [step_eq_applyDelta, hδ]
  refine ⟨?_, cslib_step_halt hs htr, ?_⟩
  · rw [hcook, applyDelta_state (M := fromCslibHaltTM tm)
      (q' := (FromQH.accept : (fromCslibHaltTM tm).Q))
      (s' := (s' : (fromCslibHaltTM tm).Γ)) (d := ofCslibDir d)]
    rfl
  · intro i
    have htape : ∀ j, tapeAt c j = biTapeAt cfg.BiTape j :=
      fun j => (h.2 j).symm
    rw [hcook]
    cases d with
    | right =>
        rw [show ofCslibDir Turing.Dir.right = Dir.right from rfl,
          tapeAt_applyDelta_right (M := fromCslibHaltTM tm) (c := c)
            (q' := (FromQH.accept : (fromCslibHaltTM tm).Q))
            (s' := (s' : (fromCslibHaltTM tm).Γ)) (i := i)]
        have hR :
            biTapeAt (cslibHaltCfg (hs := hs)).BiTape i =
              if i = -1 then s' else biTapeAt cfg.BiTape (i + 1) := by
          dsimp [cslibHaltCfg]
          rw [hd, biTapeAt_write_optionMove_right]
        rw [hR]
        by_cases hi : i = -1
        · simp [hi]; rfl
        · simp [hi, htape]; rfl
    | left =>
        rw [show ofCslibDir Turing.Dir.left = Dir.left from rfl,
          tapeAt_applyDelta_left (M := fromCslibHaltTM tm) (c := c)
            (q' := (FromQH.accept : (fromCslibHaltTM tm).Q))
            (s' := (s' : (fromCslibHaltTM tm).Γ)) (i := i)]
        have hL :
            biTapeAt (cslibHaltCfg (hs := hs)).BiTape i =
              if i = 1 then s' else biTapeAt cfg.BiTape (i - 1) := by
          dsimp [cslibHaltCfg]
          rw [hd, biTapeAt_write_optionMove_left]
        rw [hL]
        by_cases hi : i = 1
        · simp [hi]; rfl
        · simp [hi, htape]; rfl

/-- Mid-configuration of a stay-halt: one official step into `haltUndo`,
with the head one cell to the right of the write. -/
theorem fromCslibHalt_step_halt_stay_mid {tm : SingleTapeTM α}
    [DecidableEq tm.State] {cfg : tm.Cfg} {c : Config (fromCslibHaltTM tm)}
    {q : tm.State}
    (h : RepresentsWorkH (tm := tm) cfg c)
    (hs : cfg.state = some q)
    (htr : (tm.tr q cfg.BiTape.head).2 = none)
    (hd : (tm.tr q cfg.BiTape.head).1.movement = none) :
    let s' := (tm.tr q cfg.BiTape.head).1.symbol
    let c1 := step (fromCslibHaltTM tm) c (representsWorkH_not_halting h)
    c1.state = FromQH.haltUndo ∧
      ¬ c1.IsHalting ∧
      (∀ i : ℤ, tapeAt c1 i = if i = -1 then s' else tapeAt c (i + 1)) := by
  intro s' c1
  have hc := representsWorkH_state h hs
  have hhead := representsWorkH_head (tm := tm) h
  have hδ : (fromCslibHaltTM tm).δ c.state c.scanned =
      ((FromQH.haltUndo : (fromCslibHaltTM tm).Q),
        (s' : (fromCslibHaltTM tm).Γ), Dir.right) := by
    rw [fromCslibHalt_δ_eq, hc, ← hhead,
      fromCslibHaltδ_work_halt_stay (h := htr) (hd := hd)]
  have hcook1 : c1 =
      applyDelta (fromCslibHaltTM tm) c
        (FromQH.haltUndo : (fromCslibHaltTM tm).Q)
        (s' : (fromCslibHaltTM tm).Γ) Dir.right := by
    dsimp [c1]
    rw [step_eq_applyDelta, hδ]
  have hst : c1.state = FromQH.haltUndo := by
    rw [hcook1, applyDelta_state (M := fromCslibHaltTM tm)
      (q' := (FromQH.haltUndo : (fromCslibHaltTM tm).Q))
      (s' := (s' : (fromCslibHaltTM tm).Γ)) (d := Dir.right)]
  refine ⟨hst, fromCslibHalt_haltUndo_not_halting hst, ?_⟩
  intro i
  rw [hcook1, tapeAt_applyDelta_right (M := fromCslibHaltTM tm) (c := c)
    (q' := (FromQH.haltUndo : (fromCslibHaltTM tm).Q))
    (s' := (s' : (fromCslibHaltTM tm).Γ)) (i := i)]
  rfl

/-- If the last cslib transition stays, two official steps enter
`q_accept` and the integer tapes agree with the (unmoved) cslib halt
tape. -/
theorem fromCslibHalt_step_halt_stay {tm : SingleTapeTM α}
    [DecidableEq tm.State] {cfg : tm.Cfg} {c : Config (fromCslibHaltTM tm)}
    {q : tm.State}
    (h : RepresentsWorkH (tm := tm) cfg c)
    (hs : cfg.state = some q)
    (htr : (tm.tr q cfg.BiTape.head).2 = none)
    (hd : (tm.tr q cfg.BiTape.head).1.movement = none) :
    let s' := (tm.tr q cfg.BiTape.head).1.symbol
    let c1 := step (fromCslibHaltTM tm) c (representsWorkH_not_halting h)
    tm.step cfg = some (cslibHaltCfg (hs := hs)) ∧
      ∃ hnh1 : ¬ c1.IsHalting,
        let c2 := step (fromCslibHaltTM tm) c1 hnh1
        c1.state = FromQH.haltUndo ∧
          c2.state = (fromCslibHaltTM tm).qaccept ∧
          ∀ i : ℤ, tapeAt c2 i = biTapeAt (cslibHaltCfg (hs := hs)).BiTape i := by
  intro s' c1
  obtain ⟨hst1, hnh1, ht1⟩ := fromCslibHalt_step_halt_stay_mid (tm := tm) h hs htr hd
  refine ⟨cslib_step_halt hs htr, ⟨hnh1, ?_⟩⟩
  intro c2
  have hδ2 : (fromCslibHaltTM tm).δ c1.state c1.scanned =
      ((FromQH.accept : (fromCslibHaltTM tm).Q),
        c1.scanned, Dir.left) := by
    rw [fromCslibHalt_δ_eq, hst1]
    rfl
  have hcook2 : c2 =
      applyDelta (fromCslibHaltTM tm) c1
        (FromQH.accept : (fromCslibHaltTM tm).Q)
        c1.scanned Dir.left := by
    dsimp [c2]
    rw [step_eq_applyDelta, hδ2]
  have hst2 : c2.state = (fromCslibHaltTM tm).qaccept := by
    rw [hcook2, applyDelta_state (M := fromCslibHaltTM tm)
      (q' := (FromQH.accept : (fromCslibHaltTM tm).Q))
      (s' := c1.scanned) (d := Dir.left)]
    rfl
  refine ⟨hst1, hst2, ?_⟩
  intro i
  have hsc : c1.scanned = tapeAt c 1 := by
    have hz := tapeAt_zero (c := c1)
    have ht0 := ht1 0
    have : (0 : ℤ) ≠ -1 := by omega
    simp [this] at ht0
    exact hz.symm.trans ht0
  have htape : ∀ j, tapeAt c j = biTapeAt cfg.BiTape j :=
    fun j => (h.2 j).symm
  rw [hcook2, tapeAt_applyDelta_left (M := fromCslibHaltTM tm) (c := c1)
    (q' := (FromQH.accept : (fromCslibHaltTM tm).Q))
    (s' := c1.scanned) (i := i), hsc]
  have hR :
      biTapeAt (cslibHaltCfg (hs := hs)).BiTape i =
        if i = 0 then s' else biTapeAt cfg.BiTape i := by
    dsimp [cslibHaltCfg]
    rw [hd, biTapeAt_write_optionMove_none]
  rw [hR]
  by_cases hi0 : i = 0
  · subst hi0
    have : ¬ (0 : ℤ) = 1 := by omega
    simp [this]
    have hidx : (0 - 1 : ℤ) = -1 := by omega
    have htmid := ht1 (-1)
    -- c1 unfolds to the `step` term appearing in `ht1`.
    simpa [c1, s', hidx] using htmid
  · by_cases hi1 : i = 1
    · subst hi1
      have : ¬ (1 : ℤ) = 0 := by omega
      simp [this, htape]; rfl
    · have : ¬ i = 0 := hi0
      simp [hi1, this]
      have hne : i - 1 ≠ -1 := by omega
      have hadd : i - 1 + 1 = i := by omega
      have htmid := ht1 (i - 1)
      simp [hne, hadd] at htmid
      exact (show tapeAt c1 (i - 1) = tapeAt c i from by simpa [c1] using htmid).trans (htape i)

/-! ### Live work and undo steps of `fromCslibHaltTM` -/

theorem fromCslibHaltδ_work_move {tm : SingleTapeTM α}
    (s s' : tm.State) (cell : Option α) (d : Turing.Dir)
    (h : (tm.tr s cell).2 = some s')
    (hd : (tm.tr s cell).1.movement = some d) :
    fromCslibHaltδ tm (.work s) cell =
      (.work s', (tm.tr s cell).1.symbol, ofCslibDir d) := by
  unfold fromCslibHaltδ
  simp [h, hd]

theorem fromCslibHaltδ_work_stay {tm : SingleTapeTM α}
    (s s' : tm.State) (cell : Option α)
    (h : (tm.tr s cell).2 = some s')
    (hd : (tm.tr s cell).1.movement = none) :
    fromCslibHaltδ tm (.work s) cell =
      (.undo s', (tm.tr s cell).1.symbol, .right) := by
  unfold fromCslibHaltδ
  simp [h, hd]

theorem fromCslibHaltδ_undo (tm : SingleTapeTM α) (s : tm.State) (cell : Option α) :
    fromCslibHaltδ tm (.undo s) cell = (.work s, cell, .left) :=
  rfl

/-- One cslib move is copied by one official `fromCslibHaltTM` step. -/
theorem fromCslibHalt_step_move {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibHaltTM tm)} {q q' : tm.State}
    {d : Turing.Dir}
    (h : RepresentsWorkH (tm := tm) cfg c)
    (hs : cfg.state = some q)
    (htr : (tm.tr q cfg.BiTape.head).2 = some q')
    (hd : (tm.tr q cfg.BiTape.head).1.movement = some d) :
    let s' := (tm.tr q cfg.BiTape.head).1.symbol
    let cfg' : tm.Cfg := ⟨some q', (cfg.BiTape.write s').move d⟩
    tm.step cfg = some cfg' ∧
      RepresentsWorkH (tm := tm) cfg'
        (step (fromCslibHaltTM tm) c (representsWorkH_not_halting h)) := by
  have hc := representsWorkH_state h hs
  have hhead := representsWorkH_head (tm := tm) h
  intro s' cfg'
  have hstep : tm.step cfg = some cfg' := by
    cases cfg with
    | mk st tape =>
        have hst : st = some q := hs
        subst st
        unfold SingleTapeTM.step
        simp [htr, hd, BiTape.optionMove, cfg', s']
  refine ⟨hstep, ?_⟩
  have hδ : (fromCslibHaltTM tm).δ c.state c.scanned =
      (.work q', s', ofCslibDir d) := by
    rw [fromCslibHalt_δ_eq, hc, ← hhead,
      fromCslibHaltδ_work_move (h := htr) (hd := hd)]
    rfl
  have hcook : step (fromCslibHaltTM tm) c (representsWorkH_not_halting h) =
      applyDelta (fromCslibHaltTM tm) c (.work q') s' (ofCslibDir d) := by
    rw [step_eq_applyDelta, hδ]
  refine ⟨?_, ?_⟩
  · refine ⟨q', rfl, ?_⟩
    rw [hcook, applyDelta_state (M := fromCslibHaltTM tm) (q' := FromQH.work q')
      (s' := s') (d := ofCslibDir d)]
  · intro i
    rw [hcook]
    change biTapeAt ((cfg.BiTape.write s').move d) i =
      tapeAt (applyDelta (fromCslibHaltTM tm) c (.work q') s' (ofCslibDir d)) i
    rw [biTapeAt_write_move]
    cases d with
    | right =>
        change (if i = -1 then s' else biTapeAt cfg.BiTape (i + 1)) =
          tapeAt (applyDelta (fromCslibHaltTM tm) c (.work q') s' Dir.right) i
        rw [tapeAt_applyDelta_right (M := fromCslibHaltTM tm) (c := c)
          (q' := FromQH.work q') (s' := s') (i := i)]
        by_cases hi : i = -1
        · simp [hi]
        · simp [hi, h.2 (i + 1)]; rfl
    | left =>
        change (if i = 1 then s' else biTapeAt cfg.BiTape (i - 1)) =
          tapeAt (applyDelta (fromCslibHaltTM tm) c (.work q') s' Dir.left) i
        rw [tapeAt_applyDelta_left (M := fromCslibHaltTM tm) (c := c)
          (q' := FromQH.work q') (s' := s') (i := i)]
        by_cases hi : i = 1
        · simp [hi]
        · simp [hi, h.2 (i - 1)]; rfl

/-- One cslib stay is simulated by two official `fromCslibHaltTM` steps:
write-and-right into `undo`, then restore-and-left back to `work`. -/
theorem fromCslibHalt_step_stay {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibHaltTM tm)} {q q' : tm.State}
    (h : RepresentsWorkH (tm := tm) cfg c)
    (hs : cfg.state = some q)
    (htr : (tm.tr q cfg.BiTape.head).2 = some q')
    (hd : (tm.tr q cfg.BiTape.head).1.movement = none) :
    let s' := (tm.tr q cfg.BiTape.head).1.symbol
    let cfg' : tm.Cfg := ⟨some q', cfg.BiTape.write s'⟩
    let c1 := step (fromCslibHaltTM tm) c (representsWorkH_not_halting h)
    tm.step cfg = some cfg' ∧
      c1.state = FromQH.undo q' ∧
      ∀ (hnh1 : ¬ c1.IsHalting),
        RepresentsWorkH (tm := tm) cfg' (step (fromCslibHaltTM tm) c1 hnh1) := by
  have hc := representsWorkH_state h hs
  have hhead := representsWorkH_head (tm := tm) h
  intro s' cfg' c1
  have hstep : tm.step cfg = some cfg' := by
    cases cfg with
    | mk st tape =>
        have hst : st = some q := hs
        subst st
        unfold SingleTapeTM.step
        simp [htr, hd, BiTape.optionMove, cfg', s']
  have hδ : (fromCslibHaltTM tm).δ c.state c.scanned =
      (.undo q', s', Dir.right) := by
    rw [fromCslibHalt_δ_eq, hc, ← hhead,
      fromCslibHaltδ_work_stay (h := htr) (hd := hd)]
    rfl
  have hcook1 : c1 = applyDelta (fromCslibHaltTM tm) c (.undo q') s' Dir.right := by
    dsimp [c1]
    rw [step_eq_applyDelta, hδ]
  have hc1 : c1.state = FromQH.undo q' := by
    rw [hcook1, applyDelta_state (M := fromCslibHaltTM tm) (q' := FromQH.undo q')
      (s' := s') (d := Dir.right)]
  refine ⟨hstep, hc1, ?_⟩
  intro hnh1
  have hδ2 : (fromCslibHaltTM tm).δ c1.state c1.scanned =
      (.work q', c1.scanned, Dir.left) := by
    rw [fromCslibHalt_δ_eq, hc1]
    rfl
  have hcook2 :
      step (fromCslibHaltTM tm) c1 hnh1 =
        applyDelta (fromCslibHaltTM tm) c1 (.work q') c1.scanned Dir.left := by
    rw [step_eq_applyDelta, hδ2]
  refine ⟨⟨q', rfl, ?_⟩, ?_⟩
  · rw [hcook2, applyDelta_state (M := fromCslibHaltTM tm) (q' := FromQH.work q')
      (s' := c1.scanned) (d := Dir.left)]
  · intro i
    have ht1 : ∀ j, tapeAt c1 j =
        if j = -1 then s' else tapeAt c (j + 1) := by
      intro j
      rw [hcook1, tapeAt_applyDelta_right (M := fromCslibHaltTM tm) (c := c)
        (q' := FromQH.undo q') (s' := s') (i := j)]
      rfl
    rw [hcook2, tapeAt_applyDelta_left (M := fromCslibHaltTM tm) (c := c1)
      (q' := FromQH.work q') (s' := c1.scanned) (i := i)]
    have hscan : c1.scanned = tapeAt c 1 := by
      have hz : tapeAt c1 0 = tapeAt c 1 := by
        have h0 := ht1 0
        have : ¬ (0 : ℤ) = -1 := by omega
        simp [this] at h0
        exact h0
      rwa [tapeAt_zero] at hz
    rw [hscan]
    change biTapeAt (cfg.BiTape.write s') i =
      if i = 1 then tapeAt c 1 else tapeAt c1 (i - 1)
    rw [biTapeAt_write]
    by_cases h0 : i = 0
    · subst h0
      have : ¬ (0 : ℤ) = 1 := by omega
      simp [this]
      have htm : tapeAt c1 (0 - 1) = s' := by
        rw [show (0 - 1 : ℤ) = -1 by omega]
        have := ht1 (-1)
        simp at this
        exact this
      exact htm.symm
    · by_cases h1 : i = 1
      · subst h1
        have : ¬ (1 : ℤ) = 0 := by omega
        simp [this]
        exact h.2 1
      · simp [h0, h1]
        have hne : ¬ i - 1 = -1 := by omega
        have hj := ht1 (i - 1)
        simp [hne] at hj
        exact (h.2 i).trans hj.symm

/-- After `n` cslib steps with no earlier halt, `fromCslibHaltTM` is in a
representing `work` configuration at some time `k ∈ [n, 2n]`, or (if this
step is the cslib halt) has already accepted at such a `k` with tape
agreement. -/
theorem fromCslibHalt_sim (tm : SingleTapeTM α) [DecidableEq tm.State]
    (w : List α) :
    ∀ n, (∀ m < n, (iterCslib tm w m).state ≠ none) →
      ((iterCslib tm w n).state = none →
        ∃ k, n ≤ k ∧ k ≤ 2 * n ∧
          (run (fromCslibHaltTM tm) w k).state =
            (fromCslibHaltTM tm).qaccept ∧
          (∀ t < k, ¬ (run (fromCslibHaltTM tm) w t).IsHalting) ∧
          ∀ i : ℤ,
            tapeAt (run (fromCslibHaltTM tm) w k) i =
              biTapeAt (iterCslib tm w n).BiTape i) ∧
      ((iterCslib tm w n).state ≠ none →
        ∃ k, n ≤ k ∧ k ≤ 2 * n ∧
          RepresentsWorkH (iterCslib tm w n)
            (run (fromCslibHaltTM tm) w k) ∧
          ∀ t ≤ k, ¬ (run (fromCslibHaltTM tm) w t).IsHalting) := by
  intro n
  induction n with
  | zero =>
      intro _
      constructor
      · intro hs
        have : (SingleTapeTM.initCfg tm w).state = some tm.q₀ := rfl
        rw [iterCslib_zero] at hs
        simp [this] at hs
      · intro _
        refine ⟨0, le_rfl, le_rfl, ?_, ?_⟩
        · simpa [iterCslib_zero,
            show run (fromCslibHaltTM tm) w 0 = init (fromCslibHaltTM tm) w from rfl]
            using representsWorkH_init tm w
        · intro t ht
          have : t = 0 := Nat.le_zero.mp ht
          subst this
          simpa [run] using
            representsWorkH_not_halting (representsWorkH_init tm w)
  | succ n ih =>
      intro hlt
      have hlt' : ∀ m < n, (iterCslib tm w m).state ≠ none :=
        fun m hm => hlt m (Nat.lt_succ_of_lt hm)
      have hn : (iterCslib tm w n).state ≠ none := hlt n (Nat.lt_succ_self n)
      obtain ⟨k, hnk, hk2, hrep, hlivek⟩ := (ih hlt').2 hn
      obtain ⟨q, hs, _⟩ := hrep.1
      have hnh := representsWorkH_not_halting hrep
      have hrun : run (fromCslibHaltTM tm) w (k + 1) =
          step (fromCslibHaltTM tm) (run (fromCslibHaltTM tm) w k) hnh :=
        run_succ_of_not_halting (fromCslibHaltTM tm) w k hnh
      have n1k1 : n + 1 ≤ k + 1 := Nat.succ_le_succ hnk
      have k1le : k + 1 ≤ 2 * (n + 1) := by omega
      have k2le : k + 2 ≤ 2 * (n + 1) := by omega
      have n1k2 : n + 1 ≤ k + 2 := by omega
      cases hq : (tm.tr q (iterCslib tm w n).BiTape.head).2 with
      | none =>
          cases hd : (tm.tr q (iterCslib tm w n).BiTape.head).1.movement with
          | some d =>
              have hmv := fromCslibHalt_step_halt_move (tm := tm)
                (cfg := iterCslib tm w n) (c := run (fromCslibHaltTM tm) w k)
                (q := q) (d := d) hrep hs hq hd
              obtain ⟨hacc, hst, htape⟩ := hmv
              have hiter : iterCslib tm w (n + 1) = cslibHaltCfg (hs := hs) :=
                iterCfg_succ_some tm _ _ n hst
              constructor
              · intro _
                refine ⟨k + 1, n1k1, k1le, ?_, ?_, ?_⟩
                · rwa [hrun]
                · intro t ht
                  have : t ≤ k := Nat.lt_succ_iff.mp ht
                  exact hlivek t this
                · intro i
                  rw [hrun, hiter]
                  exact htape i
              · intro hne
                rw [hiter] at hne
                exact (hne rfl).elim
          | none =>
              have hst' := fromCslibHalt_step_halt_stay (tm := tm)
                (cfg := iterCslib tm w n) (c := run (fromCslibHaltTM tm) w k)
                (q := q) hrep hs hq hd
              obtain ⟨hst, ⟨hnh1, hrest⟩⟩ := hst'
              have hacc :
                  (step (fromCslibHaltTM tm)
                    (step (fromCslibHaltTM tm)
                      (run (fromCslibHaltTM tm) w k)
                      (representsWorkH_not_halting hrep))
                    hnh1).state =
                  (fromCslibHaltTM tm).qaccept := hrest.2.1
              have htape :
                  ∀ i : ℤ,
                    tapeAt
                      (step (fromCslibHaltTM tm)
                        (step (fromCslibHaltTM tm)
                          (run (fromCslibHaltTM tm) w k)
                          (representsWorkH_not_halting hrep))
                        hnh1) i =
                    biTapeAt (cslibHaltCfg (hs := hs)).BiTape i := hrest.2.2
              have hiter : iterCslib tm w (n + 1) = cslibHaltCfg (hs := hs) :=
                iterCfg_succ_some tm _ _ n hst
              have hnh1' : ¬ (run (fromCslibHaltTM tm) w (k + 1)).IsHalting := by
                rw [hrun]
                exact hnh1
              have hrun2 : run (fromCslibHaltTM tm) w (k + 2) =
                  step (fromCslibHaltTM tm)
                    (run (fromCslibHaltTM tm) w (k + 1)) hnh1' :=
                run_succ_of_not_halting (fromCslibHaltTM tm) w (k + 1) hnh1'
              have heq : run (fromCslibHaltTM tm) w (k + 2) =
                  step (fromCslibHaltTM tm)
                    (step (fromCslibHaltTM tm)
                      (run (fromCslibHaltTM tm) w k) hnh)
                    hnh1 :=
                hrun2.trans (step_eq_of_eq hrun hnh1' hnh1)
              constructor
              · intro _
                refine ⟨k + 2, n1k2, k2le, ?_, ?_, ?_⟩
                · rw [heq]
                  exact hacc
                · intro t ht
                  have ht' : t ≤ k + 1 := Nat.lt_succ_iff.mp ht
                  by_cases htk : t ≤ k
                  · exact hlivek t htk
                  · have : t = k + 1 := by omega
                    subst this
                    exact hnh1'
                · intro i
                  rw [heq, hiter]
                  exact htape i
              · intro hne
                rw [hiter] at hne
                exact (hne rfl).elim
      | some q' =>
          cases hd : (tm.tr q (iterCslib tm w n).BiTape.head).1.movement with
          | some d =>
              have hmv := fromCslibHalt_step_move (tm := tm)
                (cfg := iterCslib tm w n) (c := run (fromCslibHaltTM tm) w k)
                (q := q) (q' := q') (d := d) hrep hs hq hd
              obtain ⟨hst, hrep'⟩ := hmv
              have hiter : iterCslib tm w (n + 1) =
                  ⟨some q',
                    ((iterCslib tm w n).BiTape.write
                      (tm.tr q (iterCslib tm w n).BiTape.head).1.symbol).move d⟩ :=
                iterCfg_succ_some tm _ _ n hst
              constructor
              · intro hsnone
                rw [hiter] at hsnone
                cases hsnone
              · intro _
                refine ⟨k + 1, n1k1, k1le, ?_, ?_⟩
                · rw [hiter, hrun]
                  exact hrep'
                · intro t ht
                  by_cases htk : t ≤ k
                  · exact hlivek t htk
                  · have : t = k + 1 := by omega
                    subst this
                    rw [hrun]
                    exact representsWorkH_not_halting hrep'
          | none =>
              have hst' := fromCslibHalt_step_stay (tm := tm)
                (cfg := iterCslib tm w n) (c := run (fromCslibHaltTM tm) w k)
                (q := q) (q' := q') hrep hs hq hd
              obtain ⟨hst, hc1, hrep2⟩ := hst'
              have hiter : iterCslib tm w (n + 1) =
                  ⟨some q',
                    (iterCslib tm w n).BiTape.write
                      (tm.tr q (iterCslib tm w n).BiTape.head).1.symbol⟩ :=
                iterCfg_succ_some tm _ _ n hst
              have hnh1 : ¬ (step (fromCslibHaltTM tm)
                  (run (fromCslibHaltTM tm) w k) hnh).IsHalting :=
                fromCslibHalt_undo_not_halting hc1
              have hnh1' : ¬ (run (fromCslibHaltTM tm) w (k + 1)).IsHalting := by
                rw [hrun]
                exact hnh1
              have hrun2 : run (fromCslibHaltTM tm) w (k + 2) =
                  step (fromCslibHaltTM tm)
                    (run (fromCslibHaltTM tm) w (k + 1)) hnh1' :=
                run_succ_of_not_halting (fromCslibHaltTM tm) w (k + 1) hnh1'
              constructor
              · intro hsnone
                rw [hiter] at hsnone
                cases hsnone
              · intro _
                have hgoal : RepresentsWorkH (iterCslib tm w (n + 1))
                    (step (fromCslibHaltTM tm)
                      (step (fromCslibHaltTM tm)
                        (run (fromCslibHaltTM tm) w k) hnh)
                      hnh1) := by
                  rw [hiter]
                  exact hrep2 hnh1
                have heq : run (fromCslibHaltTM tm) w (k + 2) =
                    step (fromCslibHaltTM tm)
                      (step (fromCslibHaltTM tm)
                        (run (fromCslibHaltTM tm) w k) hnh)
                      hnh1 :=
                  hrun2.trans (step_eq_of_eq hrun hnh1' hnh1)
                refine ⟨k + 2, n1k2, k2le, ?_, ?_⟩
                · rw [heq]
                  exact hgoal
                · intro t ht
                  by_cases htk : t ≤ k
                  · exact hlivek t htk
                  · have ht1 : t = k + 1 ∨ t = k + 2 := by omega
                    rcases ht1 with rfl | rfl
                    · exact hnh1'
                    · rw [heq]
                      exact representsWorkH_not_halting hgoal

/-! ### Official Outputs postamble (`toCslibOutTM`) -/

variable {σ : Type} [DecidableEq σ] [Fintype σ]

open Relation

/-- Work and postamble states of `toCslibOutTM`. The Boolean is the
accept/reject bit recovered from the official halt state. -/
inductive OutQ (Q : Type) where
  | work : Q → OutQ Q
  | seekL : Bool → OutQ Q
  | plant : Bool → OutQ Q
  | eraseR : Bool → OutQ Q
  | home : Bool → OutQ Q
  deriving DecidableEq, Repr

instance {Q : Type} : Inhabited (OutQ Q) := ⟨.seekL false⟩

def outQEquiv (Q : Type) : Q ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool ≃ OutQ Q where
  toFun
    | .inl q => .work q
    | .inr (.inl b) => .seekL b
    | .inr (.inr (.inl b)) => .plant b
    | .inr (.inr (.inr (.inl b))) => .eraseR b
    | .inr (.inr (.inr (.inr b))) => .home b
  invFun
    | .work q => .inl q
    | .seekL b => .inr (.inl b)
    | .plant b => .inr (.inr (.inl b))
    | .eraseR b => .inr (.inr (.inr (.inl b)))
    | .home b => .inr (.inr (.inr (.inr b)))
  left_inv := by
    intro x
    rcases x with q | b | b | b | b <;> rfl
  right_inv := by
    intro x
    cases x <;> rfl

instance {Q : Type} [Fintype Q] : Fintype (OutQ Q) :=
  Fintype.ofEquiv (Q ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool) (outQEquiv Q)

/-- Accept is `true`, any other official halt state is `false`. -/
def outBit (M : TuringMachine σ) (q : M.Q) : Bool :=
  decide (q = M.qaccept)

/-- Decode a postamble-machine cell as a Cook symbol. Off-region `none`
and a parked output bit both read as the official blank. -/
def decodeOut {M : TuringMachine σ} : Option (M.Γ ⊕ Bool) → M.Γ
  | none => M.blank
  | some (.inl γ) => γ
  | some (.inr _) => M.blank

def encodeInput (M : TuringMachine σ) (w : List σ) : List (M.Γ ⊕ Bool) :=
  w.map (fun a => Sum.inl (M.embed a))

/-- Transition of the Outputs-postamble wrapper. Live work steps match
`toCslibTM` on the `Sum.inl` packing. On an official halt the machine
enters the postamble rather than cslib-halting, walks to the left end,
plants the accept/reject bit, erases the rest of the tape, and parks
the head on `BiTape.mk₁ [Sum.inr b]`. -/
def toCslibOutδ (M : TuringMachine σ) :
    OutQ M.Q → Option (M.Γ ⊕ Bool) →
      SingleTapeTM.Stmt (M.Γ ⊕ Bool) × Option (OutQ M.Q)
  | .work q, cell =>
      if M.IsHaltingState q then
        ({ symbol := cell, movement := none }, none)
      else
        let q' := (M.δ q (decodeOut (M := M) cell)).1
        let s' := (M.δ q (decodeOut (M := M) cell)).2.1
        let d := (M.δ q (decodeOut (M := M) cell)).2.2
        ({ symbol := some (.inl s'),
           movement := if M.IsHaltingState q' then none else some (toCslibDir d) },
          some (if M.IsHaltingState q' then .seekL (outBit M q') else .work q'))
  | .seekL b, cell =>
      match cell with
      | some _ => ({ symbol := cell, movement := some .left }, some (.seekL b))
      | none => ({ symbol := cell, movement := some .right }, some (.plant b))
  | .plant b, cell =>
      match cell with
      | some _ =>
          ({ symbol := some (.inr b), movement := some .right }, some (.eraseR b))
      | none =>
          ({ symbol := some (.inr b), movement := none }, none)
  | .eraseR b, cell =>
      match cell with
      | some _ => ({ symbol := none, movement := some .right }, some (.eraseR b))
      | none => ({ symbol := cell, movement := some .left }, some (.home b))
  | .home b, cell =>
      match cell with
      | some (.inr _) => ({ symbol := cell, movement := none }, none)
      | _ => ({ symbol := cell, movement := some .left }, some (.home b))

/-- cslib machine that simulates `M` and then erases to a single output
bit, with the head parked on that bit. -/
def toCslibOutTM (M : TuringMachine σ) : SingleTapeTM (M.Γ ⊕ Bool) where
  State := OutQ M.Q
  stateFintype := inferInstance
  q₀ := if M.IsHaltingState M.q0 then .seekL (outBit M M.q0) else .work M.q0
  tr := toCslibOutδ M

theorem toCslibOutTM_tr (M : TuringMachine σ) :
    (toCslibOutTM M).tr = toCslibOutδ M :=
  rfl

/-- Starting configuration: already in the postamble when `q₀` is an
official halt state, otherwise in `work q₀`, on the encoded input. -/
def startOutCfg (M : TuringMachine σ) (w : List σ) :
    (toCslibOutTM M).Cfg :=
  SingleTapeTM.initCfg (toCslibOutTM M) (encodeInput M w)

theorem startOutCfg_tape (M : TuringMachine σ) (w : List σ) :
    (startOutCfg M w).BiTape = BiTape.mk₁ (encodeInput M w) :=
  rfl

theorem startOutCfg_state_work (M : TuringMachine σ) (w : List σ)
    (h : ¬ M.IsHaltingState M.q0) :
    (startOutCfg M w).state = some (.work M.q0) := by
  simp [startOutCfg, SingleTapeTM.initCfg, toCslibOutTM, h]

theorem startOutCfg_state_seek (M : TuringMachine σ) (w : List σ)
    (h : M.IsHaltingState M.q0) :
    (startOutCfg M w).state = some (.seekL (outBit M M.q0)) := by
  simp [startOutCfg, SingleTapeTM.initCfg, toCslibOutTM, h]

/-- Every stored stack cell is `some` (no interior holes). Off-region
`none` appears only as an empty stack past the last stored cell, or as
the head of the empty tape. -/
def TapePacked {β : Type} (t : BiTape β) : Prop :=
  (∀ x ∈ t.left.toList, x.isSome) ∧ (∀ x ∈ t.right.toList, x.isSome)

theorem tapePacked_mk₁ {β : Type} (l : List β) : TapePacked (BiTape.mk₁ l) := by
  cases l with
  | nil =>
      simp [TapePacked, BiTape.mk₁, BiTape.nil, StackTape.nil_toList]
  | cons a t =>
      refine ⟨?_, ?_⟩
      · simp [BiTape.mk₁, StackTape.nil_toList]
      · intro x hx
        simp only [BiTape.mk₁, StackTape.mapSome, List.mem_map] at hx
        rcases hx with ⟨_, _, rfl⟩
        exact Option.isSome_some

theorem tapePacked_write {β : Type} (t : BiTape β) (s : Option β)
    (h : TapePacked t) : TapePacked (t.write s) :=
  h

theorem mem_toList_cons_some {β : Type} (a : β) (l : StackTape β) (x : Option β) :
    x ∈ (StackTape.cons (some a) l).toList ↔ x = some a ∨ x ∈ l.toList := by
  simp [StackTape.cons_some_toList]

theorem mem_toList_tail {β : Type} (l : StackTape β) {x : Option β}
    (hx : x ∈ l.tail.toList) : x ∈ l.toList := by
  rw [stack_tail_toList] at hx
  exact List.mem_of_mem_tail hx

theorem tapePacked_moveRight_of_some {β : Type} (t : BiTape β)
    (h : TapePacked t) (hs : t.head.isSome) : TapePacked (BiTape.moveRight t) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    -- left := cons t.head t.left
    have hhd : ∃ a, t.head = some a := Option.isSome_iff_exists.mp hs
    rcases hhd with ⟨a, ha⟩
    change x ∈ (StackTape.cons t.head t.left).toList at hx
    rw [ha] at hx
    rw [mem_toList_cons_some] at hx
    rcases hx with rfl | hx
    · exact Option.isSome_some
    · exact h.1 x hx
  · intro x hx
    -- right := t.right.tail
    exact h.2 x (mem_toList_tail t.right hx)

theorem tapePacked_moveLeft_of_some {β : Type} (t : BiTape β)
    (h : TapePacked t) (hs : t.head.isSome) : TapePacked (BiTape.moveLeft t) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact h.1 x (mem_toList_tail t.left hx)
  · intro x hx
    have hhd : ∃ a, t.head = some a := Option.isSome_iff_exists.mp hs
    rcases hhd with ⟨a, ha⟩
    change x ∈ (StackTape.cons t.head t.right).toList at hx
    rw [ha] at hx
    rw [mem_toList_cons_some] at hx
    rcases hx with rfl | hx
    · exact Option.isSome_some
    · exact h.2 x hx

/-- Work-phase cells are packed and carry only `Sum.inl` symbols. -/
def WorkClean {M : TuringMachine σ} (t : BiTape (M.Γ ⊕ Bool)) : Prop :=
  TapePacked t ∧
    (∀ x ∈ t.left.toList, ∃ γ : M.Γ, x = some (.inl γ)) ∧
    (∀ x ∈ t.right.toList, ∃ γ : M.Γ, x = some (.inl γ)) ∧
    (∀ γb, t.head = some γb → ∃ γ : M.Γ, γb = .inl γ)

theorem workClean_tapePacked {M : TuringMachine σ} {t : BiTape (M.Γ ⊕ Bool)}
    (h : WorkClean (M := M) t) : TapePacked t :=
  h.1

theorem workClean_write_inl {M : TuringMachine σ} (t : BiTape (M.Γ ⊕ Bool))
    (γ : M.Γ) (h : WorkClean (M := M) t) :
    WorkClean (M := M) (t.write (some (.inl γ))) := by
  refine ⟨tapePacked_write t (some (.inl γ)) h.1, h.2.1, h.2.2.1, ?_⟩
  intro γb hg
  have : (t.write (some (.inl γ))).head = some (.inl γ) := rfl
  rw [this] at hg
  exact ⟨γ, (Option.some.inj hg).symm⟩

theorem workClean_moveRight {M : TuringMachine σ} (t : BiTape (M.Γ ⊕ Bool))
    (h : WorkClean (M := M) t) (hs : t.head.isSome) :
    WorkClean (M := M) (BiTape.moveRight t) := by
  have hp := tapePacked_moveRight_of_some t h.1 hs
  have hhd : ∃ a, t.head = some a := Option.isSome_iff_exists.mp hs
  rcases hhd with ⟨a, ha⟩
  have ha' : ∃ γ, a = .inl γ := h.2.2.2 a ha
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ (StackTape.cons t.head t.left).toList at hx
    rw [ha] at hx
    rw [mem_toList_cons_some] at hx
    rcases hx with rfl | hx
    · rcases ha' with ⟨γ, rfl⟩
      exact ⟨γ, rfl⟩
    · exact h.2.1 x hx
  · intro x hx
    exact h.2.2.1 x (mem_toList_tail t.right hx)
  · intro γb hg
    change (t.right.head) = some γb at hg
    have : some γb ∈ t.right.toList := by
      rcases hrt : t.right.toList with _ | ⟨hd, _tl⟩
      · have : t.right.head = none := by simp [StackTape.head, hrt]
        rw [this] at hg
        cases hg
      · have : t.right.head = hd := by simp [StackTape.head, hrt]
        rw [this] at hg
        subst hg
        simp [hrt]
    rcases h.2.2.1 (some γb) this with ⟨γ, hγ⟩
    exact ⟨γ, Option.some.inj hγ⟩

theorem workClean_moveLeft {M : TuringMachine σ} (t : BiTape (M.Γ ⊕ Bool))
    (h : WorkClean (M := M) t) (hs : t.head.isSome) :
    WorkClean (M := M) (BiTape.moveLeft t) := by
  have hp := tapePacked_moveLeft_of_some t h.1 hs
  have hhd : ∃ a, t.head = some a := Option.isSome_iff_exists.mp hs
  rcases hhd with ⟨a, ha⟩
  have ha' : ∃ γ, a = .inl γ := h.2.2.2 a ha
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro x hx
    exact h.2.1 x (mem_toList_tail t.left hx)
  · intro x hx
    change x ∈ (StackTape.cons t.head t.right).toList at hx
    rw [ha] at hx
    rw [mem_toList_cons_some] at hx
    rcases hx with rfl | hx
    · rcases ha' with ⟨γ, rfl⟩
      exact ⟨γ, rfl⟩
    · exact h.2.2.1 x hx
  · intro γb hg
    change (t.left.head) = some γb at hg
    have : some γb ∈ t.left.toList := by
      rcases hlt : t.left.toList with _ | ⟨hd, _tl⟩
      · have : t.left.head = none := by simp [StackTape.head, hlt]
        rw [this] at hg
        cases hg
      · have : t.left.head = hd := by simp [StackTape.head, hlt]
        rw [this] at hg
        subst hg
        simp [hlt]
    rcases h.2.1 (some γb) this with ⟨γ, hγ⟩
    exact ⟨γ, Option.some.inj hγ⟩

theorem workClean_mk₁_encode (M : TuringMachine σ) (w : List σ) :
    WorkClean (M := M) (BiTape.mk₁ (encodeInput M w)) := by
  refine ⟨tapePacked_mk₁ (encodeInput M w), ?_, ?_, ?_⟩
  · intro x hx
    cases w with
    | nil =>
        simp [encodeInput, BiTape.mk₁, BiTape.nil, StackTape.nil_toList] at hx
    | cons a t =>
        simp [encodeInput, BiTape.mk₁, StackTape.nil_toList] at hx
  · intro x hx
    cases w with
    | nil =>
        simp [encodeInput, BiTape.mk₁, BiTape.nil, StackTape.nil_toList] at hx
    | cons a t =>
        have : x ∈ ((t.map (fun s => Sum.inl (M.embed s))).map some) := by
          simpa [encodeInput, BiTape.mk₁, StackTape.mapSome, List.map_cons, List.map_map]
            using hx
        rcases List.mem_map.mp this with ⟨y, hy, rfl⟩
        rcases List.mem_map.mp hy with ⟨s, _, rfl⟩
        exact ⟨M.embed s, rfl⟩
  · intro γb hg
    cases w with
    | nil =>
        simp [encodeInput, BiTape.mk₁, BiTape.nil] at hg
    | cons a t =>
        simp [encodeInput, BiTape.mk₁] at hg
        exact ⟨M.embed a, hg.symm⟩

/-- Work-phase representation: official live configurations agree with
`work` states of `toCslibOutTM` on the decoded integer tape. -/
def RepresentsOut {M : TuringMachine σ}
    (c : Config M) (cfg : (toCslibOutTM M).Cfg) : Prop :=
  (∃ q, ¬ M.IsHaltingState q ∧ c.state = q ∧ cfg.state = some (.work q)) ∧
    (∀ i : ℤ, decodeOut (M := M) (biTapeAt cfg.BiTape i) = tapeAt c i) ∧
    WorkClean (M := M) cfg.BiTape

theorem representsOut_head {M : TuringMachine σ}
    {c : Config M} {cfg : (toCslibOutTM M).Cfg}
    (h : RepresentsOut (M := M) c cfg) :
    decodeOut (M := M) cfg.BiTape.head = c.scanned := by
  have := h.2.1 0
  rwa [biTapeAt_zero, tapeAt_zero] at this

theorem decodeOut_inl {M : TuringMachine σ} (γ : M.Γ) :
    decodeOut (M := M) (some (.inl γ)) = γ :=
  rfl

theorem decodeOut_none {M : TuringMachine σ} :
    decodeOut (M := M) (none : Option (M.Γ ⊕ Bool)) = M.blank :=
  rfl

theorem decode_biTapeAt_mk₁_encode (M : TuringMachine σ) (w : List σ) (i : ℤ) :
    decodeOut (M := M) (biTapeAt (BiTape.mk₁ (encodeInput M w)) i) =
      if 0 ≤ i then (w.map M.embed).getD i.toNat M.blank else M.blank := by
  rw [biTapeAt_mk₁]
  by_cases hpos : 0 ≤ i
  · by_cases hi : i.toNat < (encodeInput M w).length
    · have hw : i.toNat < w.length := by
        simpa [encodeInput, List.length_map] using hi
      have hlen : i.toNat < (w.map M.embed).length := by
        simpa [List.length_map] using hw
      rw [dite_eq_left ⟨hpos, hi⟩, ite_eq_left hpos]
      have henc : (encodeInput M w)[i.toNat]'hi = Sum.inl (M.embed (w[i.toNat]'hw)) := by
        simp [encodeInput, List.getElem_map]
      rw [henc, decodeOut_inl, List.getD_eq_getElem (l := w.map M.embed) (d := M.blank) hlen,
        List.getElem_map]
    · have hw : (w.map M.embed).length ≤ i.toNat := by
        simpa [encodeInput, List.length_map] using Nat.not_lt.mp hi
      rw [dite_eq_right (fun h => hi h.2), ite_eq_left hpos, decodeOut_none,
        List.getD_eq_default (l := w.map M.embed) (d := M.blank) hw]
  · rw [dite_eq_right (fun h => hpos h.1), ite_eq_right hpos, decodeOut_none]

theorem representsOut_init (M : TuringMachine σ) (w : List σ)
    (h : ¬ M.IsHaltingState M.q0) :
    RepresentsOut (init M w) (startOutCfg M w) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨M.q0, h, init_state M w, startOutCfg_state_work M w h⟩
  · intro i
    rw [startOutCfg_tape, tapeAt_init, decode_biTapeAt_mk₁_encode]
    by_cases hpos : 0 ≤ i
    · rw [ite_eq_left hpos]
      by_cases hi : i.toNat < w.length
      · rw [dite_eq_left ⟨hpos, hi⟩,
          List.getD_eq_getElem (l := w.map M.embed) (d := M.blank)
            (by simpa [List.length_map] using hi),
          List.getElem_map]
      · rw [dite_eq_right (fun h => hi h.2),
          List.getD_eq_default (l := w.map M.embed) (d := M.blank)
            (by simpa [List.length_map] using Nat.not_lt.mp hi)]
    · have hneg : i < 0 := lt_of_not_ge hpos
      rw [ite_eq_right (not_le.mpr hneg),
        dite_eq_right (fun h => (not_le.mpr hneg) h.1)]
  · simpa [startOutCfg_tape] using workClean_mk₁_encode M w

/-- Time bound sufficient for the work simulation plus the three
postamble walks, once the official machine has halted by time `t`. -/
def outBound (t n : ℕ) : ℕ :=
  t + 8 * (t + n + 3) + 20


theorem toCslibOutδ_work (M : TuringMachine σ) (q : M.Q) (cell : Option (M.Γ ⊕ Bool))
    (h : ¬ M.IsHaltingState q) :
    toCslibOutδ M (.work q) cell =
      let q' := (M.δ q (decodeOut (M := M) cell)).1
      let s' := (M.δ q (decodeOut (M := M) cell)).2.1
      let d := (M.δ q (decodeOut (M := M) cell)).2.2
      ({ symbol := some (.inl s'),
         movement := if M.IsHaltingState q' then none else some (toCslibDir d) },
        some (if M.IsHaltingState q' then .seekL (outBit M q') else .work q')) := by
  unfold toCslibOutδ
  simp [h]

/-- Postamble-entry configuration: official machine has just halted,
and the wrapper is in `seekL` of the recovered bit, on a packed
`WorkClean` tape. The last wrapper work step writes the official
symbol and stays, so the head is on a `some` (except the empty-input
`q₀`-halt case, where the tape is `nil`). -/
def PostReady {M : TuringMachine σ}
    (c : Config M) (cfg : (toCslibOutTM M).Cfg) : Prop :=
  c.IsHalting ∧
    cfg.state = some (.seekL (outBit M c.state)) ∧
    WorkClean (M := M) cfg.BiTape ∧
    (cfg.BiTape.head = none → cfg.BiTape = ∅)

theorem representsOut_step {M : TuringMachine σ}
    {c : Config M} {cfg : (toCslibOutTM M).Cfg}
    (h : RepresentsOut (M := M) c cfg)
    (hnh : ¬ c.IsHalting) :
    let c' := step M c hnh
    let q' := (M.δ c.state c.scanned).1
    let s' := (M.δ c.state c.scanned).2.1
    let d := (M.δ c.state c.scanned).2.2
    ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
      (if M.IsHaltingState q' then PostReady c' cfg'
        else RepresentsOut c' cfg') := by
  intro c' q' s' d
  obtain ⟨⟨q, hqnh, hcst, hst⟩, htape, hclean⟩ := h
  have hq_eq : q = c.state := hcst.symm
  have hcook : c' = applyDelta M c q' s' d := by
    dsimp [c']
    rw [step_eq_applyDelta]
  cases cfg with
  | mk st tape =>
      have hst' : st = some (.work q) := hst
      subst st
      have hhead : decodeOut (M := M) tape.head = c.scanned := by
        have := htape 0
        rwa [biTapeAt_zero, tapeAt_zero] at this
      have hq' : (M.δ q (decodeOut (M := M) tape.head)).1 = q' := by
        rw [hhead, hq_eq]
      have hs' : (M.δ q (decodeOut (M := M) tape.head)).2.1 = s' := by
        rw [hhead, hq_eq]
      have hd' : (M.δ q (decodeOut (M := M) tape.head)).2.2 = d := by
        rw [hhead, hq_eq]
      have hcleanW : WorkClean (M := M) (tape.write (some (.inl s'))) :=
        workClean_write_inl (M := M) tape s' hclean
      by_cases hqh : M.IsHaltingState q'
      · have hδ : (toCslibOutTM M).tr
            (OutQ.work q : (toCslibOutTM M).State) tape.head =
            ({ symbol := some (.inl s'), movement := none },
              some (.seekL (outBit M q'))) := by
          rw [toCslibOutTM_tr, toCslibOutδ_work (h := hqnh)]
          simp [hq', hs', hd', hqh]; rfl
        let cfg' : (toCslibOutTM M).Cfg :=
          ⟨some (OutQ.seekL (outBit M q') : (toCslibOutTM M).State),
            tape.write (some (.inl s'))⟩
        have hstep : (toCslibOutTM M).step
            ⟨some (OutQ.work q : (toCslibOutTM M).State), tape⟩ = some cfg' := by
          change (match (toCslibOutTM M).tr
              (OutQ.work q : (toCslibOutTM M).State) tape.head with
            | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
            = some cfg'
          rw [hδ]
          simp [BiTape.optionMove, cfg']
        refine ⟨cfg', hstep, ?_⟩
        simp [hqh]
        refine ⟨?_, ?_, hcleanW, ?_⟩
        · rw [hcook, Config.IsHalting, applyDelta_state]
          exact hqh
        · dsimp [cfg']
          rw [hcook, applyDelta_state]
        · intro hnone
          have : (tape.write (some (.inl s'))).head = some (.inl s') := rfl
          rw [this] at hnone
          cases hnone
      · have hδ : (toCslibOutTM M).tr
            (OutQ.work q : (toCslibOutTM M).State) tape.head =
            ({ symbol := some (.inl s'), movement := some (toCslibDir d) },
              some (.work q')) := by
          rw [toCslibOutTM_tr, toCslibOutδ_work (h := hqnh)]
          simp [hq', hs', hd', hqh]; rfl
        let cfg' : (toCslibOutTM M).Cfg :=
          ⟨some (OutQ.work q'),
            (tape.write (some (.inl s'))).move (toCslibDir d)⟩
        have hstep : (toCslibOutTM M).step
            ⟨some (OutQ.work q : (toCslibOutTM M).State), tape⟩ = some cfg' := by
          change (match (toCslibOutTM M).tr
              (OutQ.work q : (toCslibOutTM M).State) tape.head with
            | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
            = some cfg'
          rw [hδ]
          simp [BiTape.optionMove, cfg']
        refine ⟨cfg', hstep, ?_⟩
        simp [hqh]
        have htape' : ∀ i, decodeOut (M := M) (biTapeAt cfg'.BiTape i) = tapeAt c' i := by
          intro i
          dsimp [cfg']
          rw [hcook]
          cases d with
          | right =>
              rw [show toCslibDir Dir.right = Turing.Dir.right from rfl,
                biTapeAt_write_move, tapeAt_applyDelta_right]
              by_cases hi : i = -1
              · simp [hi, decodeOut_inl]
              · simp [hi, htape]
          | left =>
              rw [show toCslibDir Dir.left = Turing.Dir.left from rfl,
                biTapeAt_write_move, tapeAt_applyDelta_left]
              by_cases hi : i = 1
              · simp [hi, decodeOut_inl]
              · simp [hi, htape]
        have hsW : (tape.write (some (.inl s'))).head.isSome :=
          Option.isSome_some
        have hclean' : WorkClean (M := M) cfg'.BiTape := by
          dsimp [cfg']
          cases d with
          | right =>
              simpa [toCslibDir, BiTape.move] using
                workClean_moveRight (M := M) (tape.write (some (.inl s'))) hcleanW hsW
          | left =>
              simpa [toCslibDir, BiTape.move] using
                workClean_moveLeft (M := M) (tape.write (some (.inl s'))) hcleanW hsW
        refine ⟨⟨q', hqh, ?_, ?_⟩, htape', hclean'⟩
        · rw [hcook, applyDelta_state]
        · dsimp [cfg']


def iterOut (M : TuringMachine σ) (w : List σ) : ℕ → (toCslibOutTM M).Cfg :=
  iterCfg (toCslibOutTM M) (startOutCfg M w)

theorem postReady_init_of_halt (M : TuringMachine σ) (w : List σ)
    (h : M.IsHaltingState M.q0) :
    PostReady (init M w) (startOutCfg M w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Config.IsHalting, init_state] using h
  · rw [startOutCfg_state_seek M w h, init_state]
  · simpa [startOutCfg_tape] using workClean_mk₁_encode M w
  · intro hnone
    cases w with
    | nil =>
        simp [startOutCfg_tape, encodeInput, BiTape.mk₁, BiTape.nil]
    | cons a t =>
        have hhd : (startOutCfg M (a :: t)).BiTape.head =
            some (Sum.inl (M.embed a)) := by
          simp [startOutCfg_tape, encodeInput, BiTape.mk₁]
        rw [hhd] at hnone
        cases hnone

theorem iterOut_zero (M : TuringMachine σ) (w : List σ) :
    iterOut M w 0 = startOutCfg M w :=
  rfl

/-- Official work steps are simulated one-for-one until the official
machine first halts, at which point the wrapper is `PostReady`. -/
theorem representsOut_run (M : TuringMachine σ) (w : List σ)
    (h0 : ¬ M.IsHaltingState M.q0) (n : ℕ)
    (hle : ∀ k < n, ¬ (run M w k).IsHalting) :
    if (run M w n).IsHalting then
      PostReady (run M w n) (iterOut M w n)
    else
      RepresentsOut (run M w n) (iterOut M w n) := by
  induction n with
  | zero =>
      have hrun0 : run M w 0 = init M w := rfl
      have hinit : ¬ (init M w).IsHalting := by
        simpa [Config.IsHalting, init_state] using h0
      rw [hrun0, iterOut_zero]
      simp [hinit]
      exact representsOut_init M w h0
  | succ n ih =>
      have hle_n : ¬ (run M w n).IsHalting := hle n (Nat.lt_succ_self n)
      have ih' := ih (fun k hk => hle k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      simp [hle_n] at ih'
      have hstep := representsOut_step (M := M) (c := run M w n)
        (cfg := iterOut M w n) ih' hle_n
      obtain ⟨cfg', htm, hnext⟩ := hstep
      have hiter : iterOut M w (n + 1) = cfg' :=
        iterCfg_succ_some (toCslibOutTM M) (startOutCfg M w) cfg' n htm
      have hrun : run M w (n + 1) = step M (run M w n) hle_n :=
        run_succ_of_not_halting (M := M) w n hle_n
      -- `hnext` is `if IsHaltingState q' then PostReady else RepresentsOut`
      -- and official halt of the successor is `IsHaltingState q'`.
      have hiff : (run M w (n + 1)).IsHalting ↔
          M.IsHaltingState (M.δ (run M w n).state (run M w n).scanned).1 := by
        rw [hrun, step_eq_applyDelta, Config.IsHalting, applyDelta_state]
      by_cases hqh : M.IsHaltingState (M.δ (run M w n).state (run M w n).scanned).1
      · have : (run M w (n + 1)).IsHalting := hiff.mpr hqh
        simp [this]
        simpa [hqh, hiter, hrun] using hnext
      · have : ¬ (run M w (n + 1)).IsHalting := fun hh => hqh (hiff.mp hh)
        simp [this]
        simpa [hqh, hiter, hrun] using hnext


theorem iterOut_relates_work (M : TuringMachine σ) (w : List σ)
    (h0 : ¬ M.IsHaltingState M.q0) (n : ℕ)
    (hle : ∀ k < n, ¬ (run M w k).IsHalting) :
    RelatesWithinSteps (toCslibOutTM M).TransitionRelation
      (startOutCfg M w) (iterOut M w n) n := by
  induction n with
  | zero =>
      exact RelatesWithinSteps.refl (startOutCfg M w)
  | succ n ih =>
      have hle_n : ¬ (run M w n).IsHalting := hle n (Nat.lt_succ_self n)
      have ih' := ih (fun k hk => hle k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      have hrep := representsOut_run M w h0 n
        (fun k hk => hle k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      simp [hle_n] at hrep
      obtain ⟨cfg', htm, _⟩ :=
        representsOut_step (M := M) (c := run M w n) (cfg := iterOut M w n) hrep hle_n
      have hiter : iterOut M w (n + 1) = cfg' :=
        iterCfg_succ_some (toCslibOutTM M) (startOutCfg M w) cfg' n htm
      have hsingle : RelatesWithinSteps (toCslibOutTM M).TransitionRelation
          (iterOut M w n) cfg' 1 :=
        RelatesWithinSteps.single (r := (toCslibOutTM M).TransitionRelation) htm
      rw [hiter]
      exact RelatesWithinSteps.trans ih' hsingle

theorem work_to_postReady (M : TuringMachine σ) (w : List σ)
    (h0 : ¬ M.IsHaltingState M.q0) (t : ℕ)
    (ht : (run M w t).IsHalting)
    (hle : ∀ k < t, ¬ (run M w k).IsHalting) :
    PostReady (run M w t) (iterOut M w t) ∧
      RelatesWithinSteps (toCslibOutTM M).TransitionRelation
        (startOutCfg M w) (iterOut M w t) t := by
  have hrun := representsOut_run M w h0 t hle
  simp [ht] at hrun
  exact ⟨hrun, iterOut_relates_work M w h0 t hle⟩

/-! ### Postamble one-step lemmas -/

theorem toCslibOut_step_seekL (M : TuringMachine σ) (b : Bool)
    (tape : BiTape (M.Γ ⊕ Bool)) :
    let cfg : (toCslibOutTM M).Cfg :=
      ⟨some (OutQ.seekL b : (toCslibOutTM M).State), tape⟩
    ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
      (if tape.head.isSome then
        cfg'.state = some (.seekL b) ∧
          cfg'.BiTape = BiTape.moveLeft tape
       else
        cfg'.state = some (.plant b) ∧
          cfg'.BiTape = BiTape.moveRight tape) := by
  intro cfg
  cases hhd : tape.head with
  | some v =>
      let cfg' : (toCslibOutTM M).Cfg :=
        ⟨some (.seekL b), BiTape.moveLeft tape⟩
      have hstep : (toCslibOutTM M).step cfg = some cfg' := by
        change (match (toCslibOutTM M).tr
            (OutQ.seekL b : (toCslibOutTM M).State) tape.head with
          | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
          = some cfg'
        rw [toCslibOutTM_tr, hhd]
        simp [toCslibOutδ, BiTape.optionMove, BiTape.move, cfg',
          biTape_write_eq_head tape (some v) hhd]; rfl
      refine ⟨cfg', hstep, ?_⟩
      simp only [Option.isSome, hhd, ↓reduceIte]
      exact ⟨rfl, rfl⟩
  | none =>
      let cfg' : (toCslibOutTM M).Cfg :=
        ⟨some (.plant b), BiTape.moveRight tape⟩
      have hstep : (toCslibOutTM M).step cfg = some cfg' := by
        change (match (toCslibOutTM M).tr
            (OutQ.seekL b : (toCslibOutTM M).State) tape.head with
          | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
          = some cfg'
        rw [toCslibOutTM_tr, hhd]
        simp [toCslibOutδ, BiTape.optionMove, BiTape.move, cfg',
          biTape_write_eq_head tape none hhd]; rfl
      refine ⟨cfg', hstep, ?_⟩
      simp only [Option.isSome, hhd, ↓reduceIte]
      exact ⟨rfl, rfl⟩

theorem toCslibOut_step_plant_some (M : TuringMachine σ) (b : Bool)
    (tape : BiTape (M.Γ ⊕ Bool)) (v : M.Γ ⊕ Bool)
    (hhd : tape.head = some v) :
    let cfg : (toCslibOutTM M).Cfg :=
      ⟨some (OutQ.plant b : (toCslibOutTM M).State), tape⟩
    ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
      cfg'.state = some (.eraseR b) ∧
        cfg'.BiTape = BiTape.moveRight (tape.write (some (.inr b))) := by
  intro cfg
  let cfg' : (toCslibOutTM M).Cfg :=
    ⟨some (.eraseR b), BiTape.moveRight (tape.write (some (.inr b)))⟩
  have hstep : (toCslibOutTM M).step cfg = some cfg' := by
    change (match (toCslibOutTM M).tr
        (OutQ.plant b : (toCslibOutTM M).State) tape.head with
      | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
      = some cfg'
    rw [toCslibOutTM_tr, hhd]
    simp [toCslibOutδ, BiTape.optionMove, BiTape.move, cfg']; rfl
  refine ⟨cfg', hstep, rfl, rfl⟩

theorem toCslibOut_step_plant_none (M : TuringMachine σ) (b : Bool)
    (tape : BiTape (M.Γ ⊕ Bool)) (hhd : tape.head = none) :
    let cfg : (toCslibOutTM M).Cfg :=
      ⟨some (OutQ.plant b : (toCslibOutTM M).State), tape⟩
    (toCslibOutTM M).step cfg =
      some { state := none, BiTape := tape.write (some (.inr b)) } := by
  intro cfg
  let cfg' : (toCslibOutTM M).Cfg :=
    ⟨none, tape.write (some (.inr b))⟩
  have hstep : (toCslibOutTM M).step cfg = some cfg' := by
    change (match (toCslibOutTM M).tr
        (OutQ.plant b : (toCslibOutTM M).State) tape.head with
      | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
      = some cfg'
    rw [toCslibOutTM_tr, hhd]
    simp [toCslibOutδ, BiTape.optionMove, cfg']; rfl
  exact hstep

theorem toCslibOut_step_eraseR_some (M : TuringMachine σ) (b : Bool)
    (tape : BiTape (M.Γ ⊕ Bool)) (v : M.Γ ⊕ Bool)
    (hhd : tape.head = some v) :
    let cfg : (toCslibOutTM M).Cfg :=
      ⟨some (OutQ.eraseR b : (toCslibOutTM M).State), tape⟩
    ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
      cfg'.state = some (.eraseR b) ∧
        cfg'.BiTape = BiTape.moveRight (tape.write none) := by
  intro cfg
  let cfg' : (toCslibOutTM M).Cfg :=
    ⟨some (.eraseR b), BiTape.moveRight (tape.write none)⟩
  have hstep : (toCslibOutTM M).step cfg = some cfg' := by
    change (match (toCslibOutTM M).tr
        (OutQ.eraseR b : (toCslibOutTM M).State) tape.head with
      | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
      = some cfg'
    rw [toCslibOutTM_tr, hhd]
    simp [toCslibOutδ, BiTape.optionMove, BiTape.move, cfg']; rfl
  refine ⟨cfg', hstep, rfl, rfl⟩

theorem toCslibOut_step_eraseR_none (M : TuringMachine σ) (b : Bool)
    (tape : BiTape (M.Γ ⊕ Bool)) (hhd : tape.head = none) :
    let cfg : (toCslibOutTM M).Cfg :=
      ⟨some (OutQ.eraseR b : (toCslibOutTM M).State), tape⟩
    ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
      cfg'.state = some (.home b) ∧
        cfg'.BiTape = BiTape.moveLeft tape := by
  intro cfg
  let cfg' : (toCslibOutTM M).Cfg :=
    ⟨some (.home b), BiTape.moveLeft tape⟩
  have hstep : (toCslibOutTM M).step cfg = some cfg' := by
    change (match (toCslibOutTM M).tr
        (OutQ.eraseR b : (toCslibOutTM M).State) tape.head with
      | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
      = some cfg'
    rw [toCslibOutTM_tr, hhd]
    simp [toCslibOutδ, BiTape.optionMove, BiTape.move, cfg',
      biTape_write_eq_head tape none hhd]; rfl
  refine ⟨cfg', hstep, rfl, rfl⟩

theorem toCslibOut_step_home_inr (M : TuringMachine σ) (b b' : Bool)
    (tape : BiTape (M.Γ ⊕ Bool)) (hhd : tape.head = some (.inr b')) :
    let cfg : (toCslibOutTM M).Cfg :=
      ⟨some (OutQ.home b : (toCslibOutTM M).State), tape⟩
    (toCslibOutTM M).step cfg =
      some { state := none, BiTape := tape } := by
  intro cfg
  let cfg' : (toCslibOutTM M).Cfg := ⟨none, tape⟩
  have hstep : (toCslibOutTM M).step cfg = some cfg' := by
    change (match (toCslibOutTM M).tr
        (OutQ.home b : (toCslibOutTM M).State) tape.head with
      | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
      = some cfg'
    rw [toCslibOutTM_tr, hhd]
    simp [toCslibOutδ, BiTape.optionMove, cfg',
      biTape_write_eq_head tape (some (.inr b')) hhd]; rfl
  exact hstep

theorem toCslibOut_step_home_else (M : TuringMachine σ) (b : Bool)
    (tape : BiTape (M.Γ ⊕ Bool))
    (hhd : ¬ ∃ b', tape.head = some (.inr b')) :
    let cfg : (toCslibOutTM M).Cfg :=
      ⟨some (OutQ.home b : (toCslibOutTM M).State), tape⟩
    ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
      cfg'.state = some (.home b) ∧
        cfg'.BiTape = BiTape.moveLeft tape := by
  intro cfg
  let cfg' : (toCslibOutTM M).Cfg :=
    ⟨some (.home b), BiTape.moveLeft tape⟩
  have hstep : (toCslibOutTM M).step cfg = some cfg' := by
    change (match (toCslibOutTM M).tr
        (OutQ.home b : (toCslibOutTM M).State) tape.head with
      | (stmt, qn) => some ⟨qn, (tape.write stmt.symbol).optionMove stmt.movement⟩)
      = some cfg'
    rw [toCslibOutTM_tr]
    -- discharge the `inr` branch using `hhd`
    match h : tape.head with
    | some (.inr b') =>
        exact (hhd ⟨b', h⟩).elim
    | none =>
        simp [toCslibOutδ, BiTape.optionMove, BiTape.move, cfg', h,
          biTape_write_eq_head tape none h]; rfl
    | some (.inl γ) =>
        simp [toCslibOutδ, BiTape.optionMove, BiTape.move, cfg', h,
          biTape_write_eq_head tape (some (.inl γ)) h]; rfl
  refine ⟨cfg', hstep, rfl, rfl⟩


/-! ### Postamble composition and official `OutputsWithinTime` -/

/-- Distance to the left end: one more than the stored left length when
the head itself is still a `some`. -/
def distLeft {β : Type} [DecidableEq β] (t : BiTape β) : ℕ :=
  t.left.length + if t.head = none then 0 else 1

theorem stack_eq_nil_of_toList_nil {β : Type} {s : StackTape β}
    (h : s.toList = []) : s = ∅ := by
  cases s
  subst h
  rfl

theorem biTape_eq_nil {β : Type} {t : BiTape β}
    (hh : t.head = none) (hl : t.left = ∅) (hr : t.right = ∅) :
    t = ∅ := by
  cases t
  cases hh
  cases hl
  cases hr
  rfl

theorem biTape_eq_mk₁_singleton {β : Type} {t : BiTape β} {x : β}
    (hh : t.head = some x) (hl : t.left = ∅) (hr : t.right = ∅) :
    t = BiTape.mk₁ [x] := by
  cases t
  cases hh
  cases hl
  cases hr
  rfl

theorem stack_cons_none_nil {β : Type} :
    StackTape.cons none (∅ : StackTape β) = ∅ :=
  stack_eq_nil_of_toList_nil (by simp [StackTape.cons_none_nil_toList])

theorem stack_head_nil {β : Type} : (StackTape.nil : StackTape β).head = none := by
  simp [StackTape.head, StackTape.nil_toList]

theorem stack_tail_nil {β : Type} : (StackTape.nil : StackTape β).tail = StackTape.nil := by
  simp [StackTape.tail, StackTape.nil_toList]

theorem stack_head_mem {β : Type} {l : StackTape β} {a : β}
    (h : l.head = some a) : some a ∈ l.toList := by
  rcases hlist : l.toList with _ | ⟨hd, _tl⟩
  · have : l.head = none := by simp [StackTape.head, hlist]
    rw [this] at h
    cases h
  · have : l.head = hd := by simp [StackTape.head, hlist]
    rw [this] at h
    subst h
    simp [hlist]

theorem workClean_nil (M : TuringMachine σ) : WorkClean (M := M) ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [TapePacked, BiTape.nil, StackTape.nil_toList]
  · simp [BiTape.nil, StackTape.nil_toList]
  · simp [BiTape.nil, StackTape.nil_toList]
  · intro γb hg
    simp [BiTape.nil] at hg

theorem length_tail_succ {β : Type} (l : StackTape β) (h : l.toList ≠ []) :
    l.tail.length + 1 = l.length := by
  rw [StackTape.length, StackTape.length, stack_tail_toList]
  cases hl : l.toList with
  | nil => exact (h hl).elim
  | cons _ t => simp [hl]

theorem workClean_moveRight_of_none_left_empty {M : TuringMachine σ}
    (t : BiTape (M.Γ ⊕ Bool))
    (h : WorkClean (M := M) t) (hn : t.head = none) (hl : t.left = ∅) :
    WorkClean (M := M) (BiTape.moveRight t) := by
  have hl' : (BiTape.moveRight t).left = ∅ := by
    change StackTape.cons t.head t.left = ∅
    rw [hn, hl]
    exact stack_cons_none_nil
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    have : (BiTape.moveRight t).left.toList = [] := by simp [hl']
    rw [this] at hx
    cases hx
  · intro x hx
    exact h.1.2 x (mem_toList_tail t.right hx)
  · intro x hx
    have : (BiTape.moveRight t).left.toList = [] := by simp [hl']
    rw [this] at hx
    cases hx
  · intro x hx
    exact h.2.2.1 x (mem_toList_tail t.right hx)
  · intro γb hg
    have hrh : t.right.head = some γb := by
      simpa [BiTape.moveRight] using hg
    have hmem : some γb ∈ t.right.toList := stack_head_mem hrh
    rcases h.2.2.1 (some γb) hmem with ⟨γ, hγ⟩
    exact ⟨γ, Option.some.inj hγ⟩

theorem right_eq_nil_of_packed_head {β : Type} {l : StackTape β}
    (hp : ∀ x ∈ l.toList, x.isSome) (hn : l.head = none) : l = ∅ := by
  rcases hlist : l.toList with _ | ⟨hd, _⟩
  · exact stack_eq_nil_of_toList_nil hlist
  · have : l.head = hd := by simp [StackTape.head, hlist]
    rw [this] at hn
    have : hd.isSome := hp hd (by simp [hlist])
    rw [hn] at this
    simp at this

/-- Walk invariant used after `PostReady`: packed `WorkClean` tape, and
a `none` under the head means the left stack is already empty. -/
def SeekInv {M : TuringMachine σ} (t : BiTape (M.Γ ⊕ Bool)) : Prop :=
  WorkClean (M := M) t ∧ (t.head = none → t.left = ∅)

theorem seekInv_of_postReady {M : TuringMachine σ}
    {c : Config M} {cfg : (toCslibOutTM M).Cfg}
    (h : PostReady (M := M) c cfg) : SeekInv (M := M) cfg.BiTape :=
  ⟨h.2.2.1, fun hn => by
    have := h.2.2.2 hn
    simp [this, BiTape.nil]⟩

theorem seekL_step (M : TuringMachine σ) (b : Bool)
    (tape : BiTape (M.Γ ⊕ Bool))
    (hinv : SeekInv (M := M) tape) :
    let cfg : (toCslibOutTM M).Cfg :=
      ⟨some (OutQ.seekL b : (toCslibOutTM M).State), tape⟩
    ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
      RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 ∧
      (if tape.head.isSome then
        cfg'.state = some (.seekL b) ∧
          SeekInv (M := M) cfg'.BiTape ∧
          distLeft (β := M.Γ ⊕ Bool) cfg'.BiTape < distLeft (β := M.Γ ⊕ Bool) tape
       else
        cfg'.state = some (.plant b) ∧
          SeekInv (M := M) cfg'.BiTape ∧
          cfg'.BiTape.left = ∅ ∧
          (cfg'.BiTape.head = none → cfg'.BiTape = ∅)) := by
  intro cfg
  obtain ⟨cfg', hstep, hdesc⟩ := toCslibOut_step_seekL M b tape
  have hrel : RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 :=
    RelatesWithinSteps.single (r := (toCslibOutTM M).TransitionRelation) hstep
  refine ⟨cfg', hstep, hrel, ?_⟩
  rcases hinv with ⟨hc, hleft⟩
  by_cases hs : tape.head.isSome = true
  · have hdesc' := hdesc
    simp only [hs, ↓reduceIte] at hdesc'
    rcases hdesc' with ⟨hst, htape'⟩
    have hsome : ∃ a, tape.head = some a := Option.isSome_iff_exists.mp hs
    rcases hsome with ⟨a, ha⟩
    have hcl : WorkClean (M := M) (BiTape.moveLeft tape) :=
      workClean_moveLeft (M := M) tape hc hs
    have hinv' : SeekInv (M := M) (BiTape.moveLeft tape) := by
      refine ⟨hcl, ?_⟩
      intro hnone
      have hL : tape.left.head = none := by
        change (BiTape.moveLeft tape).head = none at hnone
        simpa [BiTape.moveLeft] using hnone
      have hempty : tape.left.toList = [] := by
        rcases hlist : tape.left.toList with _ | ⟨hd, _⟩
        · rfl
        · have hhd : tape.left.head = hd := by simp [StackTape.head, hlist]
          obtain ⟨γ, hγ⟩ := hc.2.1 hd (by simp [hlist])
          rw [hhd, hγ] at hL
          cases hL
      have hl0 : tape.left = ∅ := stack_eq_nil_of_toList_nil hempty
      change (BiTape.moveLeft tape).left = ∅
      rw [show (BiTape.moveLeft tape).left = tape.left.tail from rfl, hl0,
        StackTape.empty_eq_nil]
      exact stack_tail_nil
    have hlt : distLeft (β := M.Γ ⊕ Bool) (BiTape.moveLeft tape) <
        distLeft (β := M.Γ ⊕ Bool) tape := by
      unfold distLeft
      have hne : tape.head ≠ none := by intro h; rw [h] at ha; cases ha
      simp only [hne, ↓reduceIte]
      by_cases hL : tape.left.toList = []
      · have hl0 : tape.left = ∅ := stack_eq_nil_of_toList_nil hL
        have hhd' : (BiTape.moveLeft tape).head = none := by
          change tape.left.head = none
          rw [hl0, StackTape.empty_eq_nil]
          exact stack_head_nil
        have hl' : (BiTape.moveLeft tape).left = ∅ := by
          change tape.left.tail = ∅
          rw [hl0, StackTape.empty_eq_nil]
          exact stack_tail_nil
        simp [hhd', hl', StackTape.length_nil, hl0]
      · have hsL : tape.left.head.isSome = true := by
          rcases hlist : tape.left.toList with _ | ⟨hd, _⟩
          · exact (hL hlist).elim
          · have : tape.left.head = hd := by simp [StackTape.head, hlist]
            obtain ⟨γ, hγ⟩ := hc.2.1 hd (by simp [hlist])
            simp [this, hγ]
        have hneL : tape.left.head ≠ none := by
          intro h
          simp [h] at hsL
        have hhd' : (BiTape.moveLeft tape).head ≠ none := by
          change tape.left.head ≠ none
          exact hneL
        simp only [hhd', ↓reduceIte]
        have := length_tail_succ tape.left hL
        -- moveLeft.left.length = tape.left.tail.length
        change tape.left.tail.length + 1 < tape.left.length + 1
        omega
    simp only [hs, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · simpa [htape'] using hst
    · simpa [htape'] using hinv'
    · simpa [htape'] using hlt
  · have hnone : tape.head = none := by
      cases hhd : tape.head with
      | none => rfl
      | some v =>
          have : tape.head.isSome = true := by simp [hhd]
          exact (hs this).elim
    have hdesc' := hdesc
    have hs' : tape.head.isSome = false := by simp [hnone]
    simp only [hs', ↓reduceIte] at hdesc'
    rcases hdesc' with ⟨hst, htape'⟩
    have hl : tape.left = ∅ := hleft hnone
    have hcl : WorkClean (M := M) (BiTape.moveRight tape) :=
      workClean_moveRight_of_none_left_empty tape hc hnone hl
    have hl' : (BiTape.moveRight tape).left = ∅ := by
      change StackTape.cons tape.head tape.left = ∅
      rw [hnone, hl]
      exact stack_cons_none_nil
    have hinv' : SeekInv (M := M) (BiTape.moveRight tape) :=
      ⟨hcl, fun _ => hl'⟩
    have hnil : (BiTape.moveRight tape).head = none → BiTape.moveRight tape = ∅ := by
      intro hnone
      have hr : tape.right = ∅ :=
        right_eq_nil_of_packed_head hc.1.2 (by simpa [BiTape.moveRight] using hnone)
      exact biTape_eq_nil hnone hl' (by
        change tape.right.tail = ∅
        rw [hr]
        exact stack_tail_nil)
    simp only [hs', ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [htape'] using hst
    · simpa [htape'] using hinv'
    · simpa [htape'] using hl'
    · simpa [htape'] using hnil


theorem cfg_eq_seekL {M : TuringMachine σ} {b : Bool}
    {cfg : (toCslibOutTM M).Cfg}
    (h : cfg.state = some (OutQ.seekL b)) :
    cfg = ⟨some (OutQ.seekL b : (toCslibOutTM M).State), cfg.BiTape⟩ := by
  cases cfg
  cases h
  rfl

theorem seekL_reaches_plant (M : TuringMachine σ) (b : Bool)
    (cfg : (toCslibOutTM M).Cfg)
    (hst : cfg.state = some (OutQ.seekL b))
    (hinv : SeekInv (M := M) cfg.BiTape) :
    ∃ cfg', RelatesWithinSteps (toCslibOutTM M).TransitionRelation
        cfg cfg' (distLeft (β := M.Γ ⊕ Bool) cfg.BiTape + 1) ∧
      cfg'.state = some (.plant b) ∧
      SeekInv (M := M) cfg'.BiTape ∧
      cfg'.BiTape.left = ∅ ∧
      (cfg'.BiTape.head = none → cfg'.BiTape = ∅) := by
  suffices ∀ n (cfg : (toCslibOutTM M).Cfg),
      n = distLeft (β := M.Γ ⊕ Bool) cfg.BiTape →
      cfg.state = some (OutQ.seekL b) →
      SeekInv (M := M) cfg.BiTape →
      ∃ cfg', RelatesWithinSteps (toCslibOutTM M).TransitionRelation
          cfg cfg' (n + 1) ∧
        cfg'.state = some (.plant b) ∧
        SeekInv (M := M) cfg'.BiTape ∧
        cfg'.BiTape.left = ∅ ∧
        (cfg'.BiTape.head = none → cfg'.BiTape = ∅) by
    exact this (distLeft (β := M.Γ ⊕ Bool) cfg.BiTape) cfg rfl hst hinv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro cfg hn hst hinv
    have heq := cfg_eq_seekL hst
    obtain ⟨cfg1, _hstep, hrel, hdesc⟩ := seekL_step M b cfg.BiTape hinv
    have hrel' : RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg1 1 := by
      rw [heq]
      exact hrel
    by_cases hs : cfg.BiTape.head.isSome = true
    · simp only [hs, ↓reduceIte] at hdesc
      rcases hdesc with ⟨hst1, hinv1, hlt⟩
      have hltn : distLeft (β := M.Γ ⊕ Bool) cfg1.BiTape < n := by
        rw [hn]
        exact hlt
      obtain ⟨cfg2, hrel2, hst2, hinv2, hl2, hnil2⟩ :=
        ih (distLeft (β := M.Γ ⊕ Bool) cfg1.BiTape) hltn cfg1 rfl hst1 hinv1
      refine ⟨cfg2, ?_, hst2, hinv2, hl2, hnil2⟩
      have hsum : RelatesWithinSteps (toCslibOutTM M).TransitionRelation
          cfg cfg2 (1 + (distLeft (β := M.Γ ⊕ Bool) cfg1.BiTape + 1)) :=
        RelatesWithinSteps.trans hrel' hrel2
      exact RelatesWithinSteps.mono
        (by omega : 1 + (distLeft (β := M.Γ ⊕ Bool) cfg1.BiTape + 1) ≤ n + 1) hsum
    · have hs' : cfg.BiTape.head.isSome = false := by
        cases hhd : cfg.BiTape.head with
        | none => simp [hhd]
        | some v =>
            have : cfg.BiTape.head.isSome = true := by simp [hhd]
            exact (hs this).elim
      simp only [hs', ↓reduceIte] at hdesc
      rcases hdesc with ⟨hst1, hinv1, hl1, hnil1⟩
      have hn0 : n = 0 := by
        have hnone : cfg.BiTape.head = none := by
          cases hhd : cfg.BiTape.head with
          | none => rfl
          | some v =>
              have : cfg.BiTape.head.isSome = true := by simp [hhd]
              exact (hs this).elim
        have hl0 : cfg.BiTape.left = ∅ := hinv.2 hnone
        subst hn
        unfold distLeft
        simp [hnone, hl0, StackTape.length_nil]
      refine ⟨cfg1, ?_, hst1, hinv1, hl1, hnil1⟩
      rw [hn0]
      exact hrel'


/-! ### Plant / erase / home composition -/

theorem stack_cons_none_toList_of_ne_nil {β : Type} (l : StackTape β)
    (h : l.toList ≠ []) :
    (StackTape.cons none l).toList = none :: l.toList := by
  cases l with
  | mk xs _hx =>
    cases xs with
    | nil => exact (h rfl).elim
    | cons hd tl =>
        rfl

def bitLeft {M : TuringMachine σ} (b : Bool) (l : StackTape (M.Γ ⊕ Bool)) : Prop :=
  ∃ k, l.toList = List.replicate k none ++ [some (.inr b)]

theorem bitLeft_singleton {M : TuringMachine σ} (b : Bool) :
    bitLeft (M := M) b (StackTape.cons (some (.inr b)) ∅) :=
  ⟨0, by simp [StackTape.cons_some_toList, StackTape.nil_toList]⟩

theorem bitLeft_ne_nil {M : TuringMachine σ} {b : Bool} {l : StackTape (M.Γ ⊕ Bool)}
    (h : bitLeft (M := M) b l) : l.toList ≠ [] := by
  rcases h with ⟨k, hk⟩
  intro he
  have hlen : l.toList.length = k + 1 := by
    rw [hk]
    simp [List.length_append, List.length_replicate]
  rw [he] at hlen
  simp at hlen

theorem bitLeft_cons_none {M : TuringMachine σ} {b : Bool} {l : StackTape (M.Γ ⊕ Bool)}
    (h : bitLeft (M := M) b l) :
    bitLeft (M := M) b (StackTape.cons none l) := by
  have hne := bitLeft_ne_nil (M := M) h
  rcases h with ⟨k, hk⟩
  refine ⟨k + 1, ?_⟩
  rw [stack_cons_none_toList_of_ne_nil l hne, hk, List.replicate_succ, List.cons_append]

theorem bitLeft_head_tail {M : TuringMachine σ} {b : Bool} {l : StackTape (M.Γ ⊕ Bool)}
    (h : bitLeft (M := M) b l) :
    (l.head = some (.inr b) ∧ l.tail = ∅) ∨
      (l.head = none ∧ bitLeft (M := M) b l.tail) := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero =>
      refine Or.inl ?_
      constructor
      · simp [StackTape.head, hk]
      · apply stack_eq_nil_of_toList_nil
        rw [stack_tail_toList, hk]
        simp
  | succ k =>
      refine Or.inr ?_
      constructor
      · simp [StackTape.head, hk, List.replicate_succ]
      · refine ⟨k, ?_⟩
        rw [stack_tail_toList, hk, List.replicate_succ]
        simp

def EraseInv {M : TuringMachine σ} (b : Bool) (t : BiTape (M.Γ ⊕ Bool)) : Prop :=
  bitLeft (M := M) b t.left ∧
    (∀ x ∈ t.right.toList, x.isSome) ∧
    (t.head = none → t.right = ∅)

def HomeInv {M : TuringMachine σ} (b : Bool) (t : BiTape (M.Γ ⊕ Bool)) : Prop :=
  t.right = ∅ ∧
    ((t.head = some (.inr b) ∧ t.left = ∅) ∨
      (t.head = none ∧ bitLeft (M := M) b t.left))

def eraseDist {β : Type} [DecidableEq β] (t : BiTape β) : ℕ :=
  if t.head.isSome then t.right.length + 1 else 0

def homeDist {M : TuringMachine σ} (b : Bool) (t : BiTape (M.Γ ⊕ Bool)) : ℕ :=
  if t.head = some (.inr b) then 1 else t.left.length + 1

theorem cfg_eq_plant {M : TuringMachine σ} {b : Bool} {cfg : (toCslibOutTM M).Cfg}
    (h : cfg.state = some (OutQ.plant b)) :
    cfg = ⟨some (OutQ.plant b : (toCslibOutTM M).State), cfg.BiTape⟩ := by
  cases cfg; cases h; rfl

theorem cfg_eq_eraseR {M : TuringMachine σ} {b : Bool} {cfg : (toCslibOutTM M).Cfg}
    (h : cfg.state = some (OutQ.eraseR b)) :
    cfg = ⟨some (OutQ.eraseR b : (toCslibOutTM M).State), cfg.BiTape⟩ := by
  cases cfg; cases h; rfl

theorem cfg_eq_home {M : TuringMachine σ} {b : Bool} {cfg : (toCslibOutTM M).Cfg}
    (h : cfg.state = some (OutQ.home b)) :
    cfg = ⟨some (OutQ.home b : (toCslibOutTM M).State), cfg.BiTape⟩ := by
  cases cfg; cases h; rfl

theorem plant_none_halt (M : TuringMachine σ) (b : Bool)
    (cfg : (toCslibOutTM M).Cfg)
    (hst : cfg.state = some (OutQ.plant b))
    (hnil : cfg.BiTape = ∅) :
    (toCslibOutTM M).step cfg =
      some (SingleTapeTM.haltCfg (toCslibOutTM M) [Sum.inr b]) := by
  have heq := cfg_eq_plant hst
  have hhd : cfg.BiTape.head = none := by simp [hnil, BiTape.nil]
  have hw : cfg.BiTape.write (some (Sum.inr b)) = BiTape.mk₁ [Sum.inr b] := by
    apply biTape_eq_mk₁_singleton
    · simp [BiTape.write, hnil, BiTape.nil]
    · simp [BiTape.write, hnil, BiTape.nil]
    · simp [BiTape.write, hnil, BiTape.nil]
  rw [heq, toCslibOut_step_plant_none M b cfg.BiTape hhd, hw, SingleTapeTM.haltCfg]


theorem plant_some_to_erase (M : TuringMachine σ) (b : Bool)
    (cfg : (toCslibOutTM M).Cfg)
    (hst : cfg.state = some (OutQ.plant b))
    (hl : cfg.BiTape.left = ∅)
    (v : M.Γ ⊕ Bool) (hhd : cfg.BiTape.head = some v)
    (hrp : ∀ x ∈ cfg.BiTape.right.toList, x.isSome) :
    ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
      RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 ∧
      cfg'.state = some (.eraseR b) ∧
      EraseInv (M := M) b cfg'.BiTape ∧
      eraseDist (β := M.Γ ⊕ Bool) cfg'.BiTape ≤ cfg.BiTape.right.length := by
  have heq := cfg_eq_plant hst
  obtain ⟨cfg', hstep0, hst', htape'⟩ :=
    toCslibOut_step_plant_some M b cfg.BiTape v hhd
  have hstep : (toCslibOutTM M).step cfg = some cfg' := by
    rw [heq]; exact hstep0
  have hrel : RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 :=
    RelatesWithinSteps.single (r := (toCslibOutTM M).TransitionRelation) hstep
  have hE : EraseInv (M := M) b cfg'.BiTape := by
    rw [htape']
    refine ⟨?_, ?_, ?_⟩
    · have : (BiTape.moveRight (cfg.BiTape.write (some (.inr b)))).left =
          StackTape.cons (some (.inr b)) ∅ := by
        change StackTape.cons (cfg.BiTape.write (some (.inr b))).head
            (cfg.BiTape.write (some (.inr b))).left = _
        simp [BiTape.write, hl]
      rw [this]
      exact bitLeft_singleton (M := M) b
    · intro x hx
      have : x ∈ cfg.BiTape.right.tail.toList := by
        simpa [BiTape.moveRight, BiTape.write] using hx
      exact hrp x (mem_toList_tail cfg.BiTape.right this)
    · intro hnone
      have hrn : cfg.BiTape.right.head = none := by
        simpa [BiTape.moveRight, BiTape.write] using hnone
      have hr0 : cfg.BiTape.right = ∅ := right_eq_nil_of_packed_head hrp hrn
      change cfg.BiTape.right.tail = ∅
      rw [hr0]
      exact stack_tail_nil
  have hdist : eraseDist (β := M.Γ ⊕ Bool) cfg'.BiTape ≤ cfg.BiTape.right.length := by
    rw [htape']
    unfold eraseDist
    by_cases hs : (BiTape.moveRight (cfg.BiTape.write (some (.inr b)))).head.isSome = true
    · simp only [hs, ↓reduceIte]
      have : (BiTape.moveRight (cfg.BiTape.write (some (.inr b)))).right =
          cfg.BiTape.right.tail := by
        simp [BiTape.moveRight, BiTape.write]
      rw [this]
      have hne : cfg.BiTape.right.toList ≠ [] := by
        intro hr
        have hr0 : cfg.BiTape.right = ∅ := stack_eq_nil_of_toList_nil hr
        have hhdn : (BiTape.moveRight (cfg.BiTape.write (some (.inr b)))).head = none := by
          change cfg.BiTape.right.head = none
          rw [hr0, StackTape.empty_eq_nil]
          exact stack_head_nil
        have hfalse : (BiTape.moveRight (cfg.BiTape.write (some (.inr b)))).head.isSome =
            false := by simp [hhdn]
        rw [hfalse] at hs
        exact Bool.noConfusion hs
      have := length_tail_succ cfg.BiTape.right hne
      omega
    · simp only [show (BiTape.moveRight (cfg.BiTape.write (some (.inr b)))).head.isSome = false
          from by
            cases h : (BiTape.moveRight (cfg.BiTape.write (some (.inr b)))).head with
            | none => simp [h]
            | some _ =>
                have : (BiTape.moveRight (cfg.BiTape.write (some (.inr b)))).head.isSome = true :=
                  by simp [h]
                exact (hs this).elim, ↓reduceIte]
      exact Nat.zero_le _
  exact ⟨cfg', hstep, hrel, hst', hE, hdist⟩

theorem eraseR_step (M : TuringMachine σ) (b : Bool)
    (cfg : (toCslibOutTM M).Cfg)
    (hst : cfg.state = some (OutQ.eraseR b))
    (hE : EraseInv (M := M) b cfg.BiTape) :
    if cfg.BiTape.head.isSome then
      ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
        RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 ∧
        cfg'.state = some (.eraseR b) ∧
        EraseInv (M := M) b cfg'.BiTape ∧
        eraseDist (β := M.Γ ⊕ Bool) cfg'.BiTape <
          eraseDist (β := M.Γ ⊕ Bool) cfg.BiTape
    else
      ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
        RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 ∧
        cfg'.state = some (.home b) ∧
        HomeInv (M := M) b cfg'.BiTape := by
  have heq := cfg_eq_eraseR hst
  by_cases hs : cfg.BiTape.head.isSome = true
  · have hsome : ∃ v, cfg.BiTape.head = some v := Option.isSome_iff_exists.mp hs
    rcases hsome with ⟨v, hv⟩
    obtain ⟨cfg', hstep0, hst', htape'⟩ :=
      toCslibOut_step_eraseR_some M b cfg.BiTape v hv
    have hstep : (toCslibOutTM M).step cfg = some cfg' := by
      rw [heq]; exact hstep0
    have hrel : RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 :=
      RelatesWithinSteps.single (r := (toCslibOutTM M).TransitionRelation) hstep
    have hE' : EraseInv (M := M) b cfg'.BiTape := by
      rw [htape']
      refine ⟨?_, ?_, ?_⟩
      · change bitLeft (M := M) b
          (StackTape.cons (cfg.BiTape.write none).head (cfg.BiTape.write none).left)
        have : StackTape.cons (cfg.BiTape.write none).head (cfg.BiTape.write none).left =
            StackTape.cons none cfg.BiTape.left := by
          simp [BiTape.write]
        rw [this]
        exact bitLeft_cons_none (M := M) hE.1
      · intro x hx
        have : x ∈ cfg.BiTape.right.tail.toList := by
          simpa [BiTape.moveRight, BiTape.write] using hx
        exact hE.2.1 x (mem_toList_tail cfg.BiTape.right this)
      · intro hnone
        have hrn : cfg.BiTape.right.head = none := by
          simpa [BiTape.moveRight, BiTape.write] using hnone
        have hr0 : cfg.BiTape.right = ∅ := right_eq_nil_of_packed_head hE.2.1 hrn
        change cfg.BiTape.right.tail = ∅
        rw [hr0]
        exact stack_tail_nil
    have hlt : eraseDist (β := M.Γ ⊕ Bool) cfg'.BiTape <
        eraseDist (β := M.Γ ⊕ Bool) cfg.BiTape := by
      rw [htape']
      unfold eraseDist
      simp only [hs, ↓reduceIte]
      by_cases hr : cfg.BiTape.right.toList = []
      · have hr0 : cfg.BiTape.right = ∅ := stack_eq_nil_of_toList_nil hr
        have hhd' : (BiTape.moveRight (cfg.BiTape.write none)).head = none := by
          change cfg.BiTape.right.head = none
          rw [hr0, StackTape.empty_eq_nil]
          exact stack_head_nil
        have : (BiTape.moveRight (cfg.BiTape.write none)).head.isSome = false := by
          simp [hhd']
        simp only [this, ↓reduceIte]
        exact Nat.succ_pos _
      · have hsR : cfg.BiTape.right.head.isSome = true := by
          rcases hlist : cfg.BiTape.right.toList with _ | ⟨hd, _⟩
          · exact (hr hlist).elim
          · have hhdR : cfg.BiTape.right.head = hd := by simp [StackTape.head, hlist]
            have hsxd : hd.isSome := hE.2.1 hd (by simp [hlist])
            simp [hhdR, hsxd]
        have : (BiTape.moveRight (cfg.BiTape.write none)).head.isSome = true := by
          change cfg.BiTape.right.head.isSome = true
          exact hsR
        simp only [this, ↓reduceIte]
        have hlen := length_tail_succ cfg.BiTape.right hr
        change cfg.BiTape.right.tail.length + 1 < cfg.BiTape.right.length + 1
        omega
    simp only [hs, ↓reduceIte]
    exact ⟨cfg', hstep, hrel, hst', hE', hlt⟩
  · have hnone : cfg.BiTape.head = none := by
      cases hhd : cfg.BiTape.head with
      | none => rfl
      | some v =>
          have : cfg.BiTape.head.isSome = true := by simp [hhd]
          exact (hs this).elim
    obtain ⟨cfg', hstep0, hst', htape'⟩ :=
      toCslibOut_step_eraseR_none M b cfg.BiTape hnone
    have hstep : (toCslibOutTM M).step cfg = some cfg' := by
      rw [heq]; exact hstep0
    have hrel : RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 :=
      RelatesWithinSteps.single (r := (toCslibOutTM M).TransitionRelation) hstep
    have hr0 : cfg.BiTape.right = ∅ := hE.2.2 hnone
    have hH : HomeInv (M := M) b cfg'.BiTape := by
      rw [htape']
      refine ⟨?_, ?_⟩
      · -- new right = cons old.head old.right = cons none ∅ = ∅
        change StackTape.cons cfg.BiTape.head cfg.BiTape.right = ∅
        rw [hnone, hr0]
        exact stack_cons_none_nil
      · have hbt := bitLeft_head_tail (M := M) hE.1
        rcases hbt with ⟨hhdL, htl⟩ | ⟨hhdL, htl⟩
        · exact Or.inl ⟨hhdL, htl⟩
        · exact Or.inr ⟨hhdL, htl⟩
    have hs' : cfg.BiTape.head.isSome = false := by simp [hnone]
    simp only [hs', ↓reduceIte]
    exact ⟨cfg', hstep, hrel, hst', hH⟩


theorem eraseR_reaches_home (M : TuringMachine σ) (b : Bool)
    (cfg : (toCslibOutTM M).Cfg)
    (hst : cfg.state = some (OutQ.eraseR b))
    (hE : EraseInv (M := M) b cfg.BiTape) :
    ∃ cfg', RelatesWithinSteps (toCslibOutTM M).TransitionRelation
        cfg cfg' (eraseDist (β := M.Γ ⊕ Bool) cfg.BiTape + 1) ∧
      cfg'.state = some (.home b) ∧
      HomeInv (M := M) b cfg'.BiTape := by
  suffices ∀ n (cfg : (toCslibOutTM M).Cfg),
      n = eraseDist (β := M.Γ ⊕ Bool) cfg.BiTape →
      cfg.state = some (OutQ.eraseR b) →
      EraseInv (M := M) b cfg.BiTape →
      ∃ cfg', RelatesWithinSteps (toCslibOutTM M).TransitionRelation
          cfg cfg' (n + 1) ∧
        cfg'.state = some (.home b) ∧
        HomeInv (M := M) b cfg'.BiTape by
    exact this (eraseDist (β := M.Γ ⊕ Bool) cfg.BiTape) cfg rfl hst hE
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro cfg hn hst hE
    have hdesc := eraseR_step M b cfg hst hE
    by_cases hs : cfg.BiTape.head.isSome = true
    · simp only [hs, ↓reduceIte] at hdesc
      rcases hdesc with ⟨cfg1, _hstep, hrel, hst1, hE1, hlt⟩
      have hltn : eraseDist (β := M.Γ ⊕ Bool) cfg1.BiTape < n := by
        rw [hn]; exact hlt
      obtain ⟨cfg2, hrel2, hst2, hH2⟩ :=
        ih (eraseDist (β := M.Γ ⊕ Bool) cfg1.BiTape) hltn cfg1 rfl hst1 hE1
      refine ⟨cfg2, ?_, hst2, hH2⟩
      have hsum : RelatesWithinSteps (toCslibOutTM M).TransitionRelation
          cfg cfg2 (1 + (eraseDist (β := M.Γ ⊕ Bool) cfg1.BiTape + 1)) :=
        RelatesWithinSteps.trans hrel hrel2
      exact RelatesWithinSteps.mono
        (by omega : 1 + (eraseDist (β := M.Γ ⊕ Bool) cfg1.BiTape + 1) ≤ n + 1) hsum
    · have hs' : cfg.BiTape.head.isSome = false := by
        cases hhd : cfg.BiTape.head with
        | none => simp [hhd]
        | some v =>
            have : cfg.BiTape.head.isSome = true := by simp [hhd]
            exact (hs this).elim
      simp only [hs', ↓reduceIte] at hdesc
      rcases hdesc with ⟨cfg1, _hstep, hrel, hst1, hH1⟩
      have hn0 : n = 0 := by
        subst hn
        unfold eraseDist
        simp [hs']
      refine ⟨cfg1, ?_, hst1, hH1⟩
      rw [hn0]
      exact hrel

theorem home_step (M : TuringMachine σ) (b : Bool)
    (cfg : (toCslibOutTM M).Cfg)
    (hst : cfg.state = some (OutQ.home b))
    (hH : HomeInv (M := M) b cfg.BiTape) :
    if cfg.BiTape.head = some (.inr b) then
      (toCslibOutTM M).step cfg =
        some (SingleTapeTM.haltCfg (toCslibOutTM M) [Sum.inr b])
    else
      ∃ cfg', (toCslibOutTM M).step cfg = some cfg' ∧
        RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 ∧
        cfg'.state = some (.home b) ∧
        HomeInv (M := M) b cfg'.BiTape ∧
        homeDist (M := M) b cfg'.BiTape < homeDist (M := M) b cfg.BiTape := by
  have heq := cfg_eq_home hst
  by_cases hb : cfg.BiTape.head = some (.inr b)
  · have hstep0 := toCslibOut_step_home_inr M b b cfg.BiTape hb
    have ht : cfg.BiTape = BiTape.mk₁ [Sum.inr b] := by
      rcases hH with ⟨hr, hcases⟩
      rcases hcases with ⟨_, hl⟩ | ⟨hnone, _⟩
      · exact biTape_eq_mk₁_singleton hb hl hr
      · rw [hnone] at hb; cases hb
    simp only [hb, ↓reduceIte]
    rw [heq, hstep0, ht, SingleTapeTM.haltCfg]
  · have hnone : cfg.BiTape.head = none := by
      rcases hH with ⟨_, hcases⟩
      rcases hcases with ⟨hbit, _⟩ | ⟨hn, _⟩
      · exact (hb hbit).elim
      · exact hn
    have hnot : ¬ ∃ b', cfg.BiTape.head = some (.inr b') := by
      intro ⟨b', hb'⟩
      rw [hnone] at hb'
      cases hb'
    obtain ⟨cfg', hstep0, hst', htape'⟩ :=
      toCslibOut_step_home_else M b cfg.BiTape hnot
    have hstep : (toCslibOutTM M).step cfg = some cfg' := by
      rw [heq]; exact hstep0
    have hrel : RelatesWithinSteps (toCslibOutTM M).TransitionRelation cfg cfg' 1 :=
      RelatesWithinSteps.single (r := (toCslibOutTM M).TransitionRelation) hstep
    have hH' : HomeInv (M := M) b cfg'.BiTape := by
      rw [htape']
      rcases hH with ⟨hr, hcases⟩
      rcases hcases with ⟨hbit, _⟩ | ⟨_, hbitL⟩
      · exact (hb hbit).elim
      · refine ⟨?_, ?_⟩
        · change StackTape.cons cfg.BiTape.head cfg.BiTape.right = ∅
          rw [hnone, hr]
          exact stack_cons_none_nil
        · have hbt := bitLeft_head_tail (M := M) hbitL
          rcases hbt with ⟨hhdL, htl⟩ | ⟨hhdL, htl⟩
          · exact Or.inl ⟨hhdL, htl⟩
          · exact Or.inr ⟨hhdL, htl⟩
    have hlt : homeDist (M := M) b cfg'.BiTape < homeDist (M := M) b cfg.BiTape := by
      rw [htape']
      unfold homeDist
      simp only [hb, ↓reduceIte]
      -- old head is none, so homeDist old = left.length + 1
      have hold : cfg.BiTape.head = some (.inr b) ↔ False := by
        simp [hnone]
      -- after moveLeft
      rcases hH with ⟨hr, hcases⟩
      rcases hcases with ⟨hbit, _⟩ | ⟨_, hbitL⟩
      · exact (hb hbit).elim
      · have hne := bitLeft_ne_nil (M := M) hbitL
        have hbt := bitLeft_head_tail (M := M) hbitL
        rcases hbt with ⟨hhdL, htl⟩ | ⟨hhdL, htl⟩
        · -- land on the bit: new head = inr, new left = ∅, dist = 1
          -- old dist = left.length + 1 ≥ 1+1 = 2
          have : (BiTape.moveLeft cfg.BiTape).head = some (.inr b) := hhdL
          simp only [this, ↓reduceIte]
          have : cfg.BiTape.left.length ≥ 1 := by
            have : cfg.BiTape.left.toList.length ≥ 1 := by
              cases hlist : cfg.BiTape.left.toList with
              | nil => exact (hne hlist).elim
              | cons _ _ => simp
            exact this
          omega
        · have hne' : ¬ (BiTape.moveLeft cfg.BiTape).head = some (.inr b) := by
            change ¬ cfg.BiTape.left.head = some (.inr b)
            rw [hhdL]
            intro h
            cases h
          simp only [hne', ↓reduceIte]
          have hlen := length_tail_succ cfg.BiTape.left hne
          change cfg.BiTape.left.tail.length + 1 < cfg.BiTape.left.length + 1
          omega
    simp only [hb, ↓reduceIte]
    exact ⟨cfg', hstep, hrel, hst', hH', hlt⟩

theorem home_reaches_halt (M : TuringMachine σ) (b : Bool)
    (cfg : (toCslibOutTM M).Cfg)
    (hst : cfg.state = some (OutQ.home b))
    (hH : HomeInv (M := M) b cfg.BiTape) :
    RelatesWithinSteps (toCslibOutTM M).TransitionRelation
      cfg (SingleTapeTM.haltCfg (toCslibOutTM M) [Sum.inr b])
      (homeDist (M := M) b cfg.BiTape) := by
  suffices ∀ n (cfg : (toCslibOutTM M).Cfg),
      n = homeDist (M := M) b cfg.BiTape →
      cfg.state = some (OutQ.home b) →
      HomeInv (M := M) b cfg.BiTape →
      RelatesWithinSteps (toCslibOutTM M).TransitionRelation
        cfg (SingleTapeTM.haltCfg (toCslibOutTM M) [Sum.inr b]) n by
    exact this (homeDist (M := M) b cfg.BiTape) cfg rfl hst hH
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro cfg hn hst hH
    have hdesc := home_step M b cfg hst hH
    by_cases hb : cfg.BiTape.head = some (.inr b)
    · simp only [hb, ↓reduceIte] at hdesc
      have hn1 : n = 1 := by
        subst hn
        unfold homeDist
        simp [hb]
      rw [hn1]
      exact RelatesWithinSteps.single (r := (toCslibOutTM M).TransitionRelation) hdesc
    · simp only [hb, ↓reduceIte] at hdesc
      rcases hdesc with ⟨cfg1, _hstep, hrel, hst1, hH1, hlt⟩
      have hltn : homeDist (M := M) b cfg1.BiTape < n := by
        rw [hn]; exact hlt
      have ih' := ih (homeDist (M := M) b cfg1.BiTape) hltn cfg1 rfl hst1 hH1
      have hsum : RelatesWithinSteps (toCslibOutTM M).TransitionRelation
          cfg (SingleTapeTM.haltCfg (toCslibOutTM M) [Sum.inr b])
          (1 + homeDist (M := M) b cfg1.BiTape) :=
        RelatesWithinSteps.trans hrel ih'
      exact RelatesWithinSteps.mono
        (by omega : 1 + homeDist (M := M) b cfg1.BiTape ≤ n) hsum


theorem spaceUsed_le_of_relates {M : TuringMachine σ}
    {c c' : (toCslibOutTM M).Cfg} {m : ℕ}
    (h : RelatesWithinSteps (toCslibOutTM M).TransitionRelation c c' m) :
    c'.BiTape.spaceUsed ≤ c.BiTape.spaceUsed + m :=
  RelatesWithinSteps.apply_le_apply_add h
    (fun cfg : (toCslibOutTM M).Cfg => cfg.BiTape.spaceUsed)
    (fun a b hab => by
      have := SingleTapeTM.Cfg.spaceUsed_step a b hab
      simpa [SingleTapeTM.Cfg.spaceUsed] using this)

/-- Postamble bound from a `seekL` configuration, in terms of its tape. -/
def postBound {β : Type} [DecidableEq β] (t : BiTape β) : ℕ :=
  4 * (t.spaceUsed + distLeft (β := β) t + 3) + 8

theorem distLeft_le_spaceUsed {β : Type} [DecidableEq β] (t : BiTape β) :
    distLeft (β := β) t ≤ t.spaceUsed := by
  unfold distLeft BiTape.spaceUsed
  split <;> omega

theorem postamble_to_halt (M : TuringMachine σ) (b : Bool)
    (cfg : (toCslibOutTM M).Cfg)
    (hst : cfg.state = some (OutQ.seekL b))
    (hinv : SeekInv (M := M) cfg.BiTape) :
    RelatesWithinSteps (toCslibOutTM M).TransitionRelation
      cfg (SingleTapeTM.haltCfg (toCslibOutTM M) [Sum.inr b])
      (postBound (β := M.Γ ⊕ Bool) cfg.BiTape) := by
  obtain ⟨cfgP, hseek, hstP, hinvP, hlP, hnilP⟩ :=
    seekL_reaches_plant M b cfg hst hinv
  have hspP : cfgP.BiTape.spaceUsed ≤
      cfg.BiTape.spaceUsed + (distLeft (β := M.Γ ⊕ Bool) cfg.BiTape + 1) :=
    spaceUsed_le_of_relates hseek
  by_cases hhd : cfgP.BiTape.head = none
  · have hnil : cfgP.BiTape = ∅ := hnilP hhd
    have hhalt := plant_none_halt M b cfgP hstP hnil
    have hone : RelatesWithinSteps (toCslibOutTM M).TransitionRelation
        cfgP (SingleTapeTM.haltCfg (toCslibOutTM M) [Sum.inr b]) 1 :=
      RelatesWithinSteps.single (r := (toCslibOutTM M).TransitionRelation) hhalt
    have hsum := RelatesWithinSteps.trans hseek hone
    exact RelatesWithinSteps.mono (by
      unfold postBound
      omega) hsum
  · have hsome : ∃ v, cfgP.BiTape.head = some v := by
      cases h : cfgP.BiTape.head with
      | none => exact (hhd h).elim
      | some v => exact ⟨v, rfl⟩
    rcases hsome with ⟨v, hv⟩
    have hrp : ∀ x ∈ cfgP.BiTape.right.toList, x.isSome := hinvP.1.1.2
    obtain ⟨cfgE, _hstepE, hplant, hstE, hEE, hdistE⟩ :=
      plant_some_to_erase M b cfgP hstP hlP v hv hrp
    obtain ⟨cfgH, herase, hstH, hHH⟩ :=
      eraseR_reaches_home M b cfgE hstE hEE
    have hhome := home_reaches_halt M b cfgH hstH hHH
    have hsum1 := RelatesWithinSteps.trans hseek hplant
    have hsum2 := RelatesWithinSteps.trans hsum1 herase
    have hsum3 := RelatesWithinSteps.trans hsum2 hhome
    -- bound: (dL+1) + 1 + (eraseDist+1) + homeDist
    have hspE : cfgE.BiTape.spaceUsed ≤ cfgP.BiTape.spaceUsed + 1 :=
      spaceUsed_le_of_relates hplant
    have hspH : cfgH.BiTape.spaceUsed ≤
        cfgE.BiTape.spaceUsed + (eraseDist (β := M.Γ ⊕ Bool) cfgE.BiTape + 1) :=
      spaceUsed_le_of_relates herase
    have heraseD : eraseDist (β := M.Γ ⊕ Bool) cfgE.BiTape ≤
        cfgP.BiTape.right.length := hdistE
    have hrightP : cfgP.BiTape.right.length ≤ cfgP.BiTape.spaceUsed := by
      unfold BiTape.spaceUsed
      omega
    have hhomeD : homeDist (M := M) b cfgH.BiTape ≤ cfgH.BiTape.spaceUsed + 1 := by
      unfold homeDist BiTape.spaceUsed
      split <;> omega
    have : distLeft (β := M.Γ ⊕ Bool) cfg.BiTape + 1 + 1 +
        (eraseDist (β := M.Γ ⊕ Bool) cfgE.BiTape + 1) +
        homeDist (M := M) b cfgH.BiTape ≤
          postBound (β := M.Γ ⊕ Bool) cfg.BiTape := by
      unfold postBound
      omega
    exact RelatesWithinSteps.mono this hsum3

theorem startOutCfg_spaceUsed (M : TuringMachine σ) (w : List σ) :
    (startOutCfg M w).BiTape.spaceUsed = max 1 w.length := by
  rw [startOutCfg_tape, BiTape.spaceUsed_mk₁, encodeInput, List.length_map]

theorem firstHalt_t_eq_zero_of_q0 (M : TuringMachine σ) (w : List σ) (t : ℕ)
    (h0 : M.IsHaltingState M.q0)
    (hle : ∀ k < t, ¬ (run M w k).IsHalting) : t = 0 := by
  have hhalt0 : (run M w 0).IsHalting := by
    simpa [run, Config.IsHalting, init_state] using h0
  cases t with
  | zero => rfl
  | succ t =>
      exact (hle 0 (Nat.succ_pos _)).elim hhalt0

/-- Official `OutputsWithinTime`: after the first official halt at time `t`,
the wrapper produces the single accept/reject bit within `outBound`. -/
theorem toCslibOut_outputsWithinTime (M : TuringMachine σ) (w : List σ)
    (t : ℕ) (ht : (run M w t).IsHalting)
    (hle : ∀ k < t, ¬ (run M w k).IsHalting) :
    (toCslibOutTM M).OutputsWithinTime
      (encodeInput M w)
      [Sum.inr (outBit M (run M w t).state)]
      (outBound t w.length) := by
  have hpost : PostReady (run M w t) (iterOut M w t) ∧
      RelatesWithinSteps (toCslibOutTM M).TransitionRelation
        (startOutCfg M w) (iterOut M w t) t := by
    by_cases h0 : M.IsHaltingState M.q0
    · have ht0 := firstHalt_t_eq_zero_of_q0 M w t h0 hle
      subst ht0
      refine ⟨postReady_init_of_halt M w h0, ?_⟩
      simpa [iterOut_zero] using
        (RelatesWithinSteps.refl (startOutCfg M w) :
          RelatesWithinSteps (toCslibOutTM M).TransitionRelation
            (startOutCfg M w) (startOutCfg M w) 0)
    · exact work_to_postReady M w h0 t ht hle
  rcases hpost with ⟨hPR, hwork⟩
  have hst : (iterOut M w t).state =
      some (.seekL (outBit M (run M w t).state)) := hPR.2.1
  have hinv := seekInv_of_postReady (M := M) hPR
  have hpostamble :=
    postamble_to_halt M (outBit M (run M w t).state) (iterOut M w t) hst hinv
  have hsum := RelatesWithinSteps.trans hwork hpostamble
  have hspace : (iterOut M w t).BiTape.spaceUsed ≤ max 1 w.length + t := by
    have := spaceUsed_le_of_relates hwork
    simpa [startOutCfg_spaceUsed] using this
  have hleB : t + postBound (β := M.Γ ⊕ Bool) (iterOut M w t).BiTape ≤
      outBound t w.length := by
    have hdL := distLeft_le_spaceUsed (β := M.Γ ⊕ Bool) (iterOut M w t).BiTape
    have hs : (iterOut M w t).BiTape.spaceUsed ≤ t + w.length + 1 := by
      have : max 1 w.length + t ≤ t + w.length + 1 := by
        cases w.length <;> omega
      exact Nat.le_trans hspace this
    unfold postBound outBound
    omega
  have : (toCslibOutTM M).OutputsWithinTime
      (encodeInput M w)
      [Sum.inr (outBit M (run M w t).state)]
      (t + postBound (β := M.Γ ⊕ Bool) (iterOut M w t).BiTape) := by
    simpa [SingleTapeTM.OutputsWithinTime, startOutCfg] using hsum
  exact RelatesWithinSteps.mono hleB this

theorem toCslibOut_outputsWithinTime_accept (M : TuringMachine σ) (w : List σ)
    (t : ℕ) (ht : (run M w t).state = M.qaccept)
    (hle : ∀ k < t, ¬ (run M w k).IsHalting) :
    (toCslibOutTM M).OutputsWithinTime
      (encodeInput M w) [Sum.inr true] (outBound t w.length) := by
  have hhalt : (run M w t).IsHalting :=
    Or.inl ht
  have hbit : outBit M (run M w t).state = true := by
    simp [outBit, ht]
  simpa [hbit] using toCslibOut_outputsWithinTime M w t hhalt hle

theorem toCslibOut_outputsWithinTime_reject (M : TuringMachine σ) (w : List σ)
    (t : ℕ) (ht : (run M w t).state = M.qreject)
    (hle : ∀ k < t, ¬ (run M w k).IsHalting) :
    (toCslibOutTM M).OutputsWithinTime
      (encodeInput M w) [Sum.inr false] (outBound t w.length) := by
  have hhalt : (run M w t).IsHalting :=
    Or.inr ht
  have hbit : outBit M (run M w t).state = false := by
    simp [outBit, ht]
    exact Ne.symm M.accept_ne_reject
  simpa [hbit] using toCslibOut_outputsWithinTime M w t hhalt hle

end Env
