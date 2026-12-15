/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
import PCNP.PsubsetNPSim
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Cook machines and cslib `SingleTapeTM`

This file begins the official-model correspondence (Milestone B).

cslib's `SingleTapeTM` is not Cook's machine: it may stay instead of
moving, it has a single halt (`none`) rather than `q_accept`/`q_reject`,
and it is packaged as a function computer (`Outputs` / `haltCfg`), not a
language acceptor. The translations below are therefore not typal
equalities. They are simulations, with the mismatches named rather than
papered over.

The Cook → cslib direction is a step-accurate simulation on the integer
tape. Written Cook cells, including explicit blanks, are stored as
`some`; `none` is reserved for cells off the written region. Acceptance
is recovered from the simulated Cook state at the first cslib halt.
Official cslib `Outputs` / `PolyTimeComputable` (the head parked on
`mk₁ [bit]`) needs a postamble that is not proved in this file.

The cslib → Cook direction is a stay-simulation: an official always-move
machine whose states are `work` / `undo` / `accept` / `reject`. A cslib
move is one Cook step; a stay is a write-and-right followed by a restore-
and-left; a cslib halt is one Cook step into `q_accept` (the head may
move on that last step, so the halted tapes are not claimed to agree).
Acceptance of the Cook machine is therefore “the cslib machine eventually
halts”, not a recovered accept/reject bit. Official cslib `Outputs` is
not proved in this direction either.
-/

namespace Env

open Cslib.Turing

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-! ### Directions -/

/-- Cook's `{-1, 1}` as Mathlib/cslib `Turing.Dir`. -/
def toCslibDir : Dir → Turing.Dir
  | .left => .left
  | .right => .right

def ofCslibDir : Turing.Dir → Dir
  | .left => .left
  | .right => .right

theorem ofCslibDir_toCslibDir (d : Dir) : ofCslibDir (toCslibDir d) = d := by
  cases d <;> rfl

theorem toCslibDir_ofCslibDir (d : Turing.Dir) : toCslibDir (ofCslibDir d) = d := by
  cases d <;> rfl

/-! ### Integer view of a `BiTape` -/

/-- Cell `i` of a cslib tape: `i = 0` is the head, negative offsets read
`left`, and off the written region is `none`. -/
def biTapeAt {α : Type*} (t : BiTape α) (i : ℤ) : Option α :=
  if i = 0 then t.head
  else if 0 < i then t.right.toList.getD (i.toNat - 1) none
  else t.left.toList.getD (-i - 1).toNat none

theorem biTapeAt_zero {α : Type*} (t : BiTape α) : biTapeAt t 0 = t.head := by
  simp [biTapeAt]

theorem mapSome_toList {α : Type*} (l : List α) :
    (StackTape.mapSome l).toList = l.map some :=
  rfl

theorem stack_head_eq_getD {α : Type*} (s : StackTape α) :
    s.head = s.toList.getD 0 none := by
  cases s with
  | mk l hl =>
      unfold StackTape.head
      cases l <;> simp [List.getD]

theorem stack_tail_toList {α : Type*} (s : StackTape α) :
    s.tail.toList = s.toList.tail := by
  cases s with
  | mk l hl =>
      unfold StackTape.tail
      cases l <;> simp [StackTape.nil_toList]

theorem cons_some_toList' {α : Type*} (a : α) (s : StackTape α) :
    (StackTape.cons (some a) s).toList = some a :: s.toList :=
  StackTape.cons_some_toList a s

/-- For every positive index, `cons` just shifts `getD` onto the tail. -/
theorem cons_toList_getD_succ {α : Type*} (o : Option α) (s : StackTape α)
    (k : ℕ) (d : Option α) (hk : 1 ≤ k) :
    (StackTape.cons o s).toList.getD k d = s.toList.getD (k - 1) d := by
  have hk' : k = (k - 1) + 1 := by omega
  rw [hk']
  cases o with
  | none =>
      cases s with
      | mk l hl =>
          cases l with
          | nil =>
              simp [StackTape.cons]
          | cons x xs =>
              simp [StackTape.cons]
  | some a =>
      rw [cons_some_toList']
      simp

theorem biTapeAt_write {α : Type*} (t : BiTape α) (s : Option α) (i : ℤ) :
    biTapeAt (t.write s) i = if i = 0 then s else biTapeAt t i := by
  unfold biTapeAt BiTape.write
  by_cases h0 : i = 0
  · simp [h0]
  · simp [h0]

theorem toNat_add_one_of_pos {i : ℤ} (h : 0 < i) :
    (i + 1).toNat = i.toNat + 1 := by
  have : 0 ≤ i := le_of_lt h
  have : 0 ≤ i + 1 := by omega
  omega

theorem biTapeAt_pos {α : Type*} (t : BiTape α) {i : ℤ} (h : 0 < i) :
    biTapeAt t i = t.right.toList.getD (i.toNat - 1) none := by
  have hne : i ≠ 0 := ne_of_gt h
  unfold biTapeAt
  simp [hne, h]

theorem biTapeAt_neg {α : Type*} (t : BiTape α) {i : ℤ} (h : i < 0) :
    biTapeAt t i = t.left.toList.getD (-i - 1).toNat none := by
  have hne : i ≠ 0 := ne_of_lt h
  have hnpos : ¬ 0 < i := not_lt.mpr (le_of_lt h)
  unfold biTapeAt
  simp [hne, hnpos]

theorem getD_tail' {α : Type*} (l : List α) (n : ℕ) (d : α) :
    l.tail.getD n d = l.getD (n + 1) d := by
  cases l <;> simp [List.getD]


theorem int_toNat_ge_one {i : ℤ} (h : (1 : ℤ) ≤ i) : 1 ≤ i.toNat := by
  have : i.toNat ≠ 0 := by
    intro hz
    have : i ≤ 0 := Int.toNat_eq_zero.mp hz
    omega
  omega

theorem biTapeAt_moveRight {α : Type*} (t : BiTape α) (i : ℤ) :
    biTapeAt (BiTape.moveRight t) i = biTapeAt t (i + 1) := by
  by_cases hp : 0 < i
  · have hp1 : 0 < i + 1 := by omega
    rw [biTapeAt_pos (t := BiTape.moveRight t) hp, biTapeAt_pos t hp1]
    change t.right.tail.toList.getD (i.toNat - 1) none =
      t.right.toList.getD ((i + 1).toNat - 1) none
    rw [stack_tail_toList, toNat_add_one_of_pos hp, getD_tail']
    congr 1
    omega
  · have hle : i ≤ 0 := le_of_not_gt hp
    by_cases hz : i = 0
    · subst hz
      rw [biTapeAt_zero, show (0 + 1 : ℤ) = 1 by omega,
        biTapeAt_pos t (by omega : (0 : ℤ) < 1)]
      change t.right.head = t.right.toList.getD ((1 : ℤ).toNat - 1) none
      have : (1 : ℤ).toNat - 1 = 0 := by simp
      rw [this, stack_head_eq_getD]
    · have hi : i < 0 := lt_of_le_of_ne hle hz
      by_cases h1 : i + 1 = 0
      · have : i = -1 := by omega
        subst this
        rw [show (-1 + 1 : ℤ) = 0 by omega, biTapeAt_zero,
          biTapeAt_neg (t := BiTape.moveRight t) (by omega)]
        change (StackTape.cons t.head t.left).toList.getD (-(-1) - 1).toNat none = t.head
        have : (-(-1) - 1).toNat = 0 := by omega
        rw [this, ← stack_head_eq_getD, StackTape.head_cons]
      · have hneg : i + 1 < 0 := by omega
        rw [biTapeAt_neg (t := BiTape.moveRight t) hi, biTapeAt_neg t hneg]
        change (StackTape.cons t.head t.left).toList.getD (-i - 1).toNat none =
          t.left.toList.getD (-(i + 1) - 1).toNat none
        have hk : 1 ≤ (-i - 1).toNat := int_toNat_ge_one (by omega)
        have hidx : (-i - 1).toNat - 1 = (-(i + 1) - 1).toNat := by omega
        rw [cons_toList_getD_succ t.head t.left _ none hk, hidx]

theorem biTapeAt_moveLeft {α : Type*} (t : BiTape α) (i : ℤ) :
    biTapeAt (BiTape.moveLeft t) i = biTapeAt t (i - 1) := by
  by_cases hn : i < 0
  · have hn1 : i - 1 < 0 := by omega
    rw [biTapeAt_neg (t := BiTape.moveLeft t) hn, biTapeAt_neg t hn1]
    change t.left.tail.toList.getD (-i - 1).toNat none =
      t.left.toList.getD (-(i - 1) - 1).toNat none
    rw [stack_tail_toList]
    have hidx : (-(i - 1) - 1).toNat = (-i - 1).toNat + 1 := by omega
    rw [hidx, getD_tail']
  · have hge : 0 ≤ i := le_of_not_gt hn
    by_cases hz : i = 0
    · subst hz
      rw [biTapeAt_zero, show (0 - 1 : ℤ) = -1 by omega,
        biTapeAt_neg t (by omega : (-1 : ℤ) < 0)]
      change t.left.head = t.left.toList.getD (-(-1) - 1).toNat none
      have : (-(-1) - 1).toNat = 0 := by omega
      rw [this, stack_head_eq_getD]
    · have hp : 0 < i := lt_of_le_of_ne hge (Ne.symm hz)
      by_cases h1 : i = 1
      · subst h1
        rw [biTapeAt_pos (t := BiTape.moveLeft t) (by omega),
          show (1 - 1 : ℤ) = 0 by omega, biTapeAt_zero]
        change (StackTape.cons t.head t.right).toList.getD ((1 : ℤ).toNat - 1) none = t.head
        have : (1 : ℤ).toNat - 1 = 0 := by simp
        rw [this, ← stack_head_eq_getD, StackTape.head_cons]
      · have hp1 : 0 < i - 1 := by omega
        rw [biTapeAt_pos (t := BiTape.moveLeft t) hp, biTapeAt_pos t hp1]
        change (StackTape.cons t.head t.right).toList.getD (i.toNat - 1) none =
          t.right.toList.getD ((i - 1).toNat - 1) none
        have hge2 : 1 ≤ i.toNat - 1 := by
          have : 2 ≤ i.toNat := by
            have : 1 ≤ i.toNat := int_toNat_ge_one (by omega)
            have : i ≠ 1 := h1
            omega
          omega
        have hidx : (i.toNat - 1) - 1 = (i - 1).toNat - 1 := by omega
        rw [cons_toList_getD_succ t.head t.right _ none hge2, hidx]

theorem biTapeAt_write_move {α : Type*} (t : BiTape α) (s : Option α)
    (d : Turing.Dir) (i : ℤ) :
    biTapeAt ((t.write s).move d) i =
      match d with
      | .right => if i = -1 then s else biTapeAt t (i + 1)
      | .left => if i = 1 then s else biTapeAt t (i - 1) := by
  cases d with
  | right =>
      change biTapeAt (BiTape.moveRight (t.write s)) i =
        if i = -1 then s else biTapeAt t (i + 1)
      rw [biTapeAt_moveRight, biTapeAt_write]
      by_cases h : i + 1 = 0
      · have : i = -1 := by omega
        simp [this, h]
      · have : i ≠ -1 := by omega
        simp [this, h]
  | left =>
      change biTapeAt (BiTape.moveLeft (t.write s)) i =
        if i = 1 then s else biTapeAt t (i - 1)
      rw [biTapeAt_moveLeft, biTapeAt_write]
      by_cases h : i - 1 = 0
      · have : i = 1 := by omega
        simp [this, h]
      · have : i ≠ 1 := by omega
        simp [this, h]


/-! ### Cook → cslib simulation -/

/-- Decode a cslib cell as a Cook symbol: `none` is a blank off the
written region, and `some γ` is an explicitly written cell (including
an explicit Cook blank). -/
def decodeCell {M : TuringMachine σ} (s : Option M.Γ) : M.Γ :=
  s.getD M.blank

theorem decodeCell_some {M : TuringMachine σ} (γ : M.Γ) :
    decodeCell (M := M) (some γ) = γ :=
  rfl

theorem decodeCell_none {M : TuringMachine σ} :
    decodeCell (M := M) (none : Option M.Γ) = M.blank :=
  rfl

theorem decode_getD_map_some {M : TuringMachine σ} (l : List M.Γ) (n : ℕ) :
    decodeCell (M := M) ((l.map some).getD n none) = l.getD n M.blank := by
  by_cases h : n < l.length
  · have h' : n < (l.map some).length := by simpa
    rw [List.getD_eq_getElem (l := l.map some) (d := none) h',
      List.getD_eq_getElem (l := l) (d := M.blank) h]
    simp [decodeCell]
  · have : l.length ≤ n := Nat.not_lt.mp h
    have : (l.map some).length ≤ n := by simpa
    rw [List.getD_eq_default (l := l.map some) (d := none) this,
      List.getD_eq_default (l := l) (d := M.blank) (Nat.not_lt.mp h)]
    rfl

instance {M : TuringMachine σ} : Inhabited M.Γ := ⟨M.blank⟩

/-- The cslib machine that simulates `M` step-for-step, always moving,
and halts (in the cslib sense of `none`) exactly when `M` enters
`q_accept` or `q_reject`. The two Cook halt states are therefore not
distinguished by the cslib state alone; they are recovered from the
simulated Cook configuration at the halt time. -/
def toCslibTM (M : TuringMachine σ) : SingleTapeTM M.Γ where
  State := M.Q
  stateFintype := inferInstance
  q₀ := M.q0
  tr q cell :=
    if M.IsHaltingState q then
      ({ symbol := cell, movement := none }, none)
    else
      let q' := (M.δ q (decodeCell (M := M) cell)).1
      let s' := (M.δ q (decodeCell (M := M) cell)).2.1
      let d := (M.δ q (decodeCell (M := M) cell)).2.2
      ({ symbol := some s', movement := some (toCslibDir d) },
        if M.IsHaltingState q' then none else some q')

/-- Starting configuration of the simulator. If Cook's `q₀` is already a
halting state, cslib would otherwise spend a spurious first step, so we
start already halted. The tape is always `mk₁` of the embedded input. -/
def startCfg (M : TuringMachine σ) (w : List σ) : (toCslibTM M).Cfg :=
  if M.IsHaltingState M.q0 then
    ⟨none, (SingleTapeTM.initCfg (toCslibTM M) (w.map M.embed)).BiTape⟩
  else
    SingleTapeTM.initCfg (toCslibTM M) (w.map M.embed)

theorem startCfg_tape (M : TuringMachine σ) (w : List σ) :
    (startCfg M w).BiTape = BiTape.mk₁ (w.map M.embed) := by
  unfold startCfg SingleTapeTM.initCfg
  split_ifs <;> rfl

/-- Iterate the cslib `step`, staying put once the machine has halted. -/
def iterCfg {α : Type} [Inhabited α] [Fintype α] (tm : SingleTapeTM α)
    (c : tm.Cfg) : ℕ → tm.Cfg
  | 0 => c
  | n + 1 =>
      match tm.step (iterCfg tm c n) with
      | some c' => c'
      | none => iterCfg tm c n

def iterStart (M : TuringMachine σ) (w : List σ) : ℕ → (toCslibTM M).Cfg :=
  iterCfg (toCslibTM M) (startCfg M w)

/-- A Cook configuration and a cslib configuration describe the same
integer tape and the same halt/non-halt status. When the Cook machine
has not halted, the cslib state is `some` of the Cook state. -/
def RepresentsTM {M : TuringMachine σ}
    (c : Config M) (cfg : (toCslibTM M).Cfg) : Prop :=
  (cfg.state = none ↔ c.IsHalting) ∧
  (∀ q, cfg.state = some q → q = c.state) ∧
  ∀ i : ℤ, decodeCell (M := M) (biTapeAt cfg.BiTape i) = tapeAt c i

theorem representsTM_state_of_not_halting {M : TuringMachine σ}
    {c : Config M} {cfg : (toCslibTM M).Cfg}
    (h : RepresentsTM c cfg) (hnh : ¬ c.IsHalting) :
    cfg.state = some c.state := by
  rcases h with ⟨hiff, hst, _⟩
  have : cfg.state ≠ none := fun hs => hnh (hiff.mp hs)
  rcases hs : cfg.state with _ | q
  · exact (this hs).elim
  · exact congrArg some (hst q hs)

theorem decode_biTapeAt_mk₁ (M : TuringMachine σ) (l : List M.Γ) (i : ℤ) :
    decodeCell (M := M) (biTapeAt (BiTape.mk₁ l) i) =
      if 0 ≤ i then l.getD i.toNat M.blank else M.blank := by
  by_cases hpos : 0 ≤ i
  · rw [ite_eq_left hpos]
    by_cases hz : i = 0
    · subst hz
      rw [biTapeAt_zero]
      cases l with
      | nil =>
          simp [BiTape.mk₁, BiTape.nil, decodeCell]
      | cons a t =>
          simp [BiTape.mk₁, decodeCell]
    · have hp : 0 < i := lt_of_le_of_ne hpos (Ne.symm hz)
      rw [biTapeAt_pos _ hp]
      cases l with
      | nil =>
          simp [BiTape.mk₁, BiTape.nil, decodeCell]
      | cons a t =>
          simp only [BiTape.mk₁, mapSome_toList]
          have hidx : i.toNat = (i.toNat - 1) + 1 := by
            have : 1 ≤ i.toNat := int_toNat_ge_one (by omega)
            omega
          rw [show decodeCell (M := M) ((t.map some).getD (i.toNat - 1) none) =
              t.getD (i.toNat - 1) M.blank from decode_getD_map_some (M := M) t _,
            hidx]
          simp [List.getD]
  · have hneg : i < 0 := lt_of_not_ge hpos
    rw [ite_eq_right (not_le.mpr hneg), biTapeAt_neg _ hneg]
    cases l with
    | nil =>
        simp [BiTape.mk₁, BiTape.nil, decodeCell]
    | cons a t =>
        simp [BiTape.mk₁, decodeCell, StackTape.empty_eq_nil, StackTape.nil_toList]

theorem representsTM_init (M : TuringMachine σ) (w : List σ) :
    RepresentsTM (init M w) (startCfg M w) := by
  refine ⟨?_, ?_, ?_⟩
  · -- halt status
    unfold startCfg
    split_ifs with hq
    · constructor
      · intro _
        simpa [Config.IsHalting, init_state] using hq
      · intro _
        rfl
    · -- startCfg = SingleTapeTM.initCfg, state = some q0
      constructor
      · intro hs
        -- SingleTapeTM.initCfg.state = some q0, not none
        simp [SingleTapeTM.initCfg] at hs
      · intro hhalt
        have : (init M w).state = M.q0 := init_state M w
        have : M.IsHaltingState M.q0 := by
          simpa [Config.IsHalting, this] using hhalt
        exact (hq this).elim
  · intro q hq
    have hq' := hq
    unfold startCfg at hq'
    by_cases hhalt : M.IsHaltingState M.q0
    · simp [hhalt, startCfg] at hq
    · have : q = M.q0 := by
        simp [startCfg, hhalt, SingleTapeTM.initCfg, toCslibTM] at hq'
        exact Option.some.inj hq'.symm
      rw [this, init_state]
  · intro i
    rw [startCfg_tape, tapeAt_init]
    have := decode_biTapeAt_mk₁ M (w.map M.embed) i
    rw [this]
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
      rw [ite_eq_right (not_le.mpr hneg)]
      simp [hneg, hpos]


theorem toCslibTM_tr {M : TuringMachine σ} {q : M.Q} {cell : Option M.Γ}
    (hnh : ¬ M.IsHaltingState q) :
    (toCslibTM M).tr q cell =
      ({ symbol := some (M.δ q (decodeCell (M := M) cell)).2.1,
         movement := some (toCslibDir (M.δ q (decodeCell (M := M) cell)).2.2) },
        if M.IsHaltingState (M.δ q (decodeCell (M := M) cell)).1 then none
        else some (M.δ q (decodeCell (M := M) cell)).1) := by
  unfold toCslibTM
  simp [hnh]


theorem cslib_step_none {α : Type} [Inhabited α] [Fintype α]
    (tm : SingleTapeTM α) (t : BiTape α) :
    tm.step ⟨none, t⟩ = none :=
  rfl

theorem cslib_step_some {α : Type} [Inhabited α] [Fintype α]
    (tm : SingleTapeTM α) (q : tm.State) (t : BiTape α) :
    tm.step ⟨some q, t⟩ =
      some ⟨(tm.tr q t.head).2,
        (t.write (tm.tr q t.head).1.symbol).optionMove (tm.tr q t.head).1.movement⟩ :=
  rfl

theorem cfg_eq_of_state {M : TuringMachine σ} (cfg : (toCslibTM M).Cfg) {q : M.Q}
    (h : cfg.state = some q) : cfg = ⟨some q, cfg.BiTape⟩ := by
  cases cfg
  cases h
  rfl

theorem cfg_eq_of_state_none {M : TuringMachine σ} (cfg : (toCslibTM M).Cfg)
    (h : cfg.state = none) : cfg = ⟨none, cfg.BiTape⟩ := by
  cases cfg
  cases h
  rfl

theorem representsTM_step {M : TuringMachine σ}
    {c : Config M} {cfg : (toCslibTM M).Cfg}
    (h : RepresentsTM c cfg) (hnh : ¬ c.IsHalting) :
    ∃ cfg', (toCslibTM M).step cfg = some cfg' ∧
      RepresentsTM (step M c hnh) cfg' := by
  have hs : cfg.state = some c.state := representsTM_state_of_not_halting h hnh
  have hhead :
      decodeCell (M := M) cfg.BiTape.head = c.scanned := by
    have := h.2.2 0
    rwa [biTapeAt_zero, tapeAt_zero] at this
  have hnhq : ¬ M.IsHaltingState c.state := hnh
  set cell := cfg.BiTape.head
  set q' := (M.δ c.state (decodeCell (M := M) cell)).1
  set s' := (M.δ c.state (decodeCell (M := M) cell)).2.1
  set d := (M.δ c.state (decodeCell (M := M) cell)).2.2
  have hq' : q' = (M.δ c.state c.scanned).1 := by simp [q', hhead]
  have hs' : s' = (M.δ c.state c.scanned).2.1 := by simp [s', hhead]
  have hd  : d  = (M.δ c.state c.scanned).2.2 := by simp [d, hhead]
  let cfg' : (toCslibTM M).Cfg :=
    ⟨if M.IsHaltingState q' then none else some q',
      (cfg.BiTape.write (some s')).move (toCslibDir d)⟩
  have hstep : (toCslibTM M).step cfg = some cfg' := by
    cases cfg with
    | mk st tape =>
        have : st = some c.state := hs
        subst st
        unfold SingleTapeTM.step
        have htr := toCslibTM_tr (M := M) (q := c.state) (cell := tape.head) hnhq
        -- cell was cfg.BiTape.head, now tape.head
        simp [htr, BiTape.optionMove, cfg', q', s', d, cell]
        rfl
  refine ⟨cfg', hstep, ?_⟩
  have hcook : step M c hnh = applyDelta M c q' s' d := by
    rw [step_eq_applyDelta, hq', hs', hd]
  refine ⟨?_, ?_, ?_⟩
  · have hst : cfg'.state = none ↔ M.IsHaltingState q' := by
      dsimp [cfg']
      by_cases hqh : M.IsHaltingState q' <;> simp [hqh]
    have hcooks : (step M c hnh).IsHalting ↔ M.IsHaltingState q' := by
      rw [hcook, Config.IsHalting, applyDelta_state]
    exact hst.trans hcooks.symm
  · intro q hqst
    have hqh : ¬ M.IsHaltingState q' := by
      intro hh
      have : cfg'.state = none := by
        dsimp [cfg']; simp [hh]
      rw [this] at hqst
      cases hqst
    have hsq : cfg'.state = some q' := by
      simp [cfg', hqh]; rfl
    have : q = q' := Option.some.inj (hqst.symm.trans hsq)
    rw [this, hcook, applyDelta_state]
  · intro i
    have hcook' : tapeAt (step M c hnh) i = tapeAt (applyDelta M c q' s' d) i := by
      rw [hcook]
    rw [hcook']
    change decodeCell (M := M)
        (biTapeAt ((cfg.BiTape.write (some s')).move (toCslibDir d)) i) =
      tapeAt (applyDelta M c q' s' d) i
    rw [biTapeAt_write_move]
    cases d with
    | right =>
        simp [toCslibDir]
        rw [tapeAt_applyDelta_right]
        by_cases hi : i = -1
        · simp [hi, decodeCell]
        · simp [hi, h.2.2 (i + 1)]
    | left =>
        simp [toCslibDir]
        rw [tapeAt_applyDelta_left]
        by_cases hi : i = 1
        · simp [hi, decodeCell]
        · simp [hi, h.2.2 (i - 1)]

theorem iterCfg_succ {α : Type} [Inhabited α] [Fintype α]
    (tm : SingleTapeTM α) (c : tm.Cfg) (n : ℕ) :
    iterCfg tm c (n + 1) =
      match tm.step (iterCfg tm c n) with
      | some c' => c'
      | none => iterCfg tm c n :=
  rfl

theorem iterCfg_succ_none {α : Type} [Inhabited α] [Fintype α]
    (tm : SingleTapeTM α) (c : tm.Cfg) (n : ℕ)
    (h : tm.step (iterCfg tm c n) = none) :
    iterCfg tm c (n + 1) = iterCfg tm c n := by
  rw [iterCfg_succ, h]

theorem iterCfg_succ_some {α : Type} [Inhabited α] [Fintype α]
    (tm : SingleTapeTM α) (c c' : tm.Cfg) (n : ℕ)
    (h : tm.step (iterCfg tm c n) = some c') :
    iterCfg tm c (n + 1) = c' := by
  rw [iterCfg_succ, h]

theorem representsTM_run (M : TuringMachine σ) (w : List σ) :
    ∀ n, RepresentsTM (run M w n) (iterStart M w n) := by
  intro n
  induction n with
  | zero =>
      have h0 : run M w 0 = init M w := rfl
      have ht : iterStart M w 0 = startCfg M w := rfl
      rw [h0, ht]
      exact representsTM_init M w
  | succ n ih =>
      unfold iterStart at ih ⊢
      by_cases hhalt : (run M w n).IsHalting
      · have hs : (iterCfg (toCslibTM M) (startCfg M w) n).state = none :=
          (ih.1).mpr hhalt
        have hstep :
            (toCslibTM M).step (iterCfg (toCslibTM M) (startCfg M w) n) = none := by
          rw [cfg_eq_of_state_none _ hs, cslib_step_none]
        rw [iterCfg_succ_none _ _ _ hstep]
        have hrun : run M w (n + 1) = run M w n := by
          simp [run, hhalt]
        rw [hrun]
        exact ih
      · obtain ⟨cfg', hstep, hrep⟩ := representsTM_step ih hhalt
        rw [iterCfg_succ_some _ _ _ _ hstep]
        have hrun : run M w (n + 1) = step M (run M w n) hhalt :=
          run_succ_of_not_halting M w n hhalt
        rw [hrun]
        exact hrep

theorem accepts_iff_cslib_halt_accept (M : TuringMachine σ) (w : List σ) :
    Accepts M w ↔
      ∃ n, (iterStart M w n).state = none ∧
        (run M w n).state = M.qaccept := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_, hn⟩
    have hrep := representsTM_run M w n
    exact hrep.1.mpr (isHalting_of_accept M _ hn)
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩


/-! ### Time of the Cook → cslib simulation -/

theorem iterStart_halt_iff (M : TuringMachine σ) (w : List σ) (n : ℕ) :
    (iterStart M w n).state = none ↔ (run M w n).IsHalting :=
  (representsTM_run M w n).1

/-- Least `n` at which the cslib image of `M` has halted on `w`. -/
noncomputable def tCslib (M : TuringMachine σ) (w : List σ) : ENat :=
  sInf ((fun n : ℕ => (n : ENat)) '' {n : ℕ | (iterStart M w n).state = none})

theorem tCslib_eq_tM (M : TuringMachine σ) (w : List σ) :
    tCslib M w = tM M w := by
  unfold tCslib tM
  have : {n : ℕ | (iterStart M w n).state = none} =
      {n : ℕ | (run M w n).IsHalting} := by
    ext n
    exact iterStart_halt_iff M w n
  rw [this]

theorem tM_le_iff_cslib_halt (M : TuringMachine σ) (w : List σ) (n : ℕ) :
    tM M w ≤ n ↔ (iterStart M w n).state = none := by
  rw [tM_le_coe_iff, iterStart_halt_iff]

/-! ### cslib → Cook stay-simulation -/

variable {α : Type} [Inhabited α] [Fintype α] [DecidableEq α]

/-- States of `fromCslibTM`. `undo q` is the mid-stay restore that
returns to `work q`. -/
inductive FromQ (S : Type) where
  | work (q : S)
  | undo (q : S)
  | accept
  | reject
  deriving DecidableEq, Repr, Inhabited

def fromQEquiv (S : Type) : S ⊕ S ⊕ Bool ≃ FromQ S where
  toFun
    | .inl q => .work q
    | .inr (.inl q) => .undo q
    | .inr (.inr false) => .accept
    | .inr (.inr true) => .reject
  invFun
    | .work q => .inl q
    | .undo q => .inr (.inl q)
    | .accept => .inr (.inr false)
    | .reject => .inr (.inr true)
  left_inv := by
    intro x
    rcases x with q | q | b
    · rfl
    · rfl
    · cases b <;> rfl
  right_inv := by
    intro x
    cases x <;> rfl

instance {S : Type} [Fintype S] : Fintype (FromQ S) :=
  Fintype.ofEquiv (S ⊕ S ⊕ Bool) (fromQEquiv S)

/-- Transition of the stay-simulating Cook machine. A cslib stay is
encoded as write-and-right into `undo`, then restore-and-left. A cslib
halt goes to `accept` in one official step, always moving right. -/
def fromCslibδ (tm : SingleTapeTM α) (q : FromQ tm.State) (cell : Option α) :
    FromQ tm.State × Option α × Dir :=
  match q with
  | .work s =>
      let stmt := (tm.tr s cell).1
      let qn := (tm.tr s cell).2
      match qn, stmt.movement with
      | none, _ => (.accept, stmt.symbol, .right)
      | some s', some d => (.work s', stmt.symbol, ofCslibDir d)
      | some s', none => (.undo s', stmt.symbol, .right)
  | .undo s => (.work s, cell, .left)
  | .accept => (.accept, cell, .right)
  | .reject => (.reject, cell, .right)

/-- Official Cook machine simulating a cslib `SingleTapeTM`.

The input alphabet is the cslib symbol type; the tape alphabet is
`Option α` with blank `none`, matching cslib's cells. Requires
`DecidableEq` on the cslib state type so that the Cook state type
satisfies the official environment's `DecidableEq Q`. -/
def fromCslibTM (tm : SingleTapeTM α) [DecidableEq tm.State] :
    TuringMachine α where
  Γ := Option α
  Q := FromQ tm.State
  embed := Function.Embedding.some
  blank := none
  blank_not_input := fun s => Option.some_ne_none s
  q0 := .work tm.q₀
  qaccept := .accept
  qreject := .reject
  accept_ne_reject := by intro h; cases h
  δ := fromCslibδ tm

/-- Work-phase representation: the cslib configuration is still running
and the Cook configuration is in the matching `work` state, with
integer tapes agreeing (both use `none` as blank). -/
def RepresentsWork {tm : SingleTapeTM α} [DecidableEq tm.State]
    (cfg : tm.Cfg) (c : Config (fromCslibTM tm)) : Prop :=
  (∃ q, cfg.state = some q ∧ c.state = FromQ.work q) ∧
    ∀ i : ℤ, biTapeAt cfg.BiTape i = tapeAt c i

theorem getD_map_some {β : Type} (l : List β) (k : ℕ) :
    (l.map some).getD k (none : Option β) =
      if h : k < l.length then some (l[k]'h) else none := by
  by_cases h : k < l.length
  · have h' : k < (l.map some).length := by simpa [List.length_map]
    rw [dite_eq_left h, List.getD_eq_getElem (l := l.map some) (d := none) h',
      List.getElem_map]
  · have h2 : (l.map some).length ≤ k := by simpa [List.length_map] using Nat.not_lt.mp h
    rw [dite_eq_right h, List.getD_eq_default (l := l.map some) (d := none) h2]

theorem getD_map_some_eq_getElem? {β : Type} (l : List β) (k : ℕ) :
    (l.map some).getD k (none : Option β) = l[k]? := by
  by_cases h : k < l.length
  · have h' : k < (l.map some).length := by simpa [List.length_map]
    rw [List.getD_eq_getElem (l := l.map some) (d := none) h',
      List.getElem_map, List.getElem?_eq_getElem h]
  · have h2 : (l.map some).length ≤ k := by
      simpa [List.length_map] using Nat.not_lt.mp h
    rw [List.getD_eq_default (l := l.map some) (d := none) h2,
      List.getElem?_eq_none (Nat.not_lt.mp h)]

theorem biTapeAt_mk₁ {β : Type} (w : List β) (i : ℤ) :
    biTapeAt (BiTape.mk₁ w) i =
      if h : 0 ≤ i ∧ i.toNat < w.length then some (w[i.toNat]'h.2) else none := by
  by_cases hpos : 0 ≤ i
  · by_cases hz : i = 0
    · subst hz
      rw [biTapeAt_zero]
      cases w with
      | nil =>
          have hn : ¬ ((0 : ℤ) ≤ 0 ∧ (0 : ℤ).toNat < ([] : List β).length) := by
            intro h; exact (Nat.not_lt_zero _) h.2
          rw [dite_eq_right hn]
          rfl
      | cons a t =>
          have hp : (0 : ℤ) ≤ 0 ∧ (0 : ℤ).toNat < (a :: t).length :=
            ⟨le_rfl, Nat.zero_lt_succ _⟩
          rw [dite_eq_left hp]
          rfl
    · have hp : 0 < i := lt_of_le_of_ne hpos (Ne.symm hz)
      rw [biTapeAt_pos _ hp]
      cases w with
      | nil =>
          have hn : ¬ (0 ≤ i ∧ i.toNat < ([] : List β).length) := by
            intro h; exact (Nat.not_lt_zero _) h.2
          rw [dite_eq_right hn]
          change (BiTape.nil).right.toList.getD (i.toNat - 1) none = none
          simp [BiTape.nil, StackTape.empty_eq_nil, StackTape.nil_toList]
      | cons a t =>
          change (StackTape.mapSome t).toList.getD (i.toNat - 1) none =
            if h : 0 ≤ i ∧ i.toNat < (a :: t).length then some ((a :: t)[i.toNat]'h.2)
            else none
          rw [mapSome_toList]
          have hk : 1 ≤ i.toNat := int_toNat_ge_one (by omega)
          have hidx : i.toNat = (i.toNat - 1) + 1 := by omega
          have hleft :
              (t.map some).getD (i.toNat - 1) none = (a :: t)[i.toNat]? := by
            rw [getD_map_some_eq_getElem?, hidx]
            rfl
          have hright :
              (if h : 0 ≤ i ∧ i.toNat < (a :: t).length then
                some ((a :: t)[i.toNat]'h.2) else none) =
                (a :: t)[i.toNat]? := by
            by_cases hi : i.toNat < (a :: t).length
            · rw [dif_pos ⟨hpos, hi⟩, List.getElem?_eq_getElem hi]
            · rw [dif_neg (fun h => hi h.2),
                List.getElem?_eq_none (Nat.not_lt.mp hi)]
          rw [hleft, hright]
  · have hneg : i < 0 := lt_of_not_ge hpos
    have hn : ¬ (0 ≤ i ∧ i.toNat < w.length) := fun h => (not_le.mpr hneg) h.1
    rw [dite_eq_right hn, biTapeAt_neg _ hneg]
    cases w with
    | nil =>
        change (BiTape.nil).left.toList.getD (-i - 1).toNat none = none
        simp [BiTape.nil, StackTape.empty_eq_nil, StackTape.nil_toList]
    | cons _a _t =>
        change (∅ : StackTape β).toList.getD (-i - 1).toNat none = none
        simp [StackTape.empty_eq_nil, StackTape.nil_toList]

theorem representsWork_init (tm : SingleTapeTM α) [DecidableEq tm.State]
    (w : List α) :
    RepresentsWork (SingleTapeTM.initCfg tm w) (init (fromCslibTM tm) w) := by
  refine ⟨?_, ?_⟩
  · refine ⟨tm.q₀, ?_, ?_⟩
    · rfl
    · rw [init_state]; rfl
  · intro i
    change biTapeAt (BiTape.mk₁ w) i = tapeAt (init (fromCslibTM tm) w) i
    rw [biTapeAt_mk₁, tapeAt_init]
    by_cases hcond : 0 ≤ i ∧ i.toNat < w.length
    · rw [dite_eq_left hcond, dite_eq_left hcond]
      rfl
    · rw [dite_eq_right hcond, dite_eq_right hcond]
      rfl


theorem fromCslib_work_not_halting {tm : SingleTapeTM α} [DecidableEq tm.State]
    {c : Config (fromCslibTM tm)} {q : tm.State}
    (h : c.state = FromQ.work q) : ¬ c.IsHalting := by
  intro hh
  have hacc : c.state = (fromCslibTM tm).qaccept ∨
      c.state = (fromCslibTM tm).qreject := hh
  rw [h] at hacc
  rcases hacc with h' | h' <;> cases h'

theorem fromCslib_undo_not_halting {tm : SingleTapeTM α} [DecidableEq tm.State]
    {c : Config (fromCslibTM tm)} {q : tm.State}
    (h : c.state = FromQ.undo q) : ¬ c.IsHalting := by
  intro hh
  have hacc : c.state = (fromCslibTM tm).qaccept ∨
      c.state = (fromCslibTM tm).qreject := hh
  rw [h] at hacc
  rcases hacc with h' | h' <;> cases h'

theorem representsWork_head {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibTM tm)}
    (h : RepresentsWork (tm := tm) cfg c) :
    cfg.BiTape.head = c.scanned := by
  have := h.2 0
  rwa [biTapeAt_zero, tapeAt_zero] at this

theorem fromCslibδ_work_halt {tm : SingleTapeTM α}
    (s : tm.State) (cell : Option α)
    (h : (tm.tr s cell).2 = none) :
    fromCslibδ tm (.work s) cell =
      (.accept, (tm.tr s cell).1.symbol, .right) := by
  unfold fromCslibδ
  simp [h]

theorem fromCslibδ_work_move {tm : SingleTapeTM α}
    (s s' : tm.State) (cell : Option α) (d : Turing.Dir)
    (h : (tm.tr s cell).2 = some s')
    (hd : (tm.tr s cell).1.movement = some d) :
    fromCslibδ tm (.work s) cell =
      (.work s', (tm.tr s cell).1.symbol, ofCslibDir d) := by
  unfold fromCslibδ
  simp [h, hd]

theorem fromCslibδ_work_stay {tm : SingleTapeTM α}
    (s s' : tm.State) (cell : Option α)
    (h : (tm.tr s cell).2 = some s')
    (hd : (tm.tr s cell).1.movement = none) :
    fromCslibδ tm (.work s) cell =
      (.undo s', (tm.tr s cell).1.symbol, .right) := by
  unfold fromCslibδ
  simp [h, hd]

theorem fromCslibδ_undo (tm : SingleTapeTM α) (s : tm.State) (cell : Option α) :
    fromCslibδ tm (.undo s) cell = (.work s, cell, .left) :=
  rfl

theorem representsWork_not_halting {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibTM tm)}
    (h : RepresentsWork (tm := tm) cfg c) : ¬ c.IsHalting := by
  obtain ⟨s, _, hc⟩ := h.1
  exact fromCslib_work_not_halting hc

theorem representsWork_state {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibTM tm)} {q : tm.State}
    (h : RepresentsWork (tm := tm) cfg c) (hs : cfg.state = some q) :
    c.state = FromQ.work q := by
  obtain ⟨s, hs', hc⟩ := h.1
  have : s = q := Option.some.inj (hs'.symm.trans hs)
  rwa [this] at hc

theorem fromCslib_δ_eq (tm : SingleTapeTM α) [DecidableEq tm.State] :
    (fromCslibTM tm).δ = fromCslibδ tm :=
  rfl

theorem fromCslib_step_halt {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibTM tm)} {q : tm.State}
    (h : RepresentsWork (tm := tm) cfg c)
    (hs : cfg.state = some q)
    (htr : (tm.tr q cfg.BiTape.head).2 = none) :
    (step (fromCslibTM tm) c (representsWork_not_halting h)).state =
      (fromCslibTM tm).qaccept := by
  have hc := representsWork_state h hs
  have hhead := representsWork_head (tm := tm) h
  have hδ : (fromCslibTM tm).δ c.state c.scanned =
      (.accept, (tm.tr q cfg.BiTape.head).1.symbol, .right) := by
    rw [fromCslib_δ_eq, hc, ← hhead, fromCslibδ_work_halt (h := htr)]
    rfl
  rw [step_eq_applyDelta,
    applyDelta_state (M := fromCslibTM tm) (c := c)
      (q' := ((fromCslibTM tm).δ c.state c.scanned).1)
      (s' := ((fromCslibTM tm).δ c.state c.scanned).2.1)
      (d := ((fromCslibTM tm).δ c.state c.scanned).2.2),
    hδ]
  rfl

theorem fromCslib_step_move {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibTM tm)} {q q' : tm.State}
    {d : Turing.Dir}
    (h : RepresentsWork (tm := tm) cfg c)
    (hs : cfg.state = some q)
    (htr : (tm.tr q cfg.BiTape.head).2 = some q')
    (hd : (tm.tr q cfg.BiTape.head).1.movement = some d) :
    let s' := (tm.tr q cfg.BiTape.head).1.symbol
    let cfg' : tm.Cfg := ⟨some q', (cfg.BiTape.write s').move d⟩
    tm.step cfg = some cfg' ∧
      RepresentsWork (tm := tm) cfg'
        (step (fromCslibTM tm) c (representsWork_not_halting h)) := by
  have hc := representsWork_state h hs
  have hhead := representsWork_head (tm := tm) h
  intro s' cfg'
  have hstep : tm.step cfg = some cfg' := by
    cases cfg with
    | mk st tape =>
        have hst : st = some q := hs
        subst st
        unfold SingleTapeTM.step
        simp [htr, hd, BiTape.optionMove, cfg', s']
  refine ⟨hstep, ?_⟩
  have hδ : (fromCslibTM tm).δ c.state c.scanned =
      (.work q', s', ofCslibDir d) := by
    rw [fromCslib_δ_eq, hc, ← hhead, fromCslibδ_work_move (h := htr) (hd := hd)]
    rfl
  have hcook : step (fromCslibTM tm) c (representsWork_not_halting h) =
      applyDelta (fromCslibTM tm) c (.work q') s' (ofCslibDir d) := by
    rw [step_eq_applyDelta, hδ]
  refine ⟨?_, ?_⟩
  · refine ⟨q', rfl, ?_⟩
    rw [hcook, applyDelta_state (M := fromCslibTM tm) (q' := FromQ.work q')
      (s' := s') (d := ofCslibDir d)]
  · intro i
    rw [hcook]
    change biTapeAt ((cfg.BiTape.write s').move d) i =
      tapeAt (applyDelta (fromCslibTM tm) c (.work q') s' (ofCslibDir d)) i
    rw [biTapeAt_write_move]
    cases d with
    | right =>
        change (if i = -1 then s' else biTapeAt cfg.BiTape (i + 1)) =
          tapeAt (applyDelta (fromCslibTM tm) c (.work q') s' Dir.right) i
        rw [tapeAt_applyDelta_right (M := fromCslibTM tm) (c := c)
          (q' := FromQ.work q') (s' := s') (i := i)]
        by_cases hi : i = -1
        · simp [hi]
        · simp [hi, h.2 (i + 1)]; rfl
    | left =>
        change (if i = 1 then s' else biTapeAt cfg.BiTape (i - 1)) =
          tapeAt (applyDelta (fromCslibTM tm) c (.work q') s' Dir.left) i
        rw [tapeAt_applyDelta_left (M := fromCslibTM tm) (c := c)
          (q' := FromQ.work q') (s' := s') (i := i)]
        by_cases hi : i = 1
        · simp [hi]
        · simp [hi, h.2 (i - 1)]; rfl


/-- One cslib stay is simulated by two official Cook steps: write-and-right
into `undo`, then restore-and-left back to `work`. -/
theorem fromCslib_step_stay {tm : SingleTapeTM α} [DecidableEq tm.State]
    {cfg : tm.Cfg} {c : Config (fromCslibTM tm)} {q q' : tm.State}
    (h : RepresentsWork (tm := tm) cfg c)
    (hs : cfg.state = some q)
    (htr : (tm.tr q cfg.BiTape.head).2 = some q')
    (hd : (tm.tr q cfg.BiTape.head).1.movement = none) :
    let s' := (tm.tr q cfg.BiTape.head).1.symbol
    let cfg' : tm.Cfg := ⟨some q', cfg.BiTape.write s'⟩
    let c1 := step (fromCslibTM tm) c (representsWork_not_halting h)
    tm.step cfg = some cfg' ∧
      c1.state = FromQ.undo q' ∧
      ∀ (hnh1 : ¬ c1.IsHalting),
        RepresentsWork (tm := tm) cfg' (step (fromCslibTM tm) c1 hnh1) := by
  have hc := representsWork_state h hs
  have hhead := representsWork_head (tm := tm) h
  intro s' cfg' c1
  have hstep : tm.step cfg = some cfg' := by
    cases cfg with
    | mk st tape =>
        have hst : st = some q := hs
        subst st
        unfold SingleTapeTM.step
        simp [htr, hd, BiTape.optionMove, cfg', s']
  have hδ : (fromCslibTM tm).δ c.state c.scanned =
      (.undo q', s', Dir.right) := by
    rw [fromCslib_δ_eq, hc, ← hhead, fromCslibδ_work_stay (h := htr) (hd := hd)]
    rfl
  have hcook1 : c1 = applyDelta (fromCslibTM tm) c (.undo q') s' Dir.right := by
    dsimp [c1]
    rw [step_eq_applyDelta, hδ]
  have hc1 : c1.state = FromQ.undo q' := by
    rw [hcook1, applyDelta_state (M := fromCslibTM tm) (q' := FromQ.undo q')
      (s' := s') (d := Dir.right)]
  refine ⟨hstep, hc1, ?_⟩
  intro hnh1
  have hδ2 : (fromCslibTM tm).δ c1.state c1.scanned =
      (.work q', c1.scanned, Dir.left) := by
    rw [fromCslib_δ_eq, hc1]
    rfl
  have hcook2 :
      step (fromCslibTM tm) c1 hnh1 =
        applyDelta (fromCslibTM tm) c1 (.work q') c1.scanned Dir.left := by
    rw [step_eq_applyDelta, hδ2]
  refine ⟨⟨q', rfl, ?_⟩, ?_⟩
  · rw [hcook2, applyDelta_state (M := fromCslibTM tm) (q' := FromQ.work q')
      (s' := c1.scanned) (d := Dir.left)]
  · intro i
    have ht1 : ∀ j, tapeAt c1 j =
        if j = -1 then s' else tapeAt c (j + 1) := by
      intro j
      rw [hcook1, tapeAt_applyDelta_right (M := fromCslibTM tm) (c := c)
        (q' := FromQ.undo q') (s' := s') (i := j)]
      rfl
    rw [hcook2, tapeAt_applyDelta_left (M := fromCslibTM tm) (c := c1)
      (q' := FromQ.work q') (s' := c1.scanned) (i := i)]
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


def iterCslib (tm : SingleTapeTM α) (w : List α) (n : ℕ) : tm.Cfg :=
  iterCfg tm (SingleTapeTM.initCfg tm w) n

theorem iterCslib_zero (tm : SingleTapeTM α) (w : List α) :
    iterCslib tm w 0 = SingleTapeTM.initCfg tm w :=
  rfl

theorem cslib_cfg_eq_none {β : Type} [Inhabited β] [Fintype β]
    {tm : SingleTapeTM β} {cfg : tm.Cfg} (h : cfg.state = none) :
    cfg = ⟨none, cfg.BiTape⟩ := by
  cases cfg
  cases h
  rfl

theorem cslib_cfg_eq_some {β : Type} [Inhabited β] [Fintype β]
    {tm : SingleTapeTM β} {cfg : tm.Cfg} {q : tm.State}
    (h : cfg.state = some q) : cfg = ⟨some q, cfg.BiTape⟩ := by
  cases cfg
  cases h
  rfl

theorem step_eq_none_of_state_none {β : Type} [Inhabited β] [Fintype β]
    {tm : SingleTapeTM β} {cfg : tm.Cfg} (h : cfg.state = none) :
    tm.step cfg = none := by
  rw [cslib_cfg_eq_none h, cslib_step_none]

theorem iterCfg_state_none_stable {β : Type} [Inhabited β] [Fintype β]
    (tm : SingleTapeTM β) (c : tm.Cfg) (n k : ℕ)
    (h : (iterCfg tm c n).state = none) :
    iterCfg tm c (n + k) = iterCfg tm c n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hs : tm.step (iterCfg tm c (n + k)) = none := by
        rw [ih]
        exact step_eq_none_of_state_none h
      have hsucc : n + (k + 1) = n + k + 1 := Nat.add_assoc n k 1 ▸ rfl
      -- n+(k+1) vs n+k+1
      rw [show n + (k + 1) = n + k + 1 from (Nat.add_assoc n k 1).symm]
      rw [iterCfg_succ_none tm c (n + k) hs, ih]

theorem step_eq_of_eq {τ : Type} [DecidableEq τ] [Fintype τ]
    {M : TuringMachine τ} {c₁ c₂ : Config M}
    (h : c₁ = c₂) (hnh₁ : ¬ c₁.IsHalting) (hnh₂ : ¬ c₂.IsHalting) :
    step M c₁ hnh₁ = step M c₂ hnh₂ := by
  cases h
  rfl

/-- Forward simulation: after `n` cslib steps with no earlier halt, the
Cook machine is either in a representing `work` configuration at some time
`k ∈ [n, 2n]`, or (if this step is the cslib halt) has already accepted
at such a `k`. -/
theorem fromCslib_sim (tm : SingleTapeTM α) [DecidableEq tm.State] (w : List α) :
    ∀ n, (∀ m < n, (iterCslib tm w m).state ≠ none) →
      ((iterCslib tm w n).state = none →
        ∃ k, n ≤ k ∧ k ≤ 2 * n ∧
          (run (fromCslibTM tm) w k).state = (fromCslibTM tm).qaccept) ∧
      ((iterCslib tm w n).state ≠ none →
        ∃ k, n ≤ k ∧ k ≤ 2 * n ∧
          RepresentsWork (iterCslib tm w n) (run (fromCslibTM tm) w k)) := by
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
        refine ⟨0, le_rfl, le_rfl, ?_⟩
        simpa [iterCslib_zero, show run (fromCslibTM tm) w 0 = init (fromCslibTM tm) w from rfl]
          using representsWork_init tm w
  | succ n ih =>
      intro hlt
      have hlt' : ∀ m < n, (iterCslib tm w m).state ≠ none :=
        fun m hm => hlt m (Nat.lt_succ_of_lt hm)
      have hn : (iterCslib tm w n).state ≠ none := hlt n (Nat.lt_succ_self n)
      obtain ⟨k, hnk, hk2, hrep⟩ := (ih hlt').2 hn
      obtain ⟨q, hs, _⟩ := hrep.1
      have hnh := representsWork_not_halting hrep
      have hrun : run (fromCslibTM tm) w (k + 1) =
          step (fromCslibTM tm) (run (fromCslibTM tm) w k) hnh :=
        run_succ_of_not_halting (fromCslibTM tm) w k hnh
      have n1k1 : n + 1 ≤ k + 1 := Nat.succ_le_succ hnk
      have k1le : k + 1 ≤ 2 * (n + 1) := by omega
      have k2le : k + 2 ≤ 2 * (n + 1) := by omega
      have n1k2 : n + 1 ≤ k + 2 := by omega
      cases hq : (tm.tr q (iterCslib tm w n).BiTape.head).2 with
      | none =>
          have hacc := fromCslib_step_halt (tm := tm) (cfg := iterCslib tm w n)
            (c := run (fromCslibTM tm) w k) (q := q) hrep hs hq
          have hstep : ∃ cfg', tm.step (iterCslib tm w n) = some cfg' ∧
              cfg'.state = none := by
            cases hcfg : iterCslib tm w n with
            | mk st tape =>
                have hst : st = some q := by simpa [hcfg] using hs
                subst st
                refine ⟨⟨(tm.tr q tape.head).2,
                    (tape.write (tm.tr q tape.head).1.symbol).optionMove
                      (tm.tr q tape.head).1.movement⟩, ?_, ?_⟩
                · simp [SingleTapeTM.step]
                · simpa [hcfg] using hq
          obtain ⟨cfg', hst, hnone⟩ := hstep
          have hiter : iterCslib tm w (n + 1) = cfg' :=
            iterCfg_succ_some tm _ cfg' n hst
          constructor
          · intro _
            refine ⟨k + 1, n1k1, k1le, ?_⟩
            rwa [hrun]
          · intro hne
            rw [hiter, hnone] at hne
            exact (hne rfl).elim
      | some q' =>
          cases hd : (tm.tr q (iterCslib tm w n).BiTape.head).1.movement with
          | some d =>
              have hmv := fromCslib_step_move (tm := tm)
                (cfg := iterCslib tm w n) (c := run (fromCslibTM tm) w k)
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
                refine ⟨k + 1, n1k1, k1le, ?_⟩
                rw [hiter, hrun]
                exact hrep'
          | none =>
              have hst' := fromCslib_step_stay (tm := tm)
                (cfg := iterCslib tm w n) (c := run (fromCslibTM tm) w k)
                (q := q) (q' := q') hrep hs hq hd
              obtain ⟨hst, hc1, hrep2⟩ := hst'
              have hiter : iterCslib tm w (n + 1) =
                  ⟨some q',
                    (iterCslib tm w n).BiTape.write
                      (tm.tr q (iterCslib tm w n).BiTape.head).1.symbol⟩ :=
                iterCfg_succ_some tm _ _ n hst
              have hnh1 : ¬ (step (fromCslibTM tm)
                  (run (fromCslibTM tm) w k) hnh).IsHalting :=
                fromCslib_undo_not_halting hc1
              have hnh1' : ¬ (run (fromCslibTM tm) w (k + 1)).IsHalting := by
                rw [hrun]
                exact hnh1
              have hrun2 : run (fromCslibTM tm) w (k + 2) =
                  step (fromCslibTM tm) (run (fromCslibTM tm) w (k + 1)) hnh1' :=
                run_succ_of_not_halting (fromCslibTM tm) w (k + 1) hnh1'
              constructor
              · intro hsnone
                rw [hiter] at hsnone
                cases hsnone
              · intro _
                refine ⟨k + 2, n1k2, k2le, ?_⟩
                have hgoal : RepresentsWork (iterCslib tm w (n + 1))
                    (step (fromCslibTM tm)
                      (step (fromCslibTM tm) (run (fromCslibTM tm) w k) hnh)
                      hnh1) := by
                  rw [hiter]
                  exact hrep2 hnh1
                have heq : run (fromCslibTM tm) w (k + 2) =
                    step (fromCslibTM tm)
                      (step (fromCslibTM tm) (run (fromCslibTM tm) w k) hnh)
                      hnh1 := by
                  refine hrun2.trans (step_eq_of_eq hrun hnh1' hnh1)
                rw [heq]
                exact hgoal

/-- Least `n` at which a cslib machine has halted on `w`. -/
noncomputable def tSingle (tm : SingleTapeTM α) (w : List α) : ENat :=
  sInf ((fun n : ℕ => (n : ENat)) '' {n : ℕ | (iterCslib tm w n).state = none})

theorem tSingle_eq_top_iff (tm : SingleTapeTM α) (w : List α) :
    tSingle tm w = ⊤ ↔ ∀ n : ℕ, (iterCslib tm w n).state ≠ none := by
  constructor
  · intro h n hn
    have mem : (n : ENat) ∈ (fun n : ℕ => (n : ENat)) ''
        {n : ℕ | (iterCslib tm w n).state = none} := ⟨n, hn, rfl⟩
    have le : tSingle tm w ≤ (n : ENat) := by
      unfold tSingle
      exact sInf_le mem
    rw [h] at le
    exact (not_le_of_gt (ENat.natCast_lt_top n)) le
  · intro h
    unfold tSingle
    simp [h]

theorem tSingle_le_coe_iff (tm : SingleTapeTM α) (w : List α) (n : ℕ) :
    tSingle tm w ≤ n ↔ (iterCslib tm w n).state = none := by
  constructor
  · intro h
    have hne : tSingle tm w ≠ ⊤ := by
      intro ht
      rw [ht] at h
      exact (not_le_of_gt (ENat.natCast_lt_top n)) h
    have : ∃ m ≤ n, (iterCslib tm w m).state = none := by
      by_contra H
      push_neg at H
      have hge : (n + 1 : ENat) ≤ tSingle tm w := by
        unfold tSingle
        apply le_sInf
        intro y hy
        rcases hy with ⟨m, hm, rfl⟩
        have : ¬ m ≤ n := fun hle => H m hle hm
        have hlt : n < m := Nat.lt_of_not_ge this
        exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hlt)
      have : (n + 1 : ENat) ≤ n := hge.trans h
      exact (not_le_of_gt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))) this
    rcases this with ⟨m, hmn, hm⟩
    have hstable := iterCfg_state_none_stable tm (SingleTapeTM.initCfg tm w)
      m (n - m) hm
    have hsum : m + (n - m) = n := by omega
    rw [hsum] at hstable
    have : iterCslib tm w n = iterCslib tm w m := hstable
    rw [this]
    exact hm
  · intro h
    unfold tSingle
    exact sInf_le ⟨n, h, rfl⟩

/-- The Cook stay-simulator accepts `w` if and only if the cslib machine
eventually halts on `w`. This is a halt-correspondence, not a recovered
accept/reject bit: `fromCslibTM` sends every cslib halt to `q_accept`. -/
theorem accepts_fromCslib_iff_halts (tm : SingleTapeTM α)
    [DecidableEq tm.State] (w : List α) :
    Accepts (fromCslibTM tm) w ↔ tSingle tm w ≠ ⊤ := by
  constructor
  · intro hacc htop
    have hall : ∀ n, (iterCslib tm w n).state ≠ none :=
      (tSingle_eq_top_iff tm w).1 htop
    have hT : tM (fromCslibTM tm) w = ⊤ := by
      apply (tM_eq_top_iff (fromCslibTM tm) w).2
      intro t ht
      have ⟨k, htk, _, hrep⟩ := (fromCslib_sim tm w t (fun m hm => hall m)).2
        (hall t)
      have hstable := run_stable_of_halting (fromCslibTM tm) w t (k - t) ht
      have hsum : t + (k - t) = k := by omega
      rw [hsum] at hstable
      have hnh := representsWork_not_halting hrep
      have ht' : (run (fromCslibTM tm) w k).IsHalting := hstable.symm ▸ ht
      exact hnh ht'
    have ⟨t, htacc⟩ := hacc
    have : tM (fromCslibTM tm) w ≠ ⊤ := by
      intro htop'
      have : ¬ (run (fromCslibTM tm) w t).IsHalting :=
        (tM_eq_top_iff (fromCslibTM tm) w).1 htop' t
      exact this (isHalting_of_accept (fromCslibTM tm) _ htacc)
    exact this hT
  · intro hne
    have hex : ∃ n, (iterCslib tm w n).state = none := by
      by_contra H
      push_neg at H
      exact hne ((tSingle_eq_top_iff tm w).2 H)
    let n0 := Nat.find hex
    have hn0 : (iterCslib tm w n0).state = none := Nat.find_spec hex
    have hmin : ∀ m < n0, (iterCslib tm w m).state ≠ none :=
      fun m hm => Nat.find_min hex hm
    obtain ⟨k, _, _, hk⟩ := (fromCslib_sim tm w n0 hmin).1 hn0
    exact ⟨k, hk⟩

theorem tM_fromCslib_le (tm : SingleTapeTM α) [DecidableEq tm.State]
    (w : List α) :
    tM (fromCslibTM tm) w ≤ 2 * tSingle tm w := by
  by_cases htop : tSingle tm w = ⊤
  · rw [htop]
    exact le_top
  · have hex : ∃ n, (iterCslib tm w n).state = none := by
      by_contra H
      push_neg at H
      exact htop ((tSingle_eq_top_iff tm w).2 H)
    let n0 := Nat.find hex
    have hn0 : (iterCslib tm w n0).state = none := Nat.find_spec hex
    have hmin : ∀ m < n0, (iterCslib tm w m).state ≠ none :=
      fun m hm => Nat.find_min hex hm
    have hts : tSingle tm w = n0 := by
      apply le_antisymm
      · exact (tSingle_le_coe_iff tm w n0).2 hn0
      · refine le_of_not_gt ?_
        intro hlt
        have hexm : ∃ m : ℕ, tSingle tm w = m := by
          rcases (ENat.ne_top_iff_exists.mp htop) with ⟨m, hm⟩
          exact ⟨m, hm.symm⟩
        obtain ⟨m, hm⟩ := hexm
        have hmlt : m < n0 := by
          have : (m : ENat) < n0 := by rwa [hm] at hlt
          exact Nat.cast_lt.mp this
        have hpos : 0 < n0 :=
          Nat.pos_of_ne_zero (fun h0 =>
            Nat.not_lt_zero m (by simpa [h0] using hmlt))
        have hle : tSingle tm w ≤ (n0 - 1 : ℕ) := by
          rw [hm]
          exact Nat.cast_le.mpr (Nat.le_pred_of_lt hmlt)
        have hm' : (iterCslib tm w (n0 - 1)).state = none :=
          (tSingle_le_coe_iff tm w (n0 - 1)).1 hle
        have hltn : n0 - 1 < n0 := Nat.sub_lt hpos (by omega)
        exact (hmin (n0 - 1) hltn) hm'
    obtain ⟨k, _, hk2, hk⟩ := (fromCslib_sim tm w n0 hmin).1 hn0
    have hhalt : (run (fromCslibTM tm) w k).IsHalting :=
      isHalting_of_accept (fromCslibTM tm) _ hk
    have hle_k : tM (fromCslibTM tm) w ≤ k :=
      (tM_le_coe_iff (fromCslibTM tm) w k).2 hhalt
    have hle_2n : tM (fromCslibTM tm) w ≤ (2 * n0 : ℕ) :=
      hle_k.trans (Nat.cast_le.mpr hk2)
    rw [hts]
    have hcast : ((2 * n0 : ℕ) : ENat) = 2 * (n0 : ENat) := Nat.cast_mul 2 n0
    rwa [← hcast]

end Env
