/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.ToSingleTapeTM

/-!
# Correctness of `toSingleTapeTM`

This file develops the simulation relation between an official multi-tape
configuration and a `toSingleTapeTM` configuration, then the
`RelatesWithinSteps` lemmas for each scan pass, one official cycle, a
run of `t` cycles, the postamble, and finally

```
(toSingleTapeTM tm).OutputsWithinTime
  (simEncode input) (simEncodeOutput output)
  (simBound t input.length output.length)
```

from `tm.ComputesInTimeAndSpace input output t s`. Theorems are added only
once they are proved.
-/

namespace Env.MultiToSingle

open Turing Cslib
open Cslib.Turing
open Relation
open _root_.Turing (Dir)

variable {k : ℕ} {Symbol State : Type}

/-! ### Structure extensionality -/

theorem TrackCell.ext' {c₁ c₂ : TrackCell k Symbol}
    (hs : c₁.symbols = c₂.symbols) (hh : c₁.heads = c₂.heads) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

theorem SimCell.ext' {c₁ c₂ : SimCell k Symbol}
    (hin : c₁.input = c₂.input) (hw : c₁.work = c₂.work)
    (hout : c₁.output = c₂.output) (hih : c₁.inputHead = c₂.inputHead)
    (hihn : c₁.inputHeadNew = c₂.inputHeadNew) (hl : c₁.leftMark = c₂.leftMark)
    (hr : c₁.rightMark = c₂.rightMark) (ho : c₁.origin = c₂.origin)
    (hwn : c₁.workHeadsNew = c₂.workHeadsNew) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

/-! ### Packing and the integer tape -/

theorem packCell_eq_none [DecidableEq Symbol] (c : SimCell k Symbol) :
    packCell c = none ↔ c = blankCell := by
  simp [packCell]

theorem packCell_of_ne [DecidableEq Symbol] {c : SimCell k Symbol}
    (h : c ≠ blankCell) : packCell c = some c := by
  simp [packCell, h]

theorem readCell_some (c : SimCell k Symbol) : readCell (some c) = c :=
  rfl

theorem readCell_none : readCell (k := k) (Symbol := Symbol) none = blankCell :=
  rfl

theorem readCell_packCell [DecidableEq Symbol] (c : SimCell k Symbol) :
    readCell (packCell c) = c := by
  by_cases h : c = blankCell
  · subst h
    simp [packCell, readCell]
  · simp [packCell, readCell, h]

theorem tapeAt_at_pos {Γ : Type*} (t : BiTape Γ) (pos : ℤ) :
    tapeAt t pos pos = t.head := by
  simp [tapeAt, tapeLook]

theorem tapeAt_write {Γ : Type*} (t : BiTape Γ) (pos z : ℤ) (a : Option Γ) :
    tapeAt (t.write a) pos z = if z = pos then a else tapeAt t pos z := by
  by_cases h : z = pos
  · subst h
    simp [tapeAt, tapeLook_write_zero]
  · simp [tapeAt, tapeLook_write_ne _ _ (sub_ne_zero.mpr h), h]

theorem tapeAt_moveRight {Γ : Type*} (t : BiTape Γ) (pos z : ℤ) :
    tapeAt t.moveRight (pos + 1) z = tapeAt t pos z := by
  simp [tapeAt, tapeLook_moveRight]
  ring_nf

theorem tapeAt_moveLeft {Γ : Type*} (t : BiTape Γ) (pos z : ℤ) :
    tapeAt t.moveLeft (pos - 1) z = tapeAt t pos z := by
  simp [tapeAt, tapeLook_moveLeft]
  ring_nf

theorem tapeAt_write_moveRight {Γ : Type*} (t : BiTape Γ) (pos z : ℤ)
    (a : Option Γ) :
    tapeAt ((t.write a).moveRight) (pos + 1) z =
      if z = pos then a else tapeAt t pos z := by
  rw [tapeAt_moveRight, tapeAt_write]

theorem tapeAt_write_moveLeft {Γ : Type*} (t : BiTape Γ) (pos z : ℤ)
    (a : Option Γ) :
    tapeAt ((t.write a).moveLeft) (pos - 1) z =
      if z = pos then a else tapeAt t pos z := by
  rw [tapeAt_moveLeft, tapeAt_write]

theorem tapeAt_write_optionMove_right {Γ : Type*} (t : BiTape Γ) (pos z : ℤ)
    (a : Option Γ) :
    tapeAt ((t.write a).optionMove (some Dir.right)) (pos + 1) z =
      if z = pos then a else tapeAt t pos z := by
  simp [BiTape.optionMove, BiTape.move, tapeAt_write_moveRight]

theorem tapeAt_write_optionMove_left {Γ : Type*} (t : BiTape Γ) (pos z : ℤ)
    (a : Option Γ) :
    tapeAt ((t.write a).optionMove (some Dir.left)) (pos - 1) z =
      if z = pos then a else tapeAt t pos z := by
  simp [BiTape.optionMove, BiTape.move, tapeAt_write_moveLeft]

theorem tapeAt_write_optionMove_none {Γ : Type*} (t : BiTape Γ) (pos z : ℤ)
    (a : Option Γ) :
    tapeAt ((t.write a).optionMove none) pos z =
      if z = pos then a else tapeAt t pos z := by
  simp [BiTape.optionMove, tapeAt_write]

/-! ### Official symbols at an integer coordinate -/

/-- The official input symbol sitting at integer coordinate `z`. Matches
`Cfg.inputSymbol` when `z` is the input-head position. -/
def inputAt (w : List Symbol) (z : ℤ) : Option Symbol :=
  if 0 < z ∧ z.toNat ≤ w.length then w[z.toNat - 1]? else none

/-- The official output symbol sitting at integer coordinate `z`. -/
def outputAt (y : List Symbol) (z : ℤ) : Option Symbol :=
  if 0 ≤ z ∧ z.toNat < y.length then y[z.toNat]? else none

theorem inputAt_of_nonpos {w : List Symbol} {z : ℤ} (h : z ≤ 0) :
    inputAt w z = none := by
  simp [inputAt, show ¬ 0 < z by omega]

theorem le_toNat_of_le {n : ℕ} {z : ℤ} (_h0 : 0 ≤ z) (hle : (n : ℤ) ≤ z) :
    n ≤ z.toNat := by
  simpa [Int.toNat_natCast] using Int.toNat_le_toNat hle

theorem inputAt_of_ge {w : List Symbol} {z : ℤ} (h : (w.length : ℤ) + 1 ≤ z) :
    inputAt w z = none := by
  unfold inputAt
  split_ifs with hz
  · have hnn : 0 ≤ z := by omega
    have hlen : w.length + 1 ≤ z.toNat := by
      have : ((w.length + 1 : ℕ) : ℤ) ≤ z := by
        simpa [Nat.cast_add] using h
      exact le_toNat_of_le hnn this
    exact List.getElem?_eq_none (by omega)
  · rfl

theorem inputAt_of_mem (w : List Symbol) {z : ℕ} (h : 1 ≤ z ∧ z ≤ w.length) :
    inputAt w z = w[z - 1]? := by
  have hz : 0 < (z : ℤ) := by omega
  have hnat : (z : ℤ).toNat = z := Int.toNat_natCast z
  unfold inputAt
  rw [hnat, if_pos ⟨hz, h.2⟩]

theorem outputAt_nil (z : ℤ) : outputAt ([] : List Symbol) z = none := by
  simp [outputAt]

theorem outputAt_of_neg {y : List Symbol} {z : ℤ} (h : z < 0) :
    outputAt y z = none := by
  simp [outputAt, show ¬ 0 ≤ z by omega]

theorem outputAt_of_ge {y : List Symbol} {z : ℤ} (h : (y.length : ℤ) ≤ z) :
    outputAt y z = none := by
  unfold outputAt
  split_ifs with hz
  · have : y.length ≤ z.toNat := le_toNat_of_le hz.1 h
    exact List.getElem?_eq_none this
  · rfl

theorem inputSymbol_eq_inputAt {input : List Symbol}
    (cfg : Cfg k Symbol State input) :
    cfg.inputSymbol = inputAt input (cfg.inputPos : ℤ) := by
  by_cases h0 : cfg.inputPos.val = 0
  · have hcast : (cfg.inputPos : ℤ) = 0 := by
      exact congrArg (fun n : ℕ => (n : ℤ)) h0
    rw [inputSymbol_eq_none_of_boundary (Or.inl h0), inputAt_of_nonpos (by omega)]
  · by_cases hR : cfg.inputPos.val = input.length + 1
    · have hcast : (cfg.inputPos : ℤ) = (input.length : ℤ) + 1 := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hR
        simpa [Nat.cast_add] using this
      rw [inputSymbol_eq_none_of_boundary (Or.inr hR), inputAt_of_ge (by omega)]
    · have hp : 1 ≤ cfg.inputPos.val := by omega
      have hle : cfg.inputPos.val ≤ input.length := by
        have := cfg.inputPos.isLt
        omega
      have h1 : cfg.inputPos.val = 1 + (cfg.inputPos.val - 1) := by omega
      have h2 : cfg.inputPos.val - 1 < input.length := by omega
      have hinter := inputSymbolInner (cfg := cfg) (p := cfg.inputPos.val - 1) h1 h2
      have hget : input[cfg.inputPos.val - 1]? =
          some (input[cfg.inputPos.val - 1]'(h2)) :=
        List.getElem?_eq_getElem h2
      rw [hinter, inputAt_of_mem (input) ⟨hp, hle⟩, hget]

/-! ### The ideal between-cycle cell and the segment invariant -/

/-- The official work-tape contents, input and output tracks, and the current
(old) head marks, together with end-marks at `L` and `R`. This is the tape
the simulator should hold between official cycles. -/
def cycleCell (input : List Symbol) (cfg : Cfg k Symbol State input)
    (L R z : ℤ) : SimCell k Symbol where
  input := inputAt input z
  work := encodeColumn cfg.workTapes cfg.workTapePos z
  output := outputAt cfg.output z
  inputHead := decide (z = (cfg.inputPos : ℤ))
  inputHeadNew := false
  leftMark := decide (z = L)
  rightMark := decide (z = R)
  origin := decide (z = 0)
  workHeadsNew := fun _ => false

/-- Every used official cell of `cfg` lies in the closed interval `[L, R]`. -/
def InSegment {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) : Prop :=
  (∀ i : Fin k, L ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ R) ∧
    (∀ i : Fin k, ∀ z : ℤ, cfg.workTapes i z ≠ none → L ≤ z ∧ z ≤ R) ∧
    L ≤ 0 ∧
    (input.length : ℤ) + 1 ≤ R ∧
    L ≤ (cfg.inputPos : ℤ) ∧
    (cfg.inputPos : ℤ) ≤ R ∧
    ((cfg.output.length : ℤ) ≤ R + 1)

theorem InSegment_init (q₀ : State) (input : List Symbol) :
    InSegment (Cfg.init (k := k) q₀ input) 0 ((input.length : ℤ) + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [Cfg.init]
    omega
  · intro i z hz
    simp [Cfg.init] at hz
  · exact le_rfl
  · exact le_rfl
  · simp [Cfg.init]
  · simp [Cfg.init]
    try omega
  · simp [Cfg.init]
    try omega

theorem cycleCell_blank_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (hS : InSegment cfg L R) (h : z < L ∨ R < z) :
    cycleCell input cfg L R z = blankCell := by
  obtain ⟨hpos, hused, hL0, hnR, hiL, hiR, hout⟩ := hS
  apply SimCell.ext'
  · rcases h with h | h
    · simp [cycleCell, blankCell, inputAt_of_nonpos (le_trans (le_of_lt h) hL0)]
    · simp [cycleCell, blankCell, inputAt_of_ge (le_trans hnR (le_of_lt h))]
  · apply TrackCell.ext'
    · funext i
      by_cases hz : cfg.workTapes i z = none
      · simpa [cycleCell, blankCell, encodeColumn] using hz
      · have := hused i z hz
        omega
    · funext i
      have hpi := hpos i
      have : cfg.workTapePos i ≠ z := by omega
      simp [cycleCell, blankCell, encodeColumn, this]
  · rcases h with h | h
    · simp [cycleCell, blankCell, outputAt_of_neg (lt_of_lt_of_le h hL0)]
    · have hlen : (cfg.output.length : ℤ) ≤ z :=
        le_trans hout (by omega)
      simp [cycleCell, blankCell, outputAt_of_ge hlen]
  · have : z ≠ (cfg.inputPos : ℤ) := by
      omega
    simp [cycleCell, blankCell, this]
  · rfl
  · have : z ≠ L := by omega
    simp [cycleCell, blankCell, this]
  · have : z ≠ R := by omega
    simp [cycleCell, blankCell, this]
  · have : z ≠ 0 := by
      omega
    simp [cycleCell, blankCell, this]
  · funext i
    rfl

variable [DecidableEq Symbol]

theorem packCell_cycleCell_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (hS : InSegment cfg L R) (h : z < L ∨ R < z) :
    packCell (cycleCell input cfg L R z) = none := by
  simp [packCell, cycleCell_blank_outside hS h]

/-- The simulator tape, read from head position `pos`, agrees with the
ideal between-cycle layout of `cfg` on the window `[L, R]`. -/
def RepresentsTape {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) (tape : BiTape (SimCell k Symbol)) (pos : ℤ) : Prop :=
  ∀ z, tapeAt tape pos z = packCell (cycleCell input cfg L R z)

theorem RepresentsTape_head {input : List Symbol} {cfg : Cfg k Symbol State input}
    {L R : ℤ} {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsTape cfg L R tape pos) :
    tape.head = packCell (cycleCell input cfg L R pos) := by
  rw [← tapeAt_at_pos, h pos]

theorem RepresentsTape_write_moveRight {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsTape cfg L R tape pos) :
    RepresentsTape cfg L R
      ((tape.write (packCell (cycleCell input cfg L R pos))).optionMove (some Dir.right))
      (pos + 1) := by
  intro z
  rw [tapeAt_write_optionMove_right, h z]
  split_ifs with hz
  · subst hz; rfl
  · rfl

theorem RepresentsTape_write_moveLeft {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsTape cfg L R tape pos) :
    RepresentsTape cfg L R
      ((tape.write (packCell (cycleCell input cfg L R pos))).optionMove (some Dir.left))
      (pos - 1) := by
  intro z
  rw [tapeAt_write_optionMove_left, h z]
  split_ifs with hz
  · subst hz; rfl
  · rfl

theorem RepresentsTape_write_optionMove_none {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsTape cfg L R tape pos) :
    RepresentsTape cfg L R
      ((tape.write (packCell (cycleCell input cfg L R pos))).optionMove none)
      pos := by
  intro z
  rw [tapeAt_write_optionMove_none, h z]
  split_ifs with hz
  · subst hz; rfl
  · rfl

/-! ### Initial tape -/

theorem initialCell_ne_blank (w : List Symbol) (z : ℕ) (hz : z < w.length + 2) :
    initialCell (k := k) w z ≠ blankCell := by
  intro h
  have hcases : z = 0 ∨ z = w.length + 1 ∨ (1 ≤ z ∧ z ≤ w.length) := by omega
  rcases hcases with hz0 | hzR | hmid
  · have := congrArg SimCell.leftMark h
    simp [initialCell, blankCell, hz0] at this
  · have := congrArg SimCell.rightMark h
    simp [initialCell, blankCell, hzR] at this
  · have hinput := congrArg SimCell.input h
    have hs := initialCell_input_symbol (k := k) w (z - 1) (by omega)
    have hz' : z = (z - 1) + 1 := by omega
    rw [hz'] at hinput
    simp [blankCell, hs] at hinput

theorem cycleCell_init (q₀ : State) (input : List Symbol) (z : ℕ)
    (hz : z < input.length + 2) :
    cycleCell input (Cfg.init (k := k) q₀ input) 0 ((input.length : ℤ) + 1) z =
      initialCell (k := k) input z := by
  apply SimCell.ext'
  · change inputAt input z = (initialCell (k := k) input z).input
    by_cases hmem : 1 ≤ z ∧ z ≤ input.length
    · have hlt : z - 1 < input.length := by omega
      rw [inputAt_of_mem input hmem, List.getElem?_eq_getElem hlt]
      simp [initialCell, show 1 ≤ z ∧ z - 1 < input.length from ⟨hmem.1, hlt⟩]
    · have hin : inputAt input (z : ℤ) = none := by
        rcases Nat.eq_zero_or_pos z with hz0 | hzpos
        · subst hz0
          exact inputAt_of_nonpos le_rfl
        · have : z = input.length + 1 := by omega
          subst this
          exact inputAt_of_ge le_rfl
      have : ¬ (1 ≤ z ∧ z - 1 < input.length) := by omega
      simp [initialCell, hin, this]
  · apply TrackCell.ext'
    · funext i
      simp [cycleCell, initialCell, encodeColumn, Cfg.init]
    · funext i
      simp [cycleCell, initialCell, encodeColumn, Cfg.init, eq_comm]
  · simp [cycleCell, initialCell, outputAt, Cfg.init]
  · simp [cycleCell, initialCell, Cfg.init]
  · simp [cycleCell, initialCell]
  · simp [cycleCell, initialCell, eq_comm]
  · by_cases hz' : z = input.length + 1
    · simp [cycleCell, initialCell, hz']
    · have hzcast : ¬ (z : ℤ) = (input.length : ℤ) + 1 := by exact_mod_cast hz'
      simp [cycleCell, initialCell, hz', hzcast]
  · simp [cycleCell, initialCell, eq_comm]
  · funext i
    simp [cycleCell, initialCell]

theorem RepresentsTape_init (q₀ : State) (input : List Symbol) :
    RepresentsTape (Cfg.init (k := k) q₀ input) 0 ((input.length : ℤ) + 1)
      (BiTape.mk₁ (simEncode (k := k) input)) 0 := by
  intro z
  have hlook : tapeAt (BiTape.mk₁ (simEncode (k := k) input)) 0 z =
      tapeLook (BiTape.mk₁ (simEncode (k := k) input)) z := by
    simp [tapeAt]
  rw [hlook, tapeLook_simEncode]
  split_ifs with hcond
  · have h0 := hcond.1
    have hlt := hcond.2
    have hz : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
    have hcell := cycleCell_init (k := k) q₀ input z.toNat hlt
    have hne := initialCell_ne_blank (k := k) input z.toNat hlt
    rw [hz, hcell, packCell_of_ne hne]
    simp [max_eq_left h0]
  · apply Eq.symm
    apply packCell_cycleCell_outside (InSegment_init (k := k) q₀ input)
    by_cases h0 : 0 ≤ z
    · refine Or.inr ?_
      have hge : input.length + 2 ≤ z.toNat := by
        have : ¬ z.toNat < input.length + 2 := fun h => hcond ⟨h0, h⟩
        omega
      have : ((input.length + 2 : ℕ) : ℤ) ≤ z := by
        have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg h0
        have : ((input.length + 2 : ℕ) : ℤ) ≤ (z.toNat : ℤ) := Nat.cast_le.mpr hge
        rwa [hcast] at this
      omega
    · exact Or.inl (not_le.mp h0)

/-! ### Collected head symbols during a left-to-right collect pass -/

/-- Official input symbol collected from heads strictly to the left of `pos`. -/
def collectedInput {input : List Symbol} (cfg : Cfg k Symbol State input) (pos : ℤ) :
    Option Symbol :=
  if (cfg.inputPos : ℤ) < pos then cfg.inputSymbol else none

/-- Official work-tape symbol collected from the head of track `i` strictly
to the left of `pos`. -/
def collectedWork {input : List Symbol} (cfg : Cfg k Symbol State input)
    (pos : ℤ) (i : Fin k) : Option Symbol :=
  if cfg.workTapePos i < pos then cfg.workTapeSymbols i else none

theorem collectedInput_of_lt {input : List Symbol} {cfg : Cfg k Symbol State input}
    {pos : ℤ} (h : (cfg.inputPos : ℤ) < pos) :
    collectedInput cfg pos = cfg.inputSymbol := by
  simp [collectedInput, h]

theorem collectedInput_of_ge {input : List Symbol} {cfg : Cfg k Symbol State input}
    {pos : ℤ} (h : pos ≤ (cfg.inputPos : ℤ)) :
    collectedInput cfg pos = none := by
  simp [collectedInput, show ¬ (cfg.inputPos : ℤ) < pos by omega]

theorem collectedWork_of_lt {input : List Symbol} {cfg : Cfg k Symbol State input}
    {pos : ℤ} {i : Fin k} (h : cfg.workTapePos i < pos) :
    collectedWork cfg pos i = cfg.workTapeSymbols i := by
  simp [collectedWork, h]

theorem collectedWork_of_ge {input : List Symbol} {cfg : Cfg k Symbol State input}
    {pos : ℤ} {i : Fin k} (h : pos ≤ cfg.workTapePos i) :
    collectedWork cfg pos i = none := by
  simp [collectedWork, show ¬ cfg.workTapePos i < pos by omega]

theorem collectedInput_leftMark {input : List Symbol} {cfg : Cfg k Symbol State input}
    {L R : ℤ} (hS : InSegment cfg L R) :
    collectedInput cfg L = none :=
  collectedInput_of_ge (by
    obtain ⟨_, _, _, _, hiL, _, _⟩ := hS
    exact hiL)

theorem collectedWork_leftMark {input : List Symbol} {cfg : Cfg k Symbol State input}
    {L R : ℤ} (hS : InSegment cfg L R) (i : Fin k) :
    collectedWork cfg L i = none :=
  collectedWork_of_ge (by
    obtain ⟨hpos, _, _, _, _, _, _⟩ := hS
    exact (hpos i).1)

theorem collectedInput_past_window {input : List Symbol} {cfg : Cfg k Symbol State input}
    {L R pos : ℤ} (hS : InSegment cfg L R) (h : R < pos) :
    collectedInput cfg pos = cfg.inputSymbol :=
  collectedInput_of_lt (by
    obtain ⟨_, _, _, _, _, hiR, _⟩ := hS
    omega)

theorem collectedWork_past_window {input : List Symbol} {cfg : Cfg k Symbol State input}
    {L R pos : ℤ} (hS : InSegment cfg L R) (h : R < pos) (i : Fin k) :
    collectedWork cfg pos i = cfg.workTapeSymbols i :=
  collectedWork_of_lt (by
    obtain ⟨hpos, _, _, _, _, _, _⟩ := hS
    have := hpos i
    omega)

theorem InSegment.le {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    (hS : InSegment cfg L R) : L ≤ R := by
  obtain ⟨_, _, hL0, hnR, _, _, _⟩ := hS
  omega

theorem InSegment.lt {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    (hS : InSegment cfg L R) : L < R := by
  obtain ⟨_, _, hL0, hnR, _, _, _⟩ := hS
  omega

theorem cycleCell_rightMark {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R z : ℤ) :
    (cycleCell input cfg L R z).rightMark = true ↔ z = R := by
  simp [cycleCell]

theorem cycleCell_leftMark {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R z : ℤ) :
    (cycleCell input cfg L R z).leftMark = true ↔ z = L := by
  simp [cycleCell]

theorem cycleCell_ne_blank_of_rightMark {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (h : (cycleCell input cfg L R z).rightMark = true) :
    cycleCell input cfg L R z ≠ blankCell := by
  intro hbl
  have : (blankCell (k := k) (Symbol := Symbol)).rightMark = true := by
    simpa [hbl] using h
  simp [blankCell] at this

theorem RepresentsTape_readCell {input : List Symbol} {cfg : Cfg k Symbol State input}
    {L R : ℤ} {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsTape cfg L R tape pos) :
    readCell tape.head = cycleCell input cfg L R pos := by
  rw [RepresentsTape_head h, readCell_packCell]

theorem collectOn_q (s : SimState k Symbol State) (c : SimCell k Symbol) :
    (collectOn s c).q = s.q :=
  rfl

theorem collectOn_phase (s : SimState k Symbol State) (c : SimCell k Symbol) :
    (collectOn s c).phase = s.phase :=
  rfl

theorem collectOn_input_cycle {input : List Symbol} {cfg : Cfg k Symbol State input}
    (s : SimState k Symbol State) (L R pos : ℤ)
    (hin : s.inputSym = collectedInput cfg pos) :
    (collectOn s (cycleCell input cfg L R pos)).inputSym =
      collectedInput cfg (pos + 1) := by
  unfold collectOn
  simp only
  by_cases hpos : pos = (cfg.inputPos : ℤ)
  · have hhead : (cycleCell input cfg L R pos).inputHead = true := by
      simp [cycleCell, hpos]
    have hlt : (cfg.inputPos : ℤ) < pos + 1 := by omega
    simp [hhead, cycleCell, collectedInput, hlt, hpos, inputSymbol_eq_inputAt]
  · have hhead : (cycleCell input cfg L R pos).inputHead = false := by
      simp [cycleCell, hpos]
    simp [hhead, hin]
    by_cases hlt : (cfg.inputPos : ℤ) < pos
    · have hlt' : (cfg.inputPos : ℤ) < pos + 1 := by omega
      simp [collectedInput, hlt, hlt']
    · have hlt' : ¬ (cfg.inputPos : ℤ) < pos + 1 := by omega
      simp [collectedInput, hlt, hlt']

theorem collectOn_work_cycle {input : List Symbol} {cfg : Cfg k Symbol State input}
    (s : SimState k Symbol State) (L R pos : ℤ) (i : Fin k)
    (hw : s.workSyms i = collectedWork cfg pos i) :
    (collectOn s (cycleCell input cfg L R pos)).workSyms i =
      collectedWork cfg (pos + 1) i := by
  unfold collectOn
  simp only
  by_cases hpos : cfg.workTapePos i = pos
  · have hhead : (cycleCell input cfg L R pos).work.heads i = true := by
      simp [cycleCell, encodeColumn, hpos]
    have hlt : cfg.workTapePos i < pos + 1 := by omega
    simp [hhead, cycleCell, encodeColumn, collectedWork, hlt, hpos,
      Cfg.workTapeSymbols]
  · have hhead : (cycleCell input cfg L R pos).work.heads i = false := by
      simp [cycleCell, encodeColumn, hpos]
    simp [hhead, hw]
    by_cases hlt : cfg.workTapePos i < pos
    · have hlt' : cfg.workTapePos i < pos + 1 := by omega
      simp [collectedWork, hlt, hlt']
    · have hlt' : ¬ cfg.workTapePos i < pos + 1 := by omega
      simp [collectedWork, hlt, hlt']

theorem collectOn_cycle_input {input : List Symbol} {cfg : Cfg k Symbol State input}
    (s : SimState k Symbol State) (L R pos : ℤ)
    (hin : s.inputSym = collectedInput cfg pos) :
    (collectOn s (cycleCell input cfg L R pos)).inputSym =
      collectedInput cfg (pos + 1) :=
  collectOn_input_cycle s L R pos hin

theorem SimState.ext' {s₁ s₂ : SimState k Symbol State}
    (hphase : s₁.phase = s₂.phase) (hq : s₁.q = s₂.q)
    (hin : s₁.inputSym = s₂.inputSym) (hw : s₁.workSyms = s₂.workSyms)
    (hact : s₁.action = s₂.action) (hpi : s₁.pendInput = s₂.pendInput)
    (hpw : s₁.pendWork = s₂.pendWork) (hao : s₁.afterOrigin = s₂.afterOrigin)
    (hop : s₁.outputPlaced = s₂.outputPlaced) : s₁ = s₂ := by
  cases s₁; cases s₂; simp_all

theorem toNat_sub_one {z : ℤ} (h : 1 ≤ z) : (z - 1).toNat = z.toNat - 1 := by
  have hz : 0 ≤ z := by omega
  have hz1 : 0 ≤ z - 1 := by omega
  apply Nat.cast_injective (R := ℤ)
  rw [Int.toNat_of_nonneg hz1, Nat.cast_sub, Int.toNat_of_nonneg hz]
  · omega
  · exact le_toNat_of_le hz (by omega)

/-! ### One simulator step of the collect pass -/

variable [Inhabited Symbol] [Fintype Symbol] [DecidableEq State] [Fintype State]

theorem simTr_collect_of_not_right (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .collect) (hr : (readCell cell).rightMark = false) :
    simTr tm s cell =
      (⟨packCell (readCell cell), some Dir.right⟩,
        some { collectOn s (readCell cell) with phase := .collect }) := by
  unfold simTr
  rw [hp]
  simp [hr]

theorem simTr_collect_of_right (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (q : State) (hp : s.phase = .collect)
    (hr : (readCell cell).rightMark = true) (hq : s.q = some q) :
    simTr tm s cell =
      (⟨packCell (readCell cell), none⟩,
        some { collectOn s (readCell cell) with
          phase := .updL
          action := tm.tr q (collectOn s (readCell cell)).inputSym
            (collectOn s (readCell cell)).workSyms
          pendInput := false
          pendWork := fun _ => false
          afterOrigin := false
          outputPlaced := false }) := by
  unfold simTr
  rw [hp]
  simp [hr, collectOn_q, hq]

/-- Mid-window collect step: record any heads at `pos` and move right. -/
theorem collect_step_mid (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R) (hRep : RepresentsTape cfg L R tape pos)
    (hp : s.phase = .collect)
    (hin : s.inputSym = collectedInput cfg pos)
    (hw : ∀ i, s.workSyms i = collectedWork cfg pos i)
    (hpos : L ≤ pos) (hposR : pos < R) :
    let c := cycleCell input cfg L R pos
    let s' := collectOn s c
    let tape' := (tape.write (packCell c)).optionMove (some Dir.right)
    (toSingleTapeTM tm).step ⟨some s, tape⟩ =
        some ⟨some { s' with phase := .collect }, tape'⟩ ∧
      RepresentsTape cfg L R tape' (pos + 1) ∧
      s'.inputSym = collectedInput cfg (pos + 1) ∧
      (∀ i, s'.workSyms i = collectedWork cfg (pos + 1) i) ∧
      s'.q = s.q ∧
      s'.phase = s.phase := by
  intro c s' tape'
  have hread : readCell tape.head = c := RepresentsTape_readCell hRep
  have hr : c.rightMark = false := by
    change decide (pos = R) = false
    exact decide_eq_false (by omega)
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ =
        some ⟨some { s' with phase := .collect }, tape'⟩ := by
    rw [step_apply_simTr, simTr_collect_of_not_right tm s tape.head hp (by simpa [hread] using hr)]
    simp [hread, s', tape']
    rfl
  refine ⟨hstep, ?_, ?_, ?_, collectOn_q s c, collectOn_phase s c⟩
  · simpa [tape', c] using RepresentsTape_write_moveRight (cfg := cfg) (L := L) (R := R) hRep
  · exact collectOn_input_cycle s L R pos hin
  · intro i
    exact collectOn_work_cycle s L R pos i (hw i)

/-- Last collect step, at the right mark: compute the official action and
stay in place so the `updL` pass still visits column `R`. -/
theorem collect_step_right (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State} {q : State}
    (hS : InSegment cfg L R) (hRep : RepresentsTape cfg L R tape R)
    (hp : s.phase = .collect) (hq : s.q = some q)
    (hin : s.inputSym = collectedInput cfg R)
    (hw : ∀ i, s.workSyms i = collectedWork cfg R i) :
    let c := cycleCell input cfg L R R
    let s' := collectOn s c
    let tape' := (tape.write (packCell c)).optionMove none
    let sU : SimState k Symbol State :=
      { s' with
        phase := .updL
        action := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
        pendInput := false
        pendWork := fun _ => false
        afterOrigin := false
        outputPlaced := false }
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some sU, tape'⟩ ∧
      RepresentsTape cfg L R tape' R ∧
      s'.inputSym = cfg.inputSymbol ∧
      s'.workSyms = cfg.workTapeSymbols ∧
      s'.q = some q := by
  intro c s' tape' sU
  have hread : readCell tape.head = c := RepresentsTape_readCell hRep
  have hr : c.rightMark = true := (cycleCell_rightMark cfg L R R).mpr rfl
  have hin' : s'.inputSym = collectedInput cfg (R + 1) :=
    collectOn_input_cycle s L R R hin
  have hw' : ∀ i, s'.workSyms i = collectedWork cfg (R + 1) i := fun i =>
    collectOn_work_cycle s L R R i (hw i)
  have hinS : s'.inputSym = cfg.inputSymbol := by
    rw [hin', collectedInput_past_window hS (by omega)]
  have hwS : s'.workSyms = cfg.workTapeSymbols := by
    funext i
    rw [hw' i, collectedWork_past_window hS (by omega)]
  have hact :
      tm.tr q s'.inputSym s'.workSyms = tm.tr q cfg.inputSymbol cfg.workTapeSymbols := by
    rw [hinS, hwS]
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some sU, tape'⟩ := by
    rw [step_apply_simTr, simTr_collect_of_right tm s tape.head q hp
      (by simpa [hread] using hr) hq]
    simp [hread, s', tape', sU, hact]
    rfl
  refine ⟨hstep, ?_, hinS, hwS, ?_⟩
  · simpa [tape', c] using RepresentsTape_write_optionMove_none (cfg := cfg) (L := L) (R := R) hRep
  · rw [collectOn_q, hq]

/-- Control state reached at the end of a collect pass. -/
noncomputable def collectEndState (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (q : State)
    (s : SimState k Symbol State) : SimState k Symbol State :=
  { s with
    phase := .updL
    q := some q
    inputSym := cfg.inputSymbol
    workSyms := cfg.workTapeSymbols
    action := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    pendInput := false
    pendWork := fun _ => false
    afterOrigin := false
    outputPlaced := false }

/-- From a collect state at position `pos`, with symbols already collected
to the left of `pos`, the simulator reaches `updL` still at `R` in
`(R - pos).toNat + 1` steps, having computed the official action. -/
theorem collect_pass_from (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State} {q : State}
    (hS : InSegment cfg L R) (hRep : RepresentsTape cfg L R tape pos)
    (hp : s.phase = .collect) (hq : s.q = some q)
    (hin : s.inputSym = collectedInput cfg pos)
    (hw : ∀ i, s.workSyms i = collectedWork cfg pos i)
    (hpos : L ≤ pos) (hposR : pos ≤ R) :
    ∃ tape', RepresentsTape cfg L R tape' R ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some (collectEndState tm cfg q s), tape'⟩
        ((R - pos).toNat + 1) := by
  induction hn : (R - pos).toNat generalizing pos tape s with
  | zero =>
    have hposEq : pos = R := by omega
    cases hposEq
    obtain ⟨hstep, hRep', hinS, hwS, hq'⟩ :=
      collect_step_right (tm := tm) (cfg := cfg) hS hRep hp hq hin hw
    have hsU :
        { phase := SimPhase.updL,
          q := (collectOn s (cycleCell input cfg L R R)).q,
          inputSym := (collectOn s (cycleCell input cfg L R R)).inputSym,
          workSyms := (collectOn s (cycleCell input cfg L R R)).workSyms,
          action := tm.tr q cfg.inputSymbol cfg.workTapeSymbols,
          pendInput := false,
          pendWork := fun _ => false,
          afterOrigin := false,
          outputPlaced := false } =
          collectEndState tm cfg q s := by
      apply SimState.ext' <;> first | exact hq' | exact hinS | exact hwS | rfl
    refine ⟨_, hRep', RelatesWithinSteps.single ?_⟩
    rw [← hsU]
    exact hstep
  | succ n ih =>
    have hlt : pos < R := by omega
    obtain ⟨hstep, hRep', hin', hw', hq', hph'⟩ :=
      collect_step_mid (tm := tm) (cfg := cfg) hS hRep hp hin hw hpos hlt
    have hnat : (R - (pos + 1)).toNat = n := by
      have hsub : R - (pos + 1) = (R - pos) - 1 := by ring
      rw [hsub, toNat_sub_one (by omega), hn]
      simp
    obtain ⟨tape'', hRep'', hrel⟩ :=
      ih (tape := (tape.write (packCell (cycleCell input cfg L R pos))).optionMove
        (some Dir.right))
        (s := { collectOn s (cycleCell input cfg L R pos) with phase := .collect })
        (pos := pos + 1) hRep' (by simp) (by
          simpa [collectOn_q] using hq) hin' hw' (by omega) (by omega) hnat
    refine ⟨tape'', hRep'', ?_⟩
    have hfirst : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩
        ⟨some { collectOn s (cycleCell input cfg L R pos) with phase := .collect },
          (tape.write (packCell (cycleCell input cfg L R pos))).optionMove (some Dir.right)⟩
        1 :=
      RelatesWithinSteps.single hstep
    have hend : collectEndState tm cfg q
        { collectOn s (cycleCell input cfg L R pos) with phase := .collect } =
        collectEndState tm cfg q s := by
      cases s
      simp [collectEndState, collectOn]
    rw [hend] at hrel
    have hsum := RelatesWithinSteps.trans hfirst hrel
    have hbound : 1 + (n + 1) = n + 1 + 1 := by omega
    rwa [hbound] at hsum

/-- Full collect pass, starting at the left mark with empty collected
symbols. -/
theorem collect_pass (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {s : SimState k Symbol State} {q : State}
    (hS : InSegment cfg L R) (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .collect) (hq : s.q = some q)
    (hin : s.inputSym = none) (hw : s.workSyms = fun _ => none) :
    ∃ tape', RepresentsTape cfg L R tape' R ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some (collectEndState tm cfg q s), tape'⟩
        ((R - L).toNat + 1) := by
  have hw' : ∀ i, s.workSyms i = collectedWork cfg L i := by
    intro i
    simp [hw, collectedWork_leftMark hS i]
  exact collect_pass_from tm hS hRep hp hq
    (hin.trans (collectedInput_leftMark hS).symm) hw' le_rfl hS.le

/-! ### Left-update cells and the mid-pass tape relation -/

/-- Work-tape symbol at `z` after the official write of `act`, if any. -/
def wroteWork {input : List Symbol} (cfg : Cfg k Symbol State input)
    (act : Action k Symbol State) (z : ℤ) (i : Fin k) : Option Symbol :=
  if cfg.workTapePos i = z then
    match (act.workTapes i).1 with
    | none => cfg.workTapes i z
    | some sym => sym
  else cfg.workTapes i z

/-- New input-head mark placed during `updL` at column `z`: a stay
(including a clamped official input move) or a left move from `z + 1`. -/
def newInputHeadMark {input : List Symbol} (cfg : Cfg k Symbol State input)
    (act : Action k Symbol State) (z : ℤ) : Bool :=
  (decide (z = (cfg.inputPos : ℤ)) &&
      (decide (act.inputTape = 0) ||
        (decide (act.inputTape = .neg) && decide (z = 0)) ||
        (decide (act.inputTape = .pos) &&
          decide (z = (input.length : ℤ) + 1)))) ||
    (decide (z + 1 = (cfg.inputPos : ℤ)) &&
      decide (act.inputTape = .neg) && decide (z + 1 ≠ 0))

/-- New work-head mark placed during `updL` at column `z` on track `i`. -/
def newWorkHeadMark {input : List Symbol} (cfg : Cfg k Symbol State input)
    (act : Action k Symbol State) (z : ℤ) (i : Fin k) : Bool :=
  (decide (cfg.workTapePos i = z) && decide ((act.workTapes i).2 = 0)) ||
    (decide (cfg.workTapePos i = z + 1) && decide ((act.workTapes i).2 = .neg))

/-- Ideal cell after the left-update pass, before any left expansion and
before the right-update promotion. Old head marks are still present. -/
def updLCell {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) (act : Action k Symbol State) (z : ℤ) : SimCell k Symbol :=
  { cycleCell input cfg L R z with
    work := ⟨fun i => wroteWork cfg act z i,
      (cycleCell input cfg L R z).work.heads⟩
    inputHeadNew := newInputHeadMark cfg act z
    workHeadsNew := fun i => newWorkHeadMark cfg act z i }

/-- Tape during `updL`: columns strictly to the right of `pos`, up to `R`,
have already been updated; the rest is still the between-cycle layout. -/
def RepresentsUpdL {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) (act : Action k Symbol State)
    (tape : BiTape (SimCell k Symbol)) (pos : ℤ) : Prop :=
  ∀ z, tapeAt tape pos z =
    packCell (if pos < z ∧ z ≤ R then updLCell cfg L R act z
              else cycleCell input cfg L R z)

theorem RepresentsUpdL_of_RepresentsTape {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (hRep : RepresentsTape cfg L R tape pos) (hpos : R ≤ pos) :
    RepresentsUpdL cfg L R act tape pos := by
  intro z
  have : ¬ (pos < z ∧ z ≤ R) := by omega
  simp [this]
  exact hRep z

theorem RepresentsUpdL_readCell {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsUpdL cfg L R act tape pos) (hpos : pos ≤ R) :
    readCell tape.head = cycleCell input cfg L R pos := by
  have hhead := h pos
  have : ¬ (pos < pos ∧ pos ≤ R) := by omega
  simp [this] at hhead
  rw [← tapeAt_at_pos, hhead, readCell_packCell]

theorem applyWrites_cycle {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (z : ℤ) :
    applyWrites (cycleCell input cfg L R z) act =
      { cycleCell input cfg L R z with
        work := ⟨fun i => wroteWork cfg act z i,
          (cycleCell input cfg L R z).work.heads⟩ } := by
  apply SimCell.ext'
  · rfl
  · apply TrackCell.ext'
    · funext i
      unfold applyWrites wroteWork
      simp [cycleCell, encodeColumn]
      split_ifs with hpos
      · cases hwrite : (act.workTapes i).1 <;> simp [wroteWork, hpos, hwrite]
      · simp [wroteWork, hpos]
    · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem pendLeftInput_cycle {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (z : ℤ) :
    pendLeftInput (cycleCell input cfg L R z) act =
      (decide (z = (cfg.inputPos : ℤ)) &&
        decide (act.inputTape = .neg) && decide (z ≠ 0)) := by
  simp [pendLeftInput, cycleCell, Bool.and_comm, Bool.and_left_comm]

theorem pendLeftWork_cycle {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (z : ℤ) (i : Fin k) :
    pendLeftWork (cycleCell input cfg L R z) act i =
      (decide (cfg.workTapePos i = z) &&
        decide ((act.workTapes i).2 = .neg)) := by
  simp [pendLeftWork, cycleCell, encodeColumn]

theorem placePending_updL {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (s : SimState k Symbol State) (z : ℤ)
    (c : SimCell k Symbol)
    (hw : c.work.heads = (cycleCell input cfg L R z).work.heads)
    (hih : c.inputHead = (cycleCell input cfg L R z).inputHead)
    (hinew : c.inputHeadNew = false)
    (hwnew : c.workHeadsNew = fun _ => false)
    (hpi : s.pendInput =
      pendLeftInput (cycleCell input cfg L R (z + 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendLeftWork (cycleCell input cfg L R (z + 1)) act i) :
    (placePending c s).inputHeadNew =
      (decide (z + 1 = (cfg.inputPos : ℤ)) &&
        decide (act.inputTape = .neg) && decide (z + 1 ≠ 0)) ∧
    (∀ i, (placePending c s).workHeadsNew i =
      (decide (cfg.workTapePos i = z + 1) &&
        decide ((act.workTapes i).2 = .neg))) := by
  constructor
  · simp [placePending, hinew, hpi, pendLeftInput_cycle]
  · intro i
    simp [placePending, hwnew, hpw i, pendLeftWork_cycle]

/-- At the official input-head position, `inputAt` is a blank away from
the origin exactly on the right input boundary. -/
theorem inputAt_isNone_at_inputPos {input : List Symbol}
    (cfg : Cfg k Symbol State input) :
    ((inputAt input (cfg.inputPos : ℤ)).isNone &&
        !decide ((cfg.inputPos : ℤ) = 0)) =
      decide ((cfg.inputPos : ℤ) = (input.length : ℤ) + 1) := by
  by_cases h0 : (cfg.inputPos : ℤ) = 0
  · have hne : ¬ (0 : ℤ) = (input.length : ℤ) + 1 := by omega
    simp [h0, inputAt_of_nonpos le_rfl, hne]
  · by_cases hR : (cfg.inputPos : ℤ) = (input.length : ℤ) + 1
    · have hne : ¬ (input.length : ℤ) + 1 = 0 := by omega
      simp [hR, inputAt_of_ge le_rfl, hne]
    · have hp : 1 ≤ cfg.inputPos.val := by
        have : (cfg.inputPos : ℤ) ≠ 0 := h0
        have : 0 ≤ (cfg.inputPos : ℤ) := Int.natCast_nonneg _
        omega
      have hle : cfg.inputPos.val ≤ input.length := by
        have := cfg.inputPos.isLt
        have : (cfg.inputPos : ℤ) ≠ (input.length : ℤ) + 1 := hR
        omega
      have hin := inputAt_of_mem input ⟨hp, hle⟩
      have hget : input[cfg.inputPos.val - 1]? =
          some (input[cfg.inputPos.val - 1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have hnone : (inputAt input (cfg.inputPos : ℤ)).isNone = false := by
        rw [hin, hget]
        rfl
      have hz0 : (!decide ((cfg.inputPos : ℤ) = 0)) = true := by
        rw [decide_eq_false h0]; rfl
      have hdec : decide ((cfg.inputPos : ℤ) = (input.length : ℤ) + 1) = false :=
        decide_eq_false hR
      rw [hnone, hz0, hdec]
      rfl

theorem placeStayMarks_input (c : SimCell k Symbol) (act : Action k Symbol State) :
    (placeStayMarks c act).inputHeadNew =
      (c.inputHeadNew ||
        (c.inputHead &&
          (decide (act.inputTape = 0) ||
            (decide (act.inputTape = .neg) && c.origin) ||
            (decide (act.inputTape = .pos) && c.input.isNone && !c.origin)))) :=
  rfl

theorem placeStayMarks_work (c : SimCell k Symbol) (act : Action k Symbol State)
    (i : Fin k) :
    (placeStayMarks c act).workHeadsNew i =
      (c.workHeadsNew i ||
        (c.work.heads i && decide ((act.workTapes i).2 = 0))) :=
  rfl

/-- Applying writes, pending left-marks from `z+1`, and stay-marks at `z`
produces the ideal `updL` cell. -/
theorem updL_apply_eq {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) (act : Action k Symbol State) (s : SimState k Symbol State)
    (z : ℤ)
    (hpi : s.pendInput =
      pendLeftInput (cycleCell input cfg L R (z + 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendLeftWork (cycleCell input cfg L R (z + 1)) act i) :
    placeStayMarks (placePending (applyWrites (cycleCell input cfg L R z) act) s) act =
      updLCell cfg L R act z := by
  rw [applyWrites_cycle]
  set c0 : SimCell k Symbol :=
    { cycleCell input cfg L R z with
      work := ⟨fun i => wroteWork cfg act z i,
        (cycleCell input cfg L R z).work.heads⟩ }
  apply SimCell.ext'
  · rfl
  · apply TrackCell.ext' <;> rfl
  · rfl
  · rfl
  · have hinew0 : c0.inputHeadNew = false := by simp [c0, cycleCell]
    have hhead : c0.inputHead = decide (z = (cfg.inputPos : ℤ)) := by
      simp [c0, cycleCell]
    have horig : c0.origin = decide (z = 0) := by simp [c0, cycleCell]
    have hinp : c0.input = inputAt input z := by simp [c0, cycleCell]
    rw [placeStayMarks_input, placePending]
    simp only [hinew0, hhead, horig, hinp, hpi, Bool.false_or]
    rw [pendLeftInput_cycle, updLCell, newInputHeadMark]
    by_cases hz : z = (cfg.inputPos : ℤ)
    · have hnone :
          ((inputAt input z).isNone && !decide (z = 0)) =
            decide (z = (input.length : ℤ) + 1) := by
        simpa [hz] using inputAt_isNone_at_inputPos cfg
      simp [hz]
      -- The first two disjuncts already match; only the clamped right
      -- move needs `hnone`. `&&` is left-associative.
      apply congrArg₂ (·||·)
      · rfl
      · have hz0 : decide (z = 0) = decide (cfg.inputPos = 0) := by
          simp [hz]
        have hcluster :
            ((inputAt input (cfg.inputPos : ℤ)).isNone &&
              !decide (cfg.inputPos = 0)) =
              decide ((cfg.inputPos : ℤ) = (input.length : ℤ) + 1) := by
          simpa [hz, hz0] using hnone
        rw [Bool.and_assoc, hcluster]
    · simp [hz]
  · rfl
  · rfl
  · rfl
  · funext i
    have hw0 : c0.workHeadsNew i = false := by simp [c0, cycleCell]
    have hwh : c0.work.heads i = decide (cfg.workTapePos i = z) := by
      simp [c0, cycleCell, encodeColumn]
    rw [placeStayMarks_work, placePending]
    simp only [hw0, hwh, hpw i, Bool.false_or]
    simp [pendLeftWork_cycle, updLCell, newWorkHeadMark]
    ac_rfl

theorem RepresentsUpdL_write_moveLeft {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsUpdL cfg L R act tape pos) (hpos : pos ≤ R) :
    RepresentsUpdL cfg L R act
      ((tape.write (packCell (updLCell cfg L R act pos))).optionMove (some Dir.left))
      (pos - 1) := by
  intro z
  rw [tapeAt_write_optionMove_left, h z]
  by_cases hz : z = pos
  · simp [hz]
    have hfalse : ¬ (pos < pos ∧ pos ≤ R) := by omega
    have htrue : pos - 1 < pos ∧ pos ≤ R := by omega
    simp [hfalse, htrue]
  · have hiff : (pos - 1 < z ∧ z ≤ R) ↔ (pos < z ∧ z ≤ R) := by omega
    simp [hz, hiff]

/-! ### Official input-head clamp, matched by the simulator -/

/-- The official input head stays inside `[0, n+1]`. This is
`val_moveInputPos_eq` from
`Cslib.Computability.Machines.Turing.MultiTape.Configuration`. -/
theorem official_moveInputPos_clamped {n : ℕ} (pos : Fin (n + 2)) (m : SignType) :
    ((moveInputPos pos m).val : ℤ) =
      min ((n : ℤ) + 1) (max 0 ((pos.val : ℤ) + (m.cast : ℤ))) :=
  val_moveInputPos_eq pos m

theorem atInputLeftBound_cycleCell {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R z : ℤ) :
    atInputLeftBound (cycleCell input cfg L R z) = true ↔
      z = (cfg.inputPos : ℤ) ∧ z = 0 := by
  simp [atInputLeftBound, cycleCell]

theorem official_left_boundary_stays (n : ℕ) :
    moveInputPos (0 : Fin (n + 2)) SignType.neg = 0 :=
  moveInputPos_leftBoundary

theorem official_right_boundary_stays (n : ℕ) :
    moveInputPos (⟨n + 1, by omega⟩ : Fin (n + 2)) SignType.pos =
      ⟨n + 1, by omega⟩ :=
  moveInputPos_rightBoundary

/-! ### Left-update transition unfolding -/

theorem anyTrue_eq_true_iff (p : Fin k → Bool) :
    anyTrue p = true ↔ ∃ i, p i = true := by
  simp [anyTrue, List.any_eq_true, List.mem_finRange]

theorem anyPend_eq_true_iff (p : Fin k → Bool) (b : Bool) :
    anyPend p b = true ↔ b = true ∨ ∃ i, p i = true := by
  simp [anyPend, Bool.or_eq_true, anyTrue_eq_true_iff]

theorem anyPend_eq_false_imp {p : Fin k → Bool} {b : Bool}
    (h : anyPend p b = false) : b = false ∧ ∀ i, p i = false := by
  have hnt : ¬ (b = true ∨ ∃ i, p i = true) := by
    intro hx
    have : anyPend p b = true := (anyPend_eq_true_iff p b).mpr hx
    exact Bool.false_ne_true (h.symm.trans this)
  constructor
  · cases b with
    | false => rfl
    | true => exact (hnt (Or.inl rfl)).elim
  · intro i
    cases hi : p i with
    | false => rfl
    | true => exact (hnt (Or.inr ⟨i, hi⟩)).elim

theorem pendLeftInput_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (act : Action k Symbol State)
    (hS : InSegment cfg L R) (h : R < z) :
    pendLeftInput (cycleCell input cfg L R z) act = false := by
  have hne : z ≠ (cfg.inputPos : ℤ) := by
    obtain ⟨_, _, _, _, _, hiR, _⟩ := hS
    omega
  simp [pendLeftInput, cycleCell, hne]

theorem pendLeftWork_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (act : Action k Symbol State) (i : Fin k)
    (hS : InSegment cfg L R) (h : R < z) :
    pendLeftWork (cycleCell input cfg L R z) act i = false := by
  have hne : cfg.workTapePos i ≠ z := by
    obtain ⟨hpos, _, _, _, _, _, _⟩ := hS
    have := hpos i
    omega
  simp [pendLeftWork, cycleCell, encodeColumn, hne]

theorem simTr_updL_of_not_left (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .updL) (hl : (readCell cell).leftMark = false) :
    let c := readCell cell
    let c1 := placeStayMarks (placePending (applyWrites c s.action) s) s.action
    let pendI := pendLeftInput c s.action
    let pendW := fun i => pendLeftWork c s.action i
    simTr tm s cell =
      (⟨packCell c1, some Dir.left⟩,
        some { s with
          phase := .updL
          pendInput := pendI
          pendWork := pendW }) := by
  intro c c1 pendI pendW
  unfold simTr
  rw [hp]
  simp [hl, c, c1, pendI, pendW]

theorem simTr_updL_of_left_noexpand (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .updL) (hl : (readCell cell).leftMark = true)
    (hn : anyPend (fun i => pendLeftWork (readCell cell) s.action i)
      (pendLeftInput (readCell cell) s.action) = false) :
    let c := readCell cell
    let c1 := placeStayMarks (placePending (applyWrites c s.action) s) s.action
    simTr tm s cell =
      (⟨packCell c1, none⟩,
        some { s with
          phase := .updR
          pendInput := false
          pendWork := fun _ => false
          afterOrigin := false
          outputPlaced := false }) := by
  intro c c1
  unfold simTr
  rw [hp]
  simp [hl, hn, c, c1]

theorem simTr_updL_of_left_expand (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .updL) (hl : (readCell cell).leftMark = true)
    (he : anyPend (fun i => pendLeftWork (readCell cell) s.action i)
      (pendLeftInput (readCell cell) s.action) = true) :
    let c := readCell cell
    let c1 := placeStayMarks (placePending (applyWrites c s.action) s) s.action
    let pendI := pendLeftInput c s.action
    let pendW := fun i => pendLeftWork c s.action i
    simTr tm s cell =
      (⟨packCell { c1 with leftMark := false }, some Dir.left⟩,
        some { s with
          phase := .expandL
          pendInput := pendI
          pendWork := pendW }) := by
  intro c c1 pendI pendW
  unfold simTr
  rw [hp]
  simp [hl, he, c, c1, pendI, pendW]

theorem simTr_expandL (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .expandL) :
    let cNew : SimCell k Symbol :=
      { blankCell (k := k) (Symbol := Symbol) with
        leftMark := true
        inputHeadNew := s.pendInput
        workHeadsNew := s.pendWork }
    simTr tm s cell =
      (⟨packCell cNew, none⟩,
        some { s with
          phase := .updR
          pendInput := false
          pendWork := fun _ => false
          afterOrigin := false
          outputPlaced := false }) := by
  intro cNew
  unfold simTr
  rw [hp]

/-! ### Mid-window updL step and the completed left-update tape -/

theorem updL_step_mid (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R) (hRep : RepresentsUpdL cfg L R act tape pos)
    (hp : s.phase = .updL) (ha : s.action = act)
    (hpi : s.pendInput =
      pendLeftInput (cycleCell input cfg L R (pos + 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendLeftWork (cycleCell input cfg L R (pos + 1)) act i)
    (hposL : L < pos) (hposR : pos ≤ R) :
    let c := cycleCell input cfg L R pos
    let c1 := updLCell cfg L R act pos
    let tape' := (tape.write (packCell c1)).optionMove (some Dir.left)
    let s' : SimState k Symbol State :=
      { s with
        phase := .updL
        pendInput := pendLeftInput c act
        pendWork := fun i => pendLeftWork c act i }
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      RepresentsUpdL cfg L R act tape' (pos - 1) ∧
      s'.action = act ∧
      s'.q = s.q := by
  intro c c1 tape' s'
  have hread : readCell tape.head = c :=
    RepresentsUpdL_readCell hRep hposR
  have hl : c.leftMark = false := by
    change decide (pos = L) = false
    exact decide_eq_false (by omega)
  have happly :
      placeStayMarks (placePending (applyWrites c act) s) act = c1 :=
    updL_apply_eq cfg L R act s pos hpi hpw
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_updL_of_not_left tm s tape.head hp
      (by simpa [hread] using hl)]
    simp [hread, ha, happly, s', tape']
    rfl
  refine ⟨hstep, ?_, by simp [s', ha], by simp [s']⟩
  simpa [tape', c1] using
    RepresentsUpdL_write_moveLeft (cfg := cfg) (L := L) (R := R) (act := act)
      hRep hposR

/-- Off the current window, and when no official head leaves `L` to the
left, `updLCell` agrees with the between-cycle cell. -/
theorem updLCell_eq_cycleCell_offwindow {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    {act : Action k Symbol State}
    (hS : InSegment cfg L R)
    (hn : anyPend (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
      (pendLeftInput (cycleCell input cfg L R L) act) = false)
    (hz : ¬ (L ≤ z ∧ z ≤ R)) :
    updLCell cfg L R act z = cycleCell input cfg L R z := by
  obtain ⟨hpos, _, hL0, hnR, hiL, hiR, _⟩ := hS
  apply SimCell.ext'
  · rfl
  · apply TrackCell.ext'
    · funext i
      have hne : cfg.workTapePos i ≠ z := by
        have := hpos i
        omega
      simp [updLCell, wroteWork, hne, cycleCell, encodeColumn]
    · rfl
  · rfl
  · rfl
  · have hstay : z ≠ (cfg.inputPos : ℤ) := by omega
    have hnew : newInputHeadMark cfg act z = false := by
      simp only [newInputHeadMark]
      by_cases hleft : z + 1 = (cfg.inputPos : ℤ)
      · have hz1 : z + 1 = L := by omega
        have hfalse : pendLeftInput (cycleCell input cfg L R L) act = false :=
          (anyPend_eq_false_imp hn).1
        have hpend :
            pendLeftInput (cycleCell input cfg L R (z + 1)) act = false := by
          rw [hz1]; exact hfalse
        have : (decide (z + 1 = (cfg.inputPos : ℤ)) &&
            decide (act.inputTape = SignType.neg) &&
            decide (z + 1 ≠ 0)) = false := by
          simpa [pendLeftInput_cycle] using hpend
        simp only [newInputHeadMark, hstay, Bool.false_and, Bool.false_or]
        exact this
      · simp [newInputHeadMark, hstay, hleft]
    simp [updLCell, cycleCell, hnew]
  · have : z ≠ L := by omega
    simp [updLCell, cycleCell, this]
  · have : z ≠ R := by omega
    simp [updLCell, cycleCell, this]
  · have : z ≠ 0 := by omega
    simp [updLCell, cycleCell, this]
  · funext i
    have hnew : newWorkHeadMark cfg act z i = false := by
      simp only [newWorkHeadMark]
      have hs : cfg.workTapePos i ≠ z := by
        have := hpos i
        omega
      by_cases hlft : cfg.workTapePos i = z + 1
      · have hz1 : z + 1 = L := by
          have := hpos i
          omega
        have hfalse : pendLeftWork (cycleCell input cfg L R L) act i = false :=
          (anyPend_eq_false_imp hn).2 i
        have hpend :
            pendLeftWork (cycleCell input cfg L R (z + 1)) act i = false := by
          rw [hz1]; exact hfalse
        have : (decide (cfg.workTapePos i = z + 1) &&
            decide ((act.workTapes i).2 = SignType.neg)) = false := by
          simpa [pendLeftWork_cycle] using hpend
        simp only [newWorkHeadMark, hs, Bool.false_and, Bool.false_or]
        exact this
      · simp [newWorkHeadMark, hs, hlft]
    simp [updLCell, cycleCell, hnew]

def updLEndState (s : SimState k Symbol State) : SimState k Symbol State :=
  { s with
    phase := .updR
    pendInput := false
    pendWork := fun _ => false
    afterOrigin := false
    outputPlaced := false }

/-- Ideal cell after the whole left-update pass, including an optional
left expansion at `L - 1`. -/
def updLFinalCell {input : List Symbol} (expand : Bool)
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) : SimCell k Symbol :=
  if expand && decide (z = L - 1) then
    { updLCell cfg L R act z with leftMark := true }
  else if expand && decide (z = L) then
    { updLCell cfg L R act z with leftMark := false }
  else
    updLCell cfg L R act z

def RepresentsAfterUpdL {input : List Symbol} (expand : Bool)
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (tape : BiTape (SimCell k Symbol)) (pos : ℤ) : Prop :=
  ∀ z, tapeAt tape pos z = packCell (updLFinalCell expand cfg L R act z)

theorem RepresentsAfterUpdL_noexpand_of_last {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)}
    (hS : InSegment cfg L R)
    (hRep : RepresentsUpdL cfg L R act tape L)
    (hn : anyPend (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
      (pendLeftInput (cycleCell input cfg L R L) act) = false) :
    RepresentsAfterUpdL false cfg L R act
      ((tape.write (packCell (updLCell cfg L R act L))).optionMove none) L := by
  intro z
  rw [tapeAt_write_optionMove_none, hRep z]
  by_cases hzL : z = L
  · simp [hzL, updLFinalCell]
  · simp [hzL, updLFinalCell]
    by_cases hin : L < z ∧ z ≤ R
    · simp [hin]
    · have hoff : ¬ (L ≤ z ∧ z ≤ R) := by omega
      simp [hin, updLCell_eq_cycleCell_offwindow hS hn hoff]

theorem updL_step_left_noexpand (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R) (hRep : RepresentsUpdL cfg L R act tape L)
    (hp : s.phase = .updL) (ha : s.action = act)
    (hpi : s.pendInput =
      pendLeftInput (cycleCell input cfg L R (L + 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendLeftWork (cycleCell input cfg L R (L + 1)) act i)
    (hn : anyPend (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
      (pendLeftInput (cycleCell input cfg L R L) act) = false) :
    let c1 := updLCell cfg L R act L
    let tape' := (tape.write (packCell c1)).optionMove none
    (toSingleTapeTM tm).step ⟨some s, tape⟩ =
        some ⟨some (updLEndState s), tape'⟩ ∧
      RepresentsAfterUpdL false cfg L R act tape' L ∧
      (updLEndState s).action = act := by
  intro c1 tape'
  have hLR : L ≤ R := hS.le
  have hread : readCell tape.head = cycleCell input cfg L R L :=
    RepresentsUpdL_readCell hRep hLR
  have hl : (cycleCell input cfg L R L).leftMark = true :=
    (cycleCell_leftMark cfg L R L).mpr rfl
  have happly :
      placeStayMarks (placePending
        (applyWrites (cycleCell input cfg L R L) act) s) act = c1 :=
    updL_apply_eq cfg L R act s L hpi hpw
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ =
        some ⟨some (updLEndState s), tape'⟩ := by
    rw [step_apply_simTr, simTr_updL_of_left_noexpand tm s tape.head hp
      (by simpa [hread] using hl) (by simpa [hread, ha] using hn)]
    simp [hread, ha, happly, tape', updLEndState]
    rfl
  exact ⟨hstep, RepresentsAfterUpdL_noexpand_of_last hS hRep hn,
    by simp [updLEndState, ha]⟩

/-- The expand-L payload is the off-window `updLCell` at `L-1` with the
left mark set. -/
theorem expandLCell_eq {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    {s : SimState k Symbol State}
    (hpi : s.pendInput = pendLeftInput (cycleCell input cfg L R L) act)
    (hpw : ∀ i, s.pendWork i =
      pendLeftWork (cycleCell input cfg L R L) act i)
    (hS : InSegment cfg L R) :
    { blankCell (k := k) (Symbol := Symbol) with
        leftMark := true
        inputHeadNew := s.pendInput
        workHeadsNew := s.pendWork } =
      { updLCell cfg L R act (L - 1) with leftMark := true } := by
  have hblank : cycleCell input cfg L R (L - 1) = blankCell :=
    cycleCell_blank_outside hS (Or.inl (by omega))
  obtain ⟨hpos, hused, hL0, hnR, hiL, hiR, _⟩ := hS
  have hnone : ∀ i, cfg.workTapes i (L - 1) = none := by
    intro i
    by_contra h
    have := hused i (L - 1) h
    omega
  have hstay : L - 1 ≠ (cfg.inputPos : ℤ) := by omega
  have hheads : ∀ i, cfg.workTapePos i ≠ L - 1 := by
    intro i
    have := hpos i
    omega
  have hin :
      newInputHeadMark cfg act (L - 1) =
        pendLeftInput (cycleCell input cfg L R L) act := by
    have hz : (L - 1 + 1) = L := by omega
    have hs : decide (L - 1 = (cfg.inputPos : ℤ)) = false :=
      decide_eq_false hstay
    simp only [newInputHeadMark, pendLeftInput_cycle, hs, hz, Bool.false_and,
      Bool.false_or]
  have hw :
      ∀ i, newWorkHeadMark cfg act (L - 1) i =
        pendLeftWork (cycleCell input cfg L R L) act i := by
    intro i
    have hz : (L - 1 + 1) = L := by omega
    have hs : decide (cfg.workTapePos i = L - 1) = false :=
      decide_eq_false (hheads i)
    simp only [newWorkHeadMark, pendLeftWork_cycle, hs, hz, Bool.false_and,
      Bool.false_or]
  apply SimCell.ext'
  · simp [updLCell, hblank, blankCell]
  · apply TrackCell.ext'
    · funext i
      simp [updLCell, wroteWork, hheads i, hnone, blankCell]
    · funext i
      simp [updLCell, cycleCell, encodeColumn, hheads, blankCell]
  · simp [updLCell, hblank, blankCell]
  · simp [updLCell, cycleCell, hstay, blankCell]
  · simp [updLCell, hpi, hin]
  · have : L - 1 ≠ L := by omega
    simp [updLCell, cycleCell, this]
  · have : L - 1 ≠ R := by omega
    simp [updLCell, cycleCell, this, blankCell]
  · have : L - 1 ≠ 0 := by omega
    simp [updLCell, cycleCell, this, blankCell]
  · funext i
    simp [updLCell, hpw i, hw i]

theorem RepresentsUpdL_write_leftMark_cleared {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)}
    (hS : InSegment cfg L R)
    (hRep : RepresentsUpdL cfg L R act tape L) :
    ∀ z, tapeAt
        ((tape.write (packCell { updLCell cfg L R act L with leftMark := false })).optionMove
          (some Dir.left))
        (L - 1) z =
      packCell (if z = L then { updLCell cfg L R act L with leftMark := false }
                else if L < z ∧ z ≤ R then updLCell cfg L R act z
                else cycleCell input cfg L R z) := by
  intro z
  rw [tapeAt_write_optionMove_left, hRep z]
  by_cases hz : z = L
  · simp [hz]
  · have hiff : (L < z ∧ z ≤ R) ↔ ¬ z = L ∧ (L < z ∧ z ≤ R) := by omega
    simp [hz]
    try (split_ifs <;> rfl)


/-- Away from the original window and from the expand cell `L-1`,
`updLCell` agrees with `cycleCell`. A pending left move from `L`
only affects column `L-1`. -/
theorem updLCell_eq_cycleCell_far {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    {act : Action k Symbol State}
    (hS : InSegment cfg L R)
    (hz : ¬ (L - 1 ≤ z ∧ z ≤ R)) :
    updLCell cfg L R act z = cycleCell input cfg L R z := by
  obtain ⟨hpos, _, hL0, hnR, hiL, hiR, _⟩ := hS
  have hstay : z ≠ (cfg.inputPos : ℤ) := by omega
  have hheads : ∀ i, cfg.workTapePos i ≠ z := by
    intro i
    have := hpos i
    omega
  have hleft : z + 1 ≠ (cfg.inputPos : ℤ) := by omega
  have hwleft : ∀ i, cfg.workTapePos i ≠ z + 1 := by
    intro i
    have := hpos i
    omega
  apply SimCell.ext'
  · rfl
  · apply TrackCell.ext'
    · funext i
      simp [updLCell, wroteWork, hheads i, cycleCell, encodeColumn]
    · rfl
  · rfl
  · rfl
  · have : newInputHeadMark cfg act z = false := by
      simp [newInputHeadMark, hstay, hleft]
    simp [updLCell, cycleCell, this]
  · have : z ≠ L := by omega
    simp [updLCell, cycleCell, this]
  · have : z ≠ R := by omega
    simp [updLCell, cycleCell, this]
  · have : z ≠ 0 := by omega
    simp [updLCell, cycleCell, this]
  · funext i
    have : newWorkHeadMark cfg act z i = false := by
      simp [newWorkHeadMark, hheads i, hwleft i]
    simp [updLCell, cycleCell, this]

theorem updL_step_left_expand (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R) (hRep : RepresentsUpdL cfg L R act tape L)
    (hp : s.phase = .updL) (ha : s.action = act)
    (hpi : s.pendInput =
      pendLeftInput (cycleCell input cfg L R (L + 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendLeftWork (cycleCell input cfg L R (L + 1)) act i)
    (he : anyPend (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
      (pendLeftInput (cycleCell input cfg L R L) act) = true) :
    let c1 := { updLCell cfg L R act L with leftMark := false }
    let tape' := (tape.write (packCell c1)).optionMove (some Dir.left)
    let s' : SimState k Symbol State :=
      { s with
        phase := .expandL
        pendInput := pendLeftInput (cycleCell input cfg L R L) act
        pendWork := fun i => pendLeftWork (cycleCell input cfg L R L) act i }
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      s'.action = act ∧
      s'.pendInput = pendLeftInput (cycleCell input cfg L R L) act ∧
      (∀ i, s'.pendWork i = pendLeftWork (cycleCell input cfg L R L) act i) := by
  intro c1 tape' s'
  have hLR : L ≤ R := hS.le
  have hread : readCell tape.head = cycleCell input cfg L R L :=
    RepresentsUpdL_readCell hRep hLR
  have hl : (cycleCell input cfg L R L).leftMark = true :=
    (cycleCell_leftMark cfg L R L).mpr rfl
  have happly :
      placeStayMarks (placePending
        (applyWrites (cycleCell input cfg L R L) act) s) act =
        updLCell cfg L R act L :=
    updL_apply_eq cfg L R act s L hpi hpw
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_updL_of_left_expand tm s tape.head hp
      (by simpa [hread] using hl) (by simpa [hread, ha] using he)]
    simp [hread, ha, happly, s', tape', c1]
    rfl
  refine ⟨hstep, by simp [s', ha], by simp [s'], ?_⟩
  intro i
  simp [s']

theorem expandL_step (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hp : s.phase = .expandL) (ha : s.action = act)
    (hpi : s.pendInput = pendLeftInput (cycleCell input cfg L R L) act)
    (hpw : ∀ i, s.pendWork i =
      pendLeftWork (cycleCell input cfg L R L) act i)
    (htape : ∀ z, tapeAt tape (L - 1) z =
      packCell (if z = L then { updLCell cfg L R act L with leftMark := false }
                else if L < z ∧ z ≤ R then updLCell cfg L R act z
                else cycleCell input cfg L R z)) :
    let cNew :=
      { blankCell (k := k) (Symbol := Symbol) with
        leftMark := true
        inputHeadNew := s.pendInput
        workHeadsNew := s.pendWork }
    let tape' := (tape.write (packCell cNew)).optionMove none
    (toSingleTapeTM tm).step ⟨some s, tape⟩ =
        some ⟨some (updLEndState s), tape'⟩ ∧
      RepresentsAfterUpdL true cfg L R act tape' (L - 1) ∧
      (updLEndState s).action = act := by
  intro cNew tape'
  have hcNew : cNew = { updLCell cfg L R act (L - 1) with leftMark := true } :=
    expandLCell_eq cfg L R act hpi hpw hS
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ =
        some ⟨some (updLEndState s), tape'⟩ := by
    rw [step_apply_simTr, simTr_expandL tm s tape.head hp]
    simp [tape', updLEndState, cNew]
    rfl
  refine ⟨hstep, ?_, by simp [updLEndState, ha]⟩
  intro z
  rw [tapeAt_write_optionMove_none, htape z]
  by_cases hz : z = L - 1
  · simp [hz, updLFinalCell, hcNew]
  · simp [hz, updLFinalCell]
    by_cases hzL : z = L
    · simp [hzL]
    · by_cases hin : L < z ∧ z ≤ R
      · simp [hzL, hin]
      · have hfar : ¬ (L - 1 ≤ z ∧ z ≤ R) := by omega
        simp [hzL, hin, updLCell_eq_cycleCell_far hS hfar]

/-- From an `updL` state at column `pos`, the simulator finishes the
left-update (and an optional `expandL`) in at most `(pos - L).toNat + 2`
steps, ending in `updR` at the (possibly expanded) left mark. -/
theorem updL_pass_from (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R) (hRep : RepresentsUpdL cfg L R act tape pos)
    (hp : s.phase = .updL) (ha : s.action = act)
    (hpi : s.pendInput =
      pendLeftInput (cycleCell input cfg L R (pos + 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendLeftWork (cycleCell input cfg L R (pos + 1)) act i)
    (hpos : L ≤ pos) (hposR : pos ≤ R) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (expand : Bool),
      RepresentsAfterUpdL expand cfg L R act tape'
        (if expand then L - 1 else L) ∧
      (expand = false →
        anyPend (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
          (pendLeftInput (cycleCell input cfg L R L) act) = false) ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some (updLEndState s), tape'⟩
        ((pos - L).toNat + 2) := by
  induction hn : (pos - L).toNat generalizing pos tape s with
  | zero =>
    have hposEq : pos = L := by omega
    cases hposEq
    by_cases he : anyPend
        (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
        (pendLeftInput (cycleCell input cfg L R L) act) = true
    · obtain ⟨hstep, ha', hpi', hpw'⟩ :=
        updL_step_left_expand (tm := tm) (cfg := cfg) hS hRep hp ha hpi hpw he
      have htape := RepresentsUpdL_write_leftMark_cleared (cfg := cfg)
        (L := L) (R := R) (act := act) hS hRep
      obtain ⟨hstep2, hRep2, ha2⟩ :=
        expandL_step (tm := tm) (cfg := cfg) (act := act) hS
          (by simp) ha' hpi' hpw' htape
      refine ⟨_, true, hRep2, (fun h => nomatch h), ?_⟩
      set midState : SimState k Symbol State :=
        { s with
          phase := .expandL
          pendInput := pendLeftInput (cycleCell input cfg L R L) act
          pendWork := fun i => pendLeftWork (cycleCell input cfg L R L) act i }
      set midTape :=
        (tape.write (packCell
          { updLCell cfg L R act L with leftMark := false })).optionMove
          (some Dir.left)
      set endTape :=
        (midTape.write (packCell
          { blankCell (k := k) (Symbol := Symbol) with
            leftMark := true
            inputHeadNew := midState.pendInput
            workHeadsNew := midState.pendWork })).optionMove none
      have h1 : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some s, tape⟩ ⟨some midState, midTape⟩ 1 :=
        RelatesWithinSteps.single hstep
      have hs' : updLEndState midState = updLEndState s := by
        simp [updLEndState, midState]
      have h2 : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some midState, midTape⟩ ⟨some (updLEndState s), endTape⟩ 1 := by
        have h2' : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
            ⟨some midState, midTape⟩ ⟨some (updLEndState midState), endTape⟩ 1 :=
          RelatesWithinSteps.single hstep2
        simpa [hs'] using h2'
      have hsum := RelatesWithinSteps.trans h1 h2
      have : (L - L).toNat + 2 = 2 := by simp
      simpa [this] using hsum
    · have hn : anyPend
          (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
          (pendLeftInput (cycleCell input cfg L R L) act) = false :=
        eq_false_of_ne_true he
      obtain ⟨hstep, hRep', ha'⟩ :=
        updL_step_left_noexpand (tm := tm) (cfg := cfg) hS hRep hp ha hpi hpw hn
      refine ⟨_, false, hRep', (fun _ => hn), ?_⟩
      have hrel : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some s, tape⟩ ⟨some (updLEndState s),
            (tape.write (packCell (updLCell cfg L R act L))).optionMove none⟩ 1 :=
        RelatesWithinSteps.single hstep
      exact RelatesWithinSteps.mono (by omega) hrel
  | succ n ih =>
    have hlt : L < pos := by omega
    obtain ⟨hstep, hRep', ha', hq'⟩ :=
      updL_step_mid (tm := tm) (cfg := cfg) hS hRep hp ha hpi hpw hlt hposR
    have hnat : (pos - 1 - L).toNat = n := by
      have hsub : pos - 1 - L = (pos - L) - 1 := by ring
      rw [hsub, toNat_sub_one (by omega), hn]
      simp
    obtain ⟨tape'', expand, hRep'', hNoLeft', hrel⟩ :=
      ih (tape := (tape.write (packCell (updLCell cfg L R act pos))).optionMove
        (some Dir.left))
        (s := { s with
          phase := .updL
          pendInput := pendLeftInput (cycleCell input cfg L R pos) act
          pendWork := fun i => pendLeftWork (cycleCell input cfg L R pos) act i })
        (pos := pos - 1) hRep' (by simp) ha'
        (by simp) (fun i => by simp) (by omega) (by omega) hnat
    have hend : updLEndState
        { s with
          phase := .updL
          pendInput := pendLeftInput (cycleCell input cfg L R pos) act
          pendWork := fun i => pendLeftWork (cycleCell input cfg L R pos) act i } =
        updLEndState s := by
      simp [updLEndState]
    rw [hend] at hrel
    have hfirst : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩
        ⟨some { s with
            phase := .updL
            pendInput := pendLeftInput (cycleCell input cfg L R pos) act
            pendWork := fun i => pendLeftWork (cycleCell input cfg L R pos) act i },
          (tape.write (packCell (updLCell cfg L R act pos))).optionMove
            (some Dir.left)⟩ 1 :=
      RelatesWithinSteps.single hstep
    have hsum := RelatesWithinSteps.trans hfirst hrel
    refine ⟨tape'', expand, hRep'', hNoLeft', ?_⟩
    have hbound : 1 + (n + 2) = n + 1 + 2 := by omega
    rwa [← hbound]

/-- Full left-update pass, starting at the right mark with empty
pending flags (as after `collect_pass`). -/
theorem updL_pass (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R) (hRep : RepresentsUpdL cfg L R act tape R)
    (hp : s.phase = .updL) (ha : s.action = act)
    (hpi : s.pendInput = false)
    (hpw : s.pendWork = fun _ => false) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (expand : Bool),
      RepresentsAfterUpdL expand cfg L R act tape'
        (if expand then L - 1 else L) ∧
      (expand = false →
        anyPend (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
          (pendLeftInput (cycleCell input cfg L R L) act) = false) ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some (updLEndState s), tape'⟩
        ((R - L).toNat + 2) := by
  have hpi' : s.pendInput =
      pendLeftInput (cycleCell input cfg L R (R + 1)) act := by
    rw [hpi, pendLeftInput_outside (act := act) hS (by omega)]
  have hpw' : ∀ i, s.pendWork i =
      pendLeftWork (cycleCell input cfg L R (R + 1)) act i := by
    intro i
    rw [show s.pendWork i = false from by simp [hpw],
      pendLeftWork_outside (act := act) i hS (by omega)]
  exact updL_pass_from tm hS hRep hp ha hpi' hpw' hS.le le_rfl

/-! ### Right-update cells, promotion, and output placement -/

/-- Left end-mark after the left-update pass (and an optional `expandL`). -/
def afterUpdLLeft (expandL : Bool) (L : ℤ) : ℤ :=
  if expandL then L - 1 else L

theorem afterUpdLLeft_le (expandL : Bool) {L R : ℤ} (h : L ≤ R) :
    afterUpdLLeft expandL L ≤ R := by
  unfold afterUpdLLeft
  split_ifs <;> omega

theorem afterUpdLLeft_le_zero (expandL : Bool) {L : ℤ} (hL0 : L ≤ 0) :
    afterUpdLLeft expandL L ≤ 0 := by
  unfold afterUpdLLeft
  split_ifs <;> omega

theorem pendRightInput_cycle {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (z : ℤ) :
    pendRightInput (cycleCell input cfg L R z) act =
      ((cycleCell input cfg L R z).inputHead &&
        decide (act.inputTape = .pos) &&
        !((cycleCell input cfg L R z).input.isNone &&
          !((cycleCell input cfg L R z).origin))) := by
  rfl

theorem pendRightWork_cycle {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (z : ℤ) (i : Fin k) :
    pendRightWork (cycleCell input cfg L R z) act i =
      ((cycleCell input cfg L R z).work.heads i &&
        decide ((act.workTapes i).2 = .pos)) := by
  rfl

theorem pendRightInput_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (act : Action k Symbol State)
    (hS : InSegment cfg L R) (h : z < L ∨ R < z) :
    pendRightInput (cycleCell input cfg L R z) act = false := by
  have hne : z ≠ (cfg.inputPos : ℤ) := by
    obtain ⟨_, _, _, _, hiL, hiR, _⟩ := hS
    omega
  simp [pendRightInput, cycleCell, hne]

theorem pendRightWork_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (act : Action k Symbol State) (i : Fin k)
    (hS : InSegment cfg L R) (h : z < L ∨ R < z) :
    pendRightWork (cycleCell input cfg L R z) act i = false := by
  have hne : cfg.workTapePos i ≠ z := by
    obtain ⟨hpos, _, _, _, _, _, _⟩ := hS
    have := hpos i
    omega
  simp [pendRightWork, cycleCell, encodeColumn, hne]

/-- True when the official action writes a new output symbol at column `z`. -/
def placedOutput {input : List Symbol} (cfg : Cfg k Symbol State input)
    (act : Action k Symbol State) (z : ℤ) : Bool :=
  decide (0 ≤ z) && decide (z = (cfg.output.length : ℤ)) && act.output.isSome

/-- Output track at `z` after this official step. -/
def wroteOutput {input : List Symbol} (cfg : Cfg k Symbol State input)
    (act : Action k Symbol State) (z : ℤ) : Option Symbol :=
  if placedOutput cfg act z then act.output else outputAt cfg.output z

/-- Promoted input-head mark after the right-update of column `z`. -/
def updRInputHead {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) (act : Action k Symbol State) (z : ℤ) : Bool :=
  newInputHeadMark cfg act z ||
    pendRightInput (cycleCell input cfg L R (z - 1)) act

/-- Promoted work-head mark after the right-update of column `z`. -/
def updRWorkHead {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) (act : Action k Symbol State) (z : ℤ) (i : Fin k) : Bool :=
  newWorkHeadMark cfg act z i ||
    pendRightWork (cycleCell input cfg L R (z - 1)) act i

/-- Ideal cell after the right-update of column `z` (right mark still at `R`). -/
def updRCell {input : List Symbol} (expandL : Bool)
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) : SimCell k Symbol :=
  { updLFinalCell expandL cfg L R act z with
    work := ⟨(updLFinalCell expandL cfg L R act z).work.symbols,
      fun i => updRWorkHead cfg L R act z i⟩
    inputHead := updRInputHead cfg L R act z
    inputHeadNew := false
    workHeadsNew := fun _ => false
    output := wroteOutput cfg act z }

/-- Tape during `updR`: columns in `[afterUpdLLeft, pos)` have already been
promoted and had their output written; the rest is still the post-`updL`
layout. -/
def RepresentsUpdR {input : List Symbol} (expandL : Bool)
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (tape : BiTape (SimCell k Symbol)) (pos : ℤ) : Prop :=
  ∀ z, tapeAt tape pos z =
    packCell (if afterUpdLLeft expandL L ≤ z ∧ z < pos then
                updRCell expandL cfg L R act z
              else updLFinalCell expandL cfg L R act z)

theorem RepresentsUpdR_of_RepresentsAfterUpdL {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)} {expandL : Bool} {pos : ℤ}
    (hRep : RepresentsAfterUpdL expandL cfg L R act tape pos)
    (hpos : pos ≤ afterUpdLLeft expandL L) :
    RepresentsUpdR expandL cfg L R act tape pos := by
  intro z
  have : ¬ (afterUpdLLeft expandL L ≤ z ∧ z < pos) := by omega
  simp [this]
  exact hRep z

theorem updLFinalCell_rightMark {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) (hLR : L < R) :
    (updLFinalCell expandL cfg L R act z).rightMark = decide (z = R) := by
  cases expandL
  · simp [updLFinalCell, updLCell, cycleCell]
  · unfold updLFinalCell
    simp only [Bool.true_and]
    have hLR' : L ≠ R := by omega
    have hL1 : L - 1 ≠ R := by omega
    have hLL : L ≠ L - 1 := by omega
    by_cases hz : z = L - 1
    · simp [hz, hL1, updLCell, cycleCell]
    · by_cases hzL : z = L
      · simp [hz, hzL, hLR', hLL, updLCell, cycleCell]
      · simp [hz, hzL, updLCell, cycleCell]

theorem updLFinalCell_leftMark {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    (updLFinalCell expandL cfg L R act z).leftMark =
      decide (z = afterUpdLLeft expandL L) := by
  cases expandL
  · simp [updLFinalCell, afterUpdLLeft, updLCell, cycleCell]
  · unfold updLFinalCell afterUpdLLeft
    simp only [Bool.true_and]
    have hLL : L ≠ L - 1 := by omega
    by_cases hz : z = L - 1
    · simp [hz, hLL, updLCell, cycleCell]
    · by_cases hzL : z = L
      · simp [hz, hzL, hLL, updLCell, cycleCell]
      · simp [hz, hzL, hLL, updLCell, cycleCell]

theorem updLFinalCell_origin {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    (updLFinalCell expandL cfg L R act z).origin = decide (z = 0) := by
  unfold updLFinalCell updLCell
  split_ifs <;> simp [cycleCell]

theorem updLFinalCell_output {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    (updLFinalCell expandL cfg L R act z).output = outputAt cfg.output z := by
  unfold updLFinalCell updLCell
  split_ifs <;> simp [cycleCell]

theorem updLFinalCell_inputHead {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    (updLFinalCell expandL cfg L R act z).inputHead =
      decide (z = (cfg.inputPos : ℤ)) := by
  unfold updLFinalCell updLCell
  split_ifs <;> simp [cycleCell]

theorem RepresentsUpdR_readCell {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)} {expandL : Bool} {pos : ℤ}
    (h : RepresentsUpdR expandL cfg L R act tape pos)
    (hpos : afterUpdLLeft expandL L ≤ pos) :
    readCell tape.head = updLFinalCell expandL cfg L R act pos := by
  have hhead := h pos
  have : ¬ (afterUpdLLeft expandL L ≤ pos ∧ pos < pos) := by omega
  simp [this] at hhead
  rw [← tapeAt_at_pos, hhead, readCell_packCell]

theorem simTr_updR_of_not_right (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .updR) (hr : (readCell cell).rightMark = false) :
    let c := readCell cell
    let c1 := placePending c s
    let c2 := promoteMarks c1
    let after := s.afterOrigin || c.origin
    let p := updRWrite c2 s after
    let pendI := pendRightInput c s.action
    let pendW := fun i => pendRightWork c s.action i
    simTr tm s cell =
      (⟨packCell p.1, some Dir.right⟩,
        some { s with
          phase := .updR
          pendInput := pendI
          pendWork := pendW
          afterOrigin := after
          outputPlaced := p.2 }) := by
  intro c c1 c2 after p pendI pendW
  unfold simTr
  rw [hp]
  simp [hr, c, c1, c2, after, p, pendI, pendW, updRWrite]

theorem simTr_updR_of_right_noexpand (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .updR) (hr : (readCell cell).rightMark = true)
    (hn : needExpandR (readCell cell) s
      (s.afterOrigin || (readCell cell).origin)
      (updRWrite (promoteMarks (placePending (readCell cell) s)) s
        (s.afterOrigin || (readCell cell).origin)).2 = false) :
    let c := readCell cell
    let c1 := placePending c s
    let c2 := promoteMarks c1
    let after := s.afterOrigin || c.origin
    let p := updRWrite c2 s after
    simTr tm s cell =
      (⟨packCell p.1, some Dir.left⟩,
        some { s with
          phase := .home
          pendInput := false
          pendWork := fun _ => false
          afterOrigin := after
          outputPlaced := p.2 }) := by
  intro c c1 c2 after p
  have hn' : needExpandR c s after p.2 = false := hn
  unfold simTr
  rw [hp]
  simp [hr, hn', c, c1, c2, after, p]

theorem simTr_updR_of_right_expand (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .updR) (hr : (readCell cell).rightMark = true)
    (he : needExpandR (readCell cell) s
      (s.afterOrigin || (readCell cell).origin)
      (updRWrite (promoteMarks (placePending (readCell cell) s)) s
        (s.afterOrigin || (readCell cell).origin)).2 = true) :
    let c := readCell cell
    let c1 := placePending c s
    let c2 := promoteMarks c1
    let after := s.afterOrigin || c.origin
    let p := updRWrite c2 s after
    let pendI := pendRightInput c s.action
    let pendW := fun i => pendRightWork c s.action i
    simTr tm s cell =
      (⟨packCell { p.1 with rightMark := false }, some Dir.right⟩,
        some { s with
          phase := .expandR
          pendInput := pendI
          pendWork := pendW
          afterOrigin := after
          outputPlaced := p.2 }) := by
  intro c c1 c2 after p pendI pendW
  have he' : needExpandR c s after p.2 = true := he
  unfold simTr
  rw [hp]
  simp [hr, he', c, c1, c2, after, p, pendI, pendW]

theorem simTr_expandR (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .expandR) :
    let cNew : SimCell k Symbol :=
      { blankCell (k := k) (Symbol := Symbol) with
        rightMark := true
        inputHeadNew := s.pendInput
        workHeadsNew := s.pendWork }
    let cNew' := promoteMarks cNew
    let p := updRWrite cNew' s s.afterOrigin
    simTr tm s cell =
      (⟨packCell p.1, some Dir.left⟩,
        some { s with
          phase := .home
          pendInput := false
          pendWork := fun _ => false
          outputPlaced := p.2 }) := by
  intro cNew cNew' p
  unfold simTr
  rw [hp]
  try simp [cNew, cNew', p]

theorem updLFinalCell_inputHeadNew {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    (updLFinalCell expandL cfg L R act z).inputHeadNew =
      newInputHeadMark cfg act z := by
  cases expandL
  · simp [updLFinalCell, updLCell]
  · unfold updLFinalCell
    simp only [Bool.true_and]
    have hLL : L ≠ L - 1 := by omega
    by_cases hz : z = L - 1
    · simp [hz, hLL, updLCell]
    · by_cases hzL : z = L
      · simp [hz, hzL, hLL, updLCell]
      · simp [hz, hzL, updLCell]

theorem updLFinalCell_workHeadsNew {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) (i : Fin k) :
    (updLFinalCell expandL cfg L R act z).workHeadsNew i =
      newWorkHeadMark cfg act z i := by
  cases expandL
  · simp [updLFinalCell, updLCell]
  · unfold updLFinalCell
    simp only [Bool.true_and]
    have hLL : L ≠ L - 1 := by omega
    by_cases hz : z = L - 1
    · simp [hz, hLL, updLCell]
    · by_cases hzL : z = L
      · simp [hz, hzL, hLL, updLCell]
      · simp [hz, hzL, updLCell]

theorem updLFinalCell_workSymbols {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) (i : Fin k) :
    (updLFinalCell expandL cfg L R act z).work.symbols i =
      wroteWork cfg act z i := by
  cases expandL
  · simp [updLFinalCell, updLCell]
  · unfold updLFinalCell
    simp only [Bool.true_and]
    have hLL : L ≠ L - 1 := by omega
    by_cases hz : z = L - 1
    · simp [hz, hLL, updLCell]
    · by_cases hzL : z = L
      · simp [hz, hzL, hLL, updLCell]
      · simp [hz, hzL, updLCell]

theorem pendRightInput_updLFinalCell {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    pendRightInput (updLFinalCell expandL cfg L R act z) act =
      pendRightInput (cycleCell input cfg L R z) act := by
  simp [pendRightInput, updLFinalCell_inputHead, cycleCell]
  cases expandL
  · simp [updLFinalCell, updLCell, cycleCell]
  · unfold updLFinalCell
    simp only [Bool.true_and]
    have hLL : L ≠ L - 1 := by omega
    by_cases hz : z = L - 1
    · simp [hz, hLL, updLCell, cycleCell]
    · by_cases hzL : z = L
      · simp [hz, hzL, hLL, updLCell, cycleCell]
      · simp [hz, hzL, updLCell, cycleCell]

theorem pendRightWork_updLFinalCell {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) (i : Fin k) :
    pendRightWork (updLFinalCell expandL cfg L R act z) act i =
      pendRightWork (cycleCell input cfg L R z) act i := by
  cases expandL
  · simp [pendRightWork, updLFinalCell, updLCell, cycleCell, encodeColumn]
  · unfold updLFinalCell
    simp only [Bool.true_and]
    have hLL : L ≠ L - 1 := by omega
    by_cases hz : z = L - 1
    · simp [pendRightWork, hz, hLL, updLCell, cycleCell, encodeColumn]
    · by_cases hzL : z = L
      · simp [pendRightWork, hz, hzL, hLL, updLCell, cycleCell, encodeColumn]
      · simp [pendRightWork, hz, hzL, updLCell, cycleCell, encodeColumn]

theorem afterOrigin_step (after : Bool) {pos : ℤ}
    (hao : after = decide (0 ≤ pos - 1)) (horig : Bool)
    (ho : horig = decide (pos = 0)) :
    (after || horig) = decide (0 ≤ pos) := by
  rw [hao, ho]
  by_cases h1 : 0 ≤ pos - 1
  · have h2 : 0 ≤ pos := by omega
    rw [decide_eq_true h1, decide_eq_true h2]
    simp
  · by_cases h0 : pos = 0
    · rw [decide_eq_false h1, decide_eq_true (by omega : 0 ≤ pos)]
      simp [h0]
    · have h2 : ¬ 0 ≤ pos := by omega
      rw [decide_eq_false h1, decide_eq_false h0, decide_eq_false h2]
      simp

/-- Control flags carried at the start of the `updR` step at `pos`. -/
def updRAfterAt (pos : ℤ) : Bool := decide (0 ≤ pos - 1)

def updRPlacedAt {input : List Symbol} (cfg : Cfg k Symbol State input)
    (act : Action k Symbol State) (pos : ℤ) : Bool :=
  act.output.isSome && decide ((cfg.output.length : ℤ) ≤ pos - 1)

def updRAfterAfter (pos : ℤ) : Bool := decide (0 ≤ pos)

def updRPlacedAfter {input : List Symbol} (cfg : Cfg k Symbol State input)
    (act : Action k Symbol State) (pos : ℤ) : Bool :=
  act.output.isSome && decide ((cfg.output.length : ℤ) ≤ pos)

theorem promote_placePending_updLFinal {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (expandL : Bool)
    (s : SimState k Symbol State) (z : ℤ)
    (hpi : s.pendInput =
      pendRightInput (cycleCell input cfg L R (z - 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendRightWork (cycleCell input cfg L R (z - 1)) act i) :
    promoteMarks (placePending (updLFinalCell expandL cfg L R act z) s) =
      { updLFinalCell expandL cfg L R act z with
        inputHead := updRInputHead cfg L R act z
        inputHeadNew := false
        work := ⟨fun i => wroteWork cfg act z i,
          fun i => updRWorkHead cfg L R act z i⟩
        workHeadsNew := fun _ => false } := by
  apply SimCell.ext'
  · rfl
  · apply TrackCell.ext'
    · funext i
      simp [placePending, promoteMarks, updLFinalCell_workSymbols]
    · funext i
      simp [placePending, promoteMarks, updRWorkHead,
        updLFinalCell_workHeadsNew, hpw i]
  · rfl
  · simp [placePending, promoteMarks, updRInputHead,
      updLFinalCell_inputHeadNew, hpi]
  · simp [placePending, promoteMarks]
  · rfl
  · rfl
  · rfl
  · simp [placePending, promoteMarks]

theorem SimCell.with_output_self (c : SimCell k Symbol) :
    { c with output := c.output } = c := by
  apply SimCell.ext' <;> rfl

theorem outputAt_eq_none_of {y : List Symbol} {z : ℤ}
    (h : outputAt y z = none) : z < 0 ∨ (y.length : ℤ) ≤ z := by
  unfold outputAt at h
  by_cases hz : 0 ≤ z ∧ z.toNat < y.length
  · rw [if_pos hz] at h
    have : y[z.toNat]? = some (y[z.toNat]'hz.2) :=
      List.getElem?_eq_getElem hz.2
    rw [this] at h
    cases h
  · by_cases h0 : 0 ≤ z
    · right
      have : ¬ z.toNat < y.length := fun hlt => hz ⟨h0, hlt⟩
      have hle : y.length ≤ z.toNat := Nat.le_of_not_gt this
      have hzval : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h0
      omega
    · exact Or.inl (by omega)

theorem outputAt_eq_some_imp {y : List Symbol} {z : ℤ} {a : Symbol}
    (h : outputAt y z = some a) : 0 ≤ z ∧ z < (y.length : ℤ) := by
  unfold outputAt at h
  by_cases hz : 0 ≤ z ∧ z.toNat < y.length
  · have hzval : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz.1
    refine ⟨hz.1, ?_⟩
    omega
  · rw [if_neg hz] at h
    cases h

theorem outputAt_none_of_nonneg {y : List Symbol} {z : ℤ}
    (h0 : 0 ≤ z) (h : outputAt y z = none) : (y.length : ℤ) ≤ z := by
  have := outputAt_eq_none_of h
  omega

/-- The `updRWrite` guard, after the flags have been rewritten. -/
theorem updRWrite_guard {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State)
    (s : SimState k Symbol State) (after : Bool) (pos : ℤ)
    (hop : s.outputPlaced = updRPlacedAt cfg act pos)
    (hafter : after = updRAfterAfter pos) :
    (after && !s.outputPlaced) =
      (updRAfterAfter pos && !updRPlacedAt cfg act pos) := by
  rw [hafter, hop]

theorem updRWrite_spec {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State)
    (c : SimCell k Symbol) (s : SimState k Symbol State)
    (after : Bool) (pos : ℤ)
    (ha : s.action = act)
    (hop : s.outputPlaced = updRPlacedAt cfg act pos)
    (hafter : after = updRAfterAfter pos)
    (hout : c.output = outputAt cfg.output pos) :
    (updRWrite c s after).1 = { c with output := wroteOutput cfg act pos } ∧
      (updRWrite c s after).2 = updRPlacedAfter cfg act pos := by
  have hG := updRWrite_guard cfg act s after pos hop hafter
  unfold updRWrite
  rw [ha, hG, hout, hop]
  by_cases hif : (updRAfterAfter pos && !updRPlacedAt cfg act pos) = true
  · rw [if_pos hif]
    cases hact : act.output with
    | none =>
        have hwrote : wroteOutput cfg act pos = outputAt cfg.output pos := by
          simp [wroteOutput, placedOutput, hact]
        have hplA : updRPlacedAfter cfg act pos = false := by
          simp [updRPlacedAfter, hact]
        refine ⟨?_, ?_⟩
        · rw [hwrote, ← hout]
          try exact (SimCell.with_output_self c).symm
        · simp [hplA, updRPlacedAt, hact]
    | some a =>
        cases hout' : outputAt cfg.output pos with
        | none =>
            have hAfter : updRAfterAfter pos = true := by
              cases hA : updRAfterAfter pos
              · simp [hA] at hif
              · rfl
            have h0 : 0 ≤ pos := by
              simpa [updRAfterAfter] using hAfter
            have hPlaced : updRPlacedAt cfg act pos = false := by
              cases hP : updRPlacedAt cfg act pos
              · rfl
              · simp [hP] at hif
            have hnm : ¬ ((cfg.output.length : ℤ) ≤ pos - 1) := by
              simpa [updRPlacedAt, hact] using hPlaced
            have hm : (cfg.output.length : ℤ) ≤ pos :=
              outputAt_none_of_nonneg h0 hout'
            have hz : pos = (cfg.output.length : ℤ) := by omega
            refine ⟨?_, ?_⟩
            · simp [writeOutput, wroteOutput, placedOutput, hact, hz, h0]
            · simp [updRPlacedAfter, hact, hm]
        | some b =>
            have hlt : pos < (cfg.output.length : ℤ) :=
              (outputAt_eq_some_imp hout').2
            have hne : pos ≠ (cfg.output.length : ℤ) := by omega
            have hnm : ¬ ((cfg.output.length : ℤ) ≤ pos) := by omega
            have hnm1 : ¬ ((cfg.output.length : ℤ) ≤ pos - 1) := by omega
            refine ⟨?_, ?_⟩
            · have hwrote :
                  wroteOutput cfg act pos = outputAt cfg.output pos := by
                simp [wroteOutput, placedOutput, hact, hne]
              rw [hwrote, ← hout]
              try exact (SimCell.with_output_self c).symm
            · simp [updRPlacedAt, updRPlacedAfter, hact, hnm, hnm1]
  · have hf : (updRAfterAfter pos && !updRPlacedAt cfg act pos) = false :=
      Bool.eq_false_of_ne_true hif
    simp [hf]
    refine ⟨?_, ?_⟩
    · have hskip : placedOutput cfg act pos = false := by
        unfold placedOutput
        cases hA : updRAfterAfter pos <;> cases hP : updRPlacedAt cfg act pos
        · have h0 : ¬ 0 ≤ pos := by
            simpa [updRAfterAfter] using hA
          simp [h0]
        · have h0 : ¬ 0 ≤ pos := by
            simpa [updRAfterAfter] using hA
          have hm : (cfg.output.length : ℤ) ≤ pos - 1 := by
            simp [updRPlacedAt] at hP
            cases hs : act.output.isSome
            · simp [hs] at hP
            · simp [hs] at hP
              exact hP
          omega
        · simp [hA, hP] at hf
        · by_cases hz : pos = (cfg.output.length : ℤ)
          · have hm : (cfg.output.length : ℤ) ≤ pos - 1 := by
              simp [updRPlacedAt] at hP
              cases hs : act.output.isSome
              · simp [hs] at hP
              · simp [hs] at hP
                exact hP
            omega
          · simp [hz]
      simp [wroteOutput, hskip]
      rw [← hout]
      try exact (SimCell.with_output_self c).symm
    · cases hA : updRAfterAfter pos <;> cases hP : updRPlacedAt cfg act pos
      · have h0 : ¬ 0 ≤ pos := by
          simpa [updRAfterAfter] using hA
        have hnm : ¬ ((cfg.output.length : ℤ) ≤ pos) := by omega
        simp [updRPlacedAt, updRPlacedAfter, hP, hnm]
      · have h0 : ¬ 0 ≤ pos := by
          simpa [updRAfterAfter] using hA
        have hm : (cfg.output.length : ℤ) ≤ pos - 1 := by
          simp [updRPlacedAt] at hP
          cases hs : act.output.isSome
          · simp [hs] at hP
          · simp [hs] at hP
            exact hP
        omega
      · simp [hA, hP] at hf
      · have hm : (cfg.output.length : ℤ) ≤ pos - 1 := by
          simp [updRPlacedAt] at hP
          cases hs : act.output.isSome
          · simp [hs] at hP
          · simp [hs] at hP
            exact hP
        have : (cfg.output.length : ℤ) ≤ pos := by omega
        have hs : act.output.isSome = true := by
          have hP' := hP
          simp [updRPlacedAt] at hP'
          cases hso : act.output.isSome
          · simp [hso] at hP'
          · rfl
        simp [updRPlacedAfter, hs, this]

theorem updR_apply_eq {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (expandL : Bool)
    (s : SimState k Symbol State) (pos : ℤ)
    (ha : s.action = act)
    (hpi : s.pendInput =
      pendRightInput (cycleCell input cfg L R (pos - 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendRightWork (cycleCell input cfg L R (pos - 1)) act i)
    (hao : s.afterOrigin = updRAfterAt pos)
    (hop : s.outputPlaced = updRPlacedAt cfg act pos) :
    let c := updLFinalCell expandL cfg L R act pos
    let p := updRWrite (promoteMarks (placePending c s)) s
      (s.afterOrigin || c.origin)
    p.1 = updRCell expandL cfg L R act pos ∧
      p.2 = updRPlacedAfter cfg act pos ∧
      (s.afterOrigin || c.origin) = updRAfterAfter pos := by
  intro c p
  have hafter : (s.afterOrigin || c.origin) = updRAfterAfter pos := by
    rw [hao, updLFinalCell_origin expandL cfg L R act pos,
      updRAfterAt, updRAfterAfter]
    by_cases h1 : 0 ≤ pos - 1
    · have h2 : 0 ≤ pos := by omega
      rw [decide_eq_true h1, decide_eq_true h2]
      simp
    · by_cases h0 : pos = 0
      · rw [decide_eq_false h1, decide_eq_true (by omega : 0 ≤ pos)]
        simp [h0]
      · have h2 : ¬ 0 ≤ pos := by omega
        rw [decide_eq_false h1, decide_eq_false h0, decide_eq_false h2]
        simp
  have hprom :=
    promote_placePending_updLFinal cfg L R act expandL s pos hpi hpw
  have hout :
      (promoteMarks (placePending c s)).output = outputAt cfg.output pos := by
    simp [placePending, promoteMarks, c, updLFinalCell_output]
  obtain ⟨hcell, hpl⟩ :=
    updRWrite_spec cfg act (promoteMarks (placePending c s)) s
      (s.afterOrigin || c.origin) pos ha hop hafter hout
  refine ⟨?_, hpl, hafter⟩
  · calc
      p.1 = { promoteMarks (placePending c s) with
              output := wroteOutput cfg act pos } := hcell
      _ = updRCell expandL cfg L R act pos := by
          rw [hprom]
          apply SimCell.ext'
          · simp [updRCell]
          · apply TrackCell.ext'
            · funext i
              simp [updRCell, updLFinalCell_workSymbols]
            · funext i
              simp [updRCell]
          · simp [updRCell]
          · simp [updRCell]
          · simp [updRCell]
          · simp [updRCell]
          · simp [updRCell]
          · simp [updRCell]
          · simp [updRCell]

theorem updRAfterAt_succ (pos : ℤ) :
    updRAfterAt (pos + 1) = updRAfterAfter pos := by
  simp [updRAfterAt, updRAfterAfter]

theorem updRPlacedAt_succ {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State) (pos : ℤ) :
    updRPlacedAt cfg act (pos + 1) = updRPlacedAfter cfg act pos := by
  simp [updRPlacedAt, updRPlacedAfter]

theorem RepresentsUpdR_write_moveRight {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)} {expandL : Bool} {pos : ℤ}
    (h : RepresentsUpdR expandL cfg L R act tape pos)
    (hpos : afterUpdLLeft expandL L ≤ pos) :
    RepresentsUpdR expandL cfg L R act
      ((tape.write (packCell (updRCell expandL cfg L R act pos))).optionMove
        (some Dir.right))
      (pos + 1) := by
  intro z
  rw [tapeAt_write_optionMove_right, h z]
  by_cases hz : z = pos
  · simp [hz]
    have hfalse : ¬ (afterUpdLLeft expandL L ≤ pos ∧ pos < pos) := by omega
    have htrue : afterUpdLLeft expandL L ≤ pos ∧ pos < pos + 1 := by omega
    simp [hfalse, htrue]
  · have hiff :
        (afterUpdLLeft expandL L ≤ z ∧ z < pos + 1) ↔
          (afterUpdLLeft expandL L ≤ z ∧ z < pos) := by omega
    simp [hz, hiff]

theorem updR_step_mid (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL : Bool}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsUpdR expandL cfg L R act tape pos)
    (hp : s.phase = .updR) (ha : s.action = act)
    (hpi : s.pendInput =
      pendRightInput (cycleCell input cfg L R (pos - 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendRightWork (cycleCell input cfg L R (pos - 1)) act i)
    (hao : s.afterOrigin = updRAfterAt pos)
    (hop : s.outputPlaced = updRPlacedAt cfg act pos)
    (hposL : afterUpdLLeft expandL L ≤ pos) (hposR : pos < R) :
    let c := updLFinalCell expandL cfg L R act pos
    let p := updRWrite (promoteMarks (placePending c s)) s
      (s.afterOrigin || c.origin)
    let tape' := (tape.write (packCell p.1)).optionMove (some Dir.right)
    let s' : SimState k Symbol State :=
      { s with
        phase := .updR
        pendInput := pendRightInput c act
        pendWork := fun i => pendRightWork c act i
        afterOrigin := s.afterOrigin || c.origin
        outputPlaced := p.2 }
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      p.1 = updRCell expandL cfg L R act pos ∧
      RepresentsUpdR expandL cfg L R act tape' (pos + 1) ∧
      s'.action = act ∧
      s'.pendInput = pendRightInput (cycleCell input cfg L R pos) act ∧
      (∀ i, s'.pendWork i = pendRightWork (cycleCell input cfg L R pos) act i) ∧
      s'.afterOrigin = updRAfterAt (pos + 1) ∧
      s'.outputPlaced = updRPlacedAt cfg act (pos + 1) := by
  intro c p tape' s'
  have hread : readCell tape.head = c :=
    RepresentsUpdR_readCell hRep hposL
  have hr : c.rightMark = false := by
    have hrm : c.rightMark = decide (pos = R) :=
      updLFinalCell_rightMark expandL cfg L R act pos hS.lt
    have hne : pos ≠ R := by omega
    rw [hrm, decide_eq_false hne]
  obtain ⟨hcell, hpl, hafter⟩ :=
    updR_apply_eq cfg L R act expandL s pos ha hpi hpw hao hop
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_updR_of_not_right tm s tape.head hp
      (by simpa [hread] using hr)]
    simp [hread, ha, s', tape', c, p]
    rfl
  refine ⟨hstep, hcell, ?_, by simp [s', ha], ?_, ?_, ?_, ?_⟩
  · have hrep' := RepresentsUpdR_write_moveRight (expandL := expandL)
      (cfg := cfg) (L := L) (R := R) (act := act) hRep hposL
    rw [← hcell] at hrep'
    exact hrep'
  · simpa [s'] using
      pendRightInput_updLFinalCell expandL cfg L R act pos
  · intro i
    simpa [s'] using
      pendRightWork_updLFinalCell expandL cfg L R act pos i
  · simpa [s', updRAfterAt_succ] using hafter
  · simpa [s', updRPlacedAt_succ] using hpl

/-- Ideal cell after the whole right-update pass, including an optional
right expansion at `R + 1`. -/
def updRFinalCell {input : List Symbol} (expandL expandR : Bool)
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) : SimCell k Symbol :=
  if expandR && decide (z = R + 1) then
    { updRCell expandL cfg L R act z with rightMark := true }
  else if expandR && decide (z = R) then
    { updRCell expandL cfg L R act z with rightMark := false }
  else
    updRCell expandL cfg L R act z

def RepresentsAfterUpdR {input : List Symbol} (expandL expandR : Bool)
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (tape : BiTape (SimCell k Symbol)) (pos : ℤ) : Prop :=
  ∀ z, tapeAt tape pos z = packCell (updRFinalCell expandL expandR cfg L R act z)

def updREndState (s : SimState k Symbol State) (after placed : Bool) :
    SimState k Symbol State :=
  { s with
    phase := .home
    pendInput := false
    pendWork := fun _ => false
    afterOrigin := after
    outputPlaced := placed }

/-- The official right-update expands the window when a pending right-move
remains at `R`, or when the next official output belongs at `R+1`. -/
def needExpandRAt {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) (act : Action k Symbol State) : Bool :=
  anyPend (fun i => pendRightWork (cycleCell input cfg L R R) act i)
    (pendRightInput (cycleCell input cfg L R R) act) ||
    (updRAfterAfter R && !updRPlacedAfter cfg act R && act.output.isSome)

theorem needExpandR_eq_needExpandRAt {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (expandL : Bool)
    (s : SimState k Symbol State) (after placed : Bool)
    (ha : s.action = act)
    (hafter : after = updRAfterAfter R)
    (hpl : placed = updRPlacedAfter cfg act R) :
    needExpandR (updLFinalCell expandL cfg L R act R) s after placed =
      needExpandRAt cfg L R act := by
  simp [needExpandR, needExpandRAt, ha, hafter, hpl,
    pendRightInput_updLFinalCell, pendRightWork_updLFinalCell]

theorem updRCell_rightMark {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) (hLR : L < R) :
    (updRCell expandL cfg L R act z).rightMark = decide (z = R) := by
  simp [updRCell, updLFinalCell_rightMark expandL cfg L R act z hLR]

theorem afterUpdLLeft_le_L (expandL : Bool) (L : ℤ) :
    afterUpdLLeft expandL L ≤ L := by
  unfold afterUpdLLeft
  split_ifs <;> omega

/-- Official heads that lie in `[L, R]` also lie in the post-`updL` window. -/
theorem InSegment.inputPos_mem_afterUpdL {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {expandL : Bool}
    (hS : InSegment cfg L R) :
    afterUpdLLeft expandL L ≤ (cfg.inputPos : ℤ) ∧
      (cfg.inputPos : ℤ) ≤ R := by
  obtain ⟨_, _, _, _, hiL, hiR, _⟩ := hS
  exact ⟨le_trans (afterUpdLLeft_le_L expandL L) hiL, hiR⟩

theorem InSegment.workTapePos_mem_afterUpdL {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {expandL : Bool}
    (hS : InSegment cfg L R) (i : Fin k) :
    afterUpdLLeft expandL L ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ R := by
  obtain ⟨hpos, _, _, _, _, _, _⟩ := hS
  have := hpos i
  exact ⟨le_trans (afterUpdLLeft_le_L expandL L) this.1, this.2⟩

theorem outside_ne_inputPos {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ} {expandL : Bool}
    (hS : InSegment cfg L R)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) :
    z ≠ (cfg.inputPos : ℤ) := by
  have := hS.inputPos_mem_afterUpdL (expandL := expandL)
  omega

theorem outside_ne_workTapePos {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ} {expandL : Bool}
    (hS : InSegment cfg L R)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) (i : Fin k) :
    cfg.workTapePos i ≠ z := by
  have := hS.workTapePos_mem_afterUpdL (expandL := expandL) i
  omega

/-- If the left-update did not expand, no official left-move left `L`.
Used to show that column `L-1` does not acquire a new head during `updR`. -/
def noLeftExpand {input : List Symbol} (expandL : Bool)
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) : Prop :=
  expandL = false →
    anyPend (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
      (pendLeftInput (cycleCell input cfg L R L) act) = false

theorem newInputHeadMark_of_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ} {act : Action k Symbol State}
    {expandL : Bool}
    (hS : InSegment cfg L R) (hNoLeft : noLeftExpand expandL cfg L R act)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) :
    newInputHeadMark cfg act z = false := by
  have hstay : z ≠ (cfg.inputPos : ℤ) := outside_ne_inputPos hS hz
  simp only [newInputHeadMark, decide_eq_false hstay, Bool.false_and,
    Bool.false_or]
  by_cases hleft : z + 1 = (cfg.inputPos : ℤ)
  · have hi := hS.inputPos_mem_afterUpdL (expandL := expandL)
    have hz' : z < afterUpdLLeft expandL L ∨ R < z := by omega
    cases hz' with
    | inr hgt =>
        -- inputPos = z+1 > R+1, contradicts hi.2
        omega
    | inl hlt =>
        -- z < L0, inputPos = z+1 ≤ L0, but inputPos ≥ L0, so inputPos = L0
        -- and z = L0-1. Then L0 = L (else L0=L-1, z+1 < L ≤ inputPos).
        have hiL : L ≤ (cfg.inputPos : ℤ) := hS.2.2.2.2.1
        have hexp : expandL = false := by
          cases expandL
          · rfl
          · simp [afterUpdLLeft] at hlt
            omega
        have hpend := hNoLeft hexp
        have hpi : pendLeftInput (cycleCell input cfg L R L) act = false :=
          (anyPend_eq_false_imp hpend).1
        have hzL : z + 1 = L := by
          simp [afterUpdLLeft, hexp] at hlt hi
          omega
        have : (decide (z + 1 = (cfg.inputPos : ℤ)) &&
            decide (act.inputTape = .neg) && decide (z + 1 ≠ 0)) = false := by
          simpa [pendLeftInput_cycle, hzL] using hpi
        simpa [hleft] using this
  · simp [hleft]

theorem newWorkHeadMark_of_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ} {act : Action k Symbol State}
    {expandL : Bool} (i : Fin k)
    (hS : InSegment cfg L R) (hNoLeft : noLeftExpand expandL cfg L R act)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) :
    newWorkHeadMark cfg act z i = false := by
  have hstay : cfg.workTapePos i ≠ z := outside_ne_workTapePos hS hz i
  simp only [newWorkHeadMark, decide_eq_false hstay, Bool.false_and,
    Bool.false_or]
  by_cases hleft : cfg.workTapePos i = z + 1
  · have hi := hS.workTapePos_mem_afterUpdL (expandL := expandL) i
    have hz' : z < afterUpdLLeft expandL L ∨ R < z := by omega
    cases hz' with
    | inr hgt =>
        omega
    | inl hlt =>
        have hiL : L ≤ cfg.workTapePos i := (hS.1 i).1
        have hexp : expandL = false := by
          cases expandL
          · rfl
          · simp [afterUpdLLeft] at hlt
            omega
        have hpend := hNoLeft hexp
        have hpw : pendLeftWork (cycleCell input cfg L R L) act i = false :=
          (anyPend_eq_false_imp hpend).2 i
        have hzL : z + 1 = L := by
          simp [afterUpdLLeft, hexp] at hlt hi
          omega
        have : (decide (cfg.workTapePos i = z + 1) &&
            decide ((act.workTapes i).2 = .neg)) = false := by
          simpa [pendLeftWork_cycle, hzL] using hpw
        simpa [hleft] using this
  · simp [hleft]

theorem needExpandRAt_pend_false {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    (hn : needExpandRAt cfg L R act = false) :
    pendRightInput (cycleCell input cfg L R R) act = false ∧
      ∀ i, pendRightWork (cycleCell input cfg L R R) act i = false :=
  anyPend_eq_false_imp (Bool.or_eq_false_iff.mp hn).1

theorem pendRightInput_of_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ} {act : Action k Symbol State}
    {expandL : Bool}
    (hS : InSegment cfg L R)
    (hn : needExpandRAt cfg L R act = false)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) :
    pendRightInput (cycleCell input cfg L R (z - 1)) act = false := by
  have hz' : z < afterUpdLLeft expandL L ∨ R < z := by omega
  cases hz' with
  | inl hlt =>
      exact pendRightInput_outside (act := act) hS (Or.inl (by
        have := afterUpdLLeft_le_L expandL L
        omega))
  | inr hgt =>
      by_cases hz1 : z = R + 1
      · have hzR : z - 1 = R := by omega
        have hpend := (needExpandRAt_pend_false hn).1
        simpa [hzR] using hpend
      · exact pendRightInput_outside (act := act) hS (Or.inr (by omega))

theorem pendRightWork_of_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ} {act : Action k Symbol State}
    {expandL : Bool} (i : Fin k)
    (hS : InSegment cfg L R)
    (hn : needExpandRAt cfg L R act = false)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) :
    pendRightWork (cycleCell input cfg L R (z - 1)) act i = false := by
  have hz' : z < afterUpdLLeft expandL L ∨ R < z := by omega
  cases hz' with
  | inl hlt =>
      exact pendRightWork_outside (act := act) i hS (Or.inl (by
        have := afterUpdLLeft_le_L expandL L
        omega))
  | inr hgt =>
      by_cases hz1 : z = R + 1
      · have hzR : z - 1 = R := by omega
        have hpend := (needExpandRAt_pend_false hn).2 i
        simpa [hzR] using hpend
      · exact pendRightWork_outside (act := act) i hS (Or.inr (by omega))

theorem wroteOutput_of_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ} {act : Action k Symbol State}
    {expandL : Bool}
    (hS : InSegment cfg L R)
    (hn : needExpandRAt cfg L R act = false)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) :
    wroteOutput cfg act z = outputAt cfg.output z := by
  unfold wroteOutput placedOutput
  by_cases h0 : 0 ≤ z
  · by_cases hzlen : z = (cfg.output.length : ℤ)
    · have hz' : z < afterUpdLLeft expandL L ∨ R < z := by omega
      cases hz' with
      | inl hlt =>
          have : afterUpdLLeft expandL L ≤ 0 :=
            afterUpdLLeft_le_zero expandL (by
              obtain ⟨_, _, hL0, _, _, _, _⟩ := hS
              exact hL0)
          omega
      | inr hgt =>
          have hout : (cfg.output.length : ℤ) ≤ R + 1 := by
            obtain ⟨_, _, _, _, _, _, h⟩ := hS
            exact h
          have hzR : z = R + 1 := by omega
          have hR : 0 ≤ R := by
            obtain ⟨_, _, _, hnR, _, _, _⟩ := hS
            omega
          by_cases hs : act.output.isSome = true
          · have hA : updRAfterAfter R = true := by
              simp [updRAfterAfter, hR]
            have hP : updRPlacedAfter cfg act R = false := by
              have hnm : ¬ ((cfg.output.length : ℤ) ≤ R) := by omega
              simp [updRPlacedAfter, hs, decide_eq_false hnm]
            have hguard :
                (updRAfterAfter R && !updRPlacedAfter cfg act R &&
                  act.output.isSome) = true := by
              simp [hA, hP, hs]
            have : needExpandRAt cfg L R act = true := by
              simp [needExpandRAt, hguard]
            exact absurd this (hn.symm ▸ Bool.false_ne_true)
          · simp [hs]
    · simp [hzlen]
  · simp [h0]

theorem updLFinalCell_inputHead_of_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ} {act : Action k Symbol State}
    {expandL : Bool}
    (hS : InSegment cfg L R)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) :
    (updLFinalCell expandL cfg L R act z).inputHead = false := by
  have hne := outside_ne_inputPos (expandL := expandL) hS hz
  simpa [updLFinalCell_inputHead, hne]

theorem updLFinalCell_workHeads_of_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ} {act : Action k Symbol State}
    {expandL : Bool} (i : Fin k)
    (hS : InSegment cfg L R)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) :
    (updLFinalCell expandL cfg L R act z).work.heads i = false := by
  have hne := outside_ne_workTapePos (expandL := expandL) hS hz i
  cases expandL
  · simp [updLFinalCell, updLCell, cycleCell, encodeColumn, hne]
  · unfold updLFinalCell
    simp only [Bool.true_and]
    have hLL : L ≠ L - 1 := by omega
    have hL0 : afterUpdLLeft true L = L - 1 := rfl
    have hLR : L ≤ R := hS.le
    have hz' : z ≠ L - 1 ∧ z ≠ L := by
      simp [hL0] at hz
      omega
    simp [hz'.1, hz'.2, updLCell, cycleCell, encodeColumn, hne]

theorem updRCell_eq_updLFinal_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    {act : Action k Symbol State} {expandL : Bool}
    (hS : InSegment cfg L R)
    (hNoLeft : noLeftExpand expandL cfg L R act)
    (hn : needExpandRAt cfg L R act = false)
    (hz : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R)) :
    updRCell expandL cfg L R act z = updLFinalCell expandL cfg L R act z := by
  have hnewI := newInputHeadMark_of_outside hS hNoLeft hz
  have hnewW : ∀ i, newWorkHeadMark cfg act z i = false :=
    fun i => newWorkHeadMark_of_outside i hS hNoLeft hz
  have hprI := pendRightInput_of_outside (expandL := expandL) hS hn hz
  have hprW : ∀ i, pendRightWork (cycleCell input cfg L R (z - 1)) act i = false :=
    fun i => pendRightWork_of_outside i (expandL := expandL) hS hn hz
  have hwrote := wroteOutput_of_outside (expandL := expandL) hS hn hz
  apply SimCell.ext'
  · simp [updRCell]
  · apply TrackCell.ext'
    · funext i
      simp [updRCell, updLFinalCell_workSymbols]
    · funext i
      have hup : updRWorkHead cfg L R act z i = false := by
        simp [updRWorkHead, hnewW i, hprW i]
      have hold :=
        updLFinalCell_workHeads_of_outside (act := act) i hS hz
      simp [updRCell, hup, hold]
  · simp [updRCell, hwrote, updLFinalCell_output]
  · have hup : updRInputHead cfg L R act z = false := by
      simp [updRInputHead, hnewI, hprI]
    have hold := updLFinalCell_inputHead_of_outside (act := act) hS hz
    simp [updRCell, hup, hold]
  · have : (updLFinalCell expandL cfg L R act z).inputHeadNew = false := by
      have := hnewI
      -- inputHeadNew = newInputHeadMark
      simpa [updLFinalCell_inputHeadNew] using this
    simp [updRCell, this]
  · have : (updLFinalCell expandL cfg L R act z).leftMark = false := by
      have hwin : afterUpdLLeft expandL L ≤ R :=
        afterUpdLLeft_le expandL hS.le
      have hne : z ≠ afterUpdLLeft expandL L := by omega
      simp [updLFinalCell_leftMark, hne]
    simp [updRCell, this]
  · have : (updLFinalCell expandL cfg L R act z).rightMark = false := by
      have hwin : afterUpdLLeft expandL L ≤ R :=
        afterUpdLLeft_le expandL hS.le
      have hne : z ≠ R := by omega
      simp [updLFinalCell_rightMark expandL cfg L R act z hS.lt, hne]
    simp [updRCell, this]
  · have : (updLFinalCell expandL cfg L R act z).origin = false := by
      have hne : z ≠ 0 := by
        have hL0 : afterUpdLLeft expandL L ≤ 0 :=
          afterUpdLLeft_le_zero expandL (by
            obtain ⟨_, _, hL0, _, _, _, _⟩ := hS
            exact hL0)
        have hR : 0 ≤ R := by
          obtain ⟨_, _, _, hnR, _, _, _⟩ := hS
          omega
        omega
      simpa [updLFinalCell_origin, hne]
    simp [updRCell, this]
  · funext i
    have : (updLFinalCell expandL cfg L R act z).workHeadsNew i = false := by
      simpa [updLFinalCell_workHeadsNew] using hnewW i
    simp [updRCell, this]

theorem RepresentsAfterUpdR_noexpand {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {expandL : Bool} {tape : BiTape (SimCell k Symbol)}
    (hS : InSegment cfg L R)
    (hNoLeft : noLeftExpand expandL cfg L R act)
    (hn : needExpandRAt cfg L R act = false)
    (hRep : RepresentsUpdR expandL cfg L R act tape R) :
    RepresentsAfterUpdR expandL false cfg L R act
      ((tape.write (packCell (updRCell expandL cfg L R act R))).optionMove
        (some Dir.left))
      (R - 1) := by
  intro z
  rw [tapeAt_write_optionMove_left, hRep z]
  have hL0leR : afterUpdLLeft expandL L ≤ R :=
    afterUpdLLeft_le expandL hS.le
  by_cases hz : z = R
  · have hfalse : ¬ (afterUpdLLeft expandL L ≤ R ∧ R < R) := by omega
    simp [hz, hfalse, updRFinalCell]
  · by_cases hin : afterUpdLLeft expandL L ≤ z ∧ z < R
    · have : afterUpdLLeft expandL L ≤ z ∧ z ≤ R := by omega
      simp [hz, hin, updRFinalCell]
    · have hout : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R) := by omega
      have heq := updRCell_eq_updLFinal_outside hS hNoLeft hn hout
      simp [hz, hin, updRFinalCell, heq]

theorem updR_step_right_noexpand (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL : Bool}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hNoLeft : noLeftExpand expandL cfg L R act)
    (hRep : RepresentsUpdR expandL cfg L R act tape R)
    (hp : s.phase = .updR) (ha : s.action = act)
    (hpi : s.pendInput =
      pendRightInput (cycleCell input cfg L R (R - 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendRightWork (cycleCell input cfg L R (R - 1)) act i)
    (hao : s.afterOrigin = updRAfterAt R)
    (hop : s.outputPlaced = updRPlacedAt cfg act R)
    (hn : needExpandRAt cfg L R act = false) :
    let c := updLFinalCell expandL cfg L R act R
    let p := updRWrite (promoteMarks (placePending c s)) s
      (s.afterOrigin || c.origin)
    let tape' := (tape.write (packCell p.1)).optionMove (some Dir.left)
    let s' := updREndState s (s.afterOrigin || c.origin) p.2
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      p.1 = updRCell expandL cfg L R act R ∧
      RepresentsAfterUpdR expandL false cfg L R act tape' (R - 1) ∧
      s'.action = act ∧
      s'.afterOrigin = updRAfterAfter R ∧
      s'.outputPlaced = updRPlacedAfter cfg act R := by
  intro c p tape' s'
  have hL0 : afterUpdLLeft expandL L ≤ R := afterUpdLLeft_le expandL hS.le
  have hread : readCell tape.head = c :=
    RepresentsUpdR_readCell hRep hL0
  have hr : c.rightMark = true := by
    have hrm : c.rightMark = decide (R = R) :=
      updLFinalCell_rightMark expandL cfg L R act R hS.lt
    simpa using hrm
  obtain ⟨hcell, hpl, hafter⟩ :=
    updR_apply_eq cfg L R act expandL s R ha hpi hpw hao hop
  have hn' : needExpandR c s (s.afterOrigin || c.origin) p.2 = false := by
    have heq := needExpandR_eq_needExpandRAt cfg L R act expandL s
      (s.afterOrigin || c.origin) p.2 ha hafter hpl
    exact heq.trans hn
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_updR_of_right_noexpand tm s tape.head hp
      (by simpa [hread] using hr)
      (by
        have : needExpandR (readCell tape.head) s
            (s.afterOrigin || (readCell tape.head).origin)
            (updRWrite (promoteMarks (placePending (readCell tape.head) s)) s
              (s.afterOrigin || (readCell tape.head).origin)).2 = false := by
          simpa [hread, c, p] using hn'
        exact this)]
    simp [hread, ha, s', tape', c, p, updREndState]
    rfl
  refine ⟨hstep, hcell, ?_, by simp [s', updREndState, ha], ?_, ?_⟩
  · have hrep' := RepresentsAfterUpdR_noexpand hS hNoLeft hn hRep
    rw [← hcell] at hrep'
    exact hrep'
  · simpa [s', updREndState] using hafter
  · simpa [s', updREndState] using hpl

theorem updRAfterAfter_succ_of_nonneg {R : ℤ} (hR : 0 ≤ R) :
    updRAfterAfter R = updRAfterAfter (R + 1) := by
  have : 0 ≤ R + 1 := by omega
  simp [updRAfterAfter, hR, this]

theorem updRPlacedAfter_pred {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State) (R : ℤ) :
    updRPlacedAt cfg act (R + 1) = updRPlacedAfter cfg act R :=
  updRPlacedAt_succ cfg act R

theorem cycleCell_blank_at_succR {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    (hS : InSegment cfg L R) :
    cycleCell input cfg L R (R + 1) = blankCell :=
  cycleCell_blank_outside hS (Or.inr (by omega))

theorem newInputHeadMark_at_succR {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (hS : InSegment cfg L R) :
    newInputHeadMark cfg act (R + 1) = false := by
  have hstay : (R + 1) ≠ (cfg.inputPos : ℤ) := by
    have := hS.inputPos_mem_afterUpdL (expandL := false)
    omega
  have hleft : (R + 1) + 1 ≠ (cfg.inputPos : ℤ) := by
    have := hS.inputPos_mem_afterUpdL (expandL := false)
    omega
  simp [newInputHeadMark, hstay, hleft]

theorem newWorkHeadMark_at_succR {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (hS : InSegment cfg L R) (i : Fin k) :
    newWorkHeadMark cfg act (R + 1) i = false := by
  have hstay : cfg.workTapePos i ≠ R + 1 := by
    have := hS.workTapePos_mem_afterUpdL (expandL := false) i
    omega
  have hleft : cfg.workTapePos i ≠ (R + 1) + 1 := by
    have := hS.workTapePos_mem_afterUpdL (expandL := false) i
    omega
  simp [newWorkHeadMark, hstay, hleft]

theorem updRInputHead_at_succR {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (hS : InSegment cfg L R) :
    updRInputHead cfg L R act (R + 1) =
      pendRightInput (cycleCell input cfg L R R) act := by
  have hz : R + 1 - 1 = R := by omega
  simp [updRInputHead, newInputHeadMark_at_succR cfg L R act hS, hz]

theorem updRWorkHead_at_succR {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ) (act : Action k Symbol State)
    (hS : InSegment cfg L R) (i : Fin k) :
    updRWorkHead cfg L R act (R + 1) i =
      pendRightWork (cycleCell input cfg L R R) act i := by
  have hz : R + 1 - 1 = R := by omega
  simp [updRWorkHead, newWorkHeadMark_at_succR cfg L R act hS i, hz]

theorem updLFinalCell_at_succR {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (hS : InSegment cfg L R) :
    updLFinalCell expandL cfg L R act (R + 1) = blankCell := by
  have hblank := cycleCell_blank_at_succR hS
  have hstay : (R + 1) ≠ (cfg.inputPos : ℤ) := by
    have := hS.inputPos_mem_afterUpdL (expandL := expandL)
    omega
  have hheads : ∀ i, cfg.workTapePos i ≠ R + 1 := by
    intro i
    have := hS.workTapePos_mem_afterUpdL (expandL := expandL) i
    omega
  have hnone : ∀ i, cfg.workTapes i (R + 1) = none := by
    intro i
    by_contra h
    obtain ⟨_, hused, _, _, _, _, _⟩ := hS
    have := hused i (R + 1) h
    omega
  have hnewI := newInputHeadMark_at_succR cfg L R act hS
  have hnewW : ∀ i, newWorkHeadMark cfg act (R + 1) i = false :=
    fun i => newWorkHeadMark_at_succR cfg L R act hS i
  have hneL : R + 1 ≠ L := by
    have := hS.le
    omega
  have hneL1 : R + 1 ≠ L - 1 := by
    have := hS.le
    omega
  have hneR : R + 1 ≠ R := by omega
  have hne0 : R + 1 ≠ 0 := by
    obtain ⟨_, _, _, hnR, _, _, _⟩ := hS
    omega
  have hwn : (fun i => newWorkHeadMark cfg act (R + 1) i) = fun _ => false :=
    funext hnewW
  cases expandL
  · apply SimCell.ext'
    · simp [updLFinalCell, updLCell, hblank, blankCell]
    · apply TrackCell.ext'
      · funext i
        simp [updLFinalCell, updLCell, wroteWork, hheads i, hnone, blankCell]
      · funext i
        simp [updLFinalCell, updLCell, cycleCell, encodeColumn, hheads i,
          blankCell]
    · simp [updLFinalCell, updLCell, hblank, blankCell]
    · simp [updLFinalCell, updLCell, cycleCell, hstay, blankCell]
    · simp [updLFinalCell, updLCell, hnewI, blankCell]
    · simp [updLFinalCell, updLCell, cycleCell, hneL, blankCell]
    · simp [updLFinalCell, updLCell, cycleCell, hneR, blankCell]
    · simp [updLFinalCell, updLCell, cycleCell, hne0, blankCell]
    · simp [updLFinalCell, updLCell, hwn, blankCell]
  · unfold updLFinalCell
    simp only [Bool.true_and]
    simp [hneL1, hneL]
    apply SimCell.ext'
    · simp [updLCell, hblank, blankCell]
    · apply TrackCell.ext'
      · funext i
        simp [updLCell, wroteWork, hheads i, hnone, blankCell]
      · funext i
        simp [updLCell, cycleCell, encodeColumn, hheads i, blankCell]
    · simp [updLCell, hblank, blankCell]
    · simp [updLCell, cycleCell, hstay, blankCell]
    · simp [updLCell, hnewI, blankCell]
    · simp [updLCell, cycleCell, hneL, blankCell]
    · simp [updLCell, cycleCell, hneR, blankCell]
    · simp [updLCell, cycleCell, hne0, blankCell]
    · simp [updLCell, hwn, blankCell]

theorem expandR_payload_eq {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (expandL : Bool)
    (s : SimState k Symbol State)
    (hS : InSegment cfg L R) (ha : s.action = act)
    (hpi : s.pendInput = pendRightInput (cycleCell input cfg L R R) act)
    (hpw : ∀ i, s.pendWork i =
      pendRightWork (cycleCell input cfg L R R) act i)
    (hao : s.afterOrigin = updRAfterAfter R)
    (hop : s.outputPlaced = updRPlacedAfter cfg act R) :
    let cNew : SimCell k Symbol :=
      { blankCell (k := k) (Symbol := Symbol) with
        rightMark := true
        inputHeadNew := s.pendInput
        workHeadsNew := s.pendWork }
    let cNew' := promoteMarks cNew
    let p := updRWrite cNew' s s.afterOrigin
    p.1 = { updRCell expandL cfg L R act (R + 1) with rightMark := true } ∧
      p.2 = updRPlacedAfter cfg act (R + 1) ∧
      s.afterOrigin = updRAfterAfter (R + 1) := by
  intro cNew cNew' p
  have hR : 0 ≤ R := by
    obtain ⟨_, _, _, hnR, _, _, _⟩ := hS
    omega
  have hafter' : s.afterOrigin = updRAfterAfter (R + 1) := by
    rw [hao, updRAfterAfter_succ_of_nonneg hR]
  have hop' : s.outputPlaced = updRPlacedAt cfg act (R + 1) := by
    simpa [updRPlacedAt_succ] using hop
  have hout : cNew'.output = outputAt cfg.output (R + 1) := by
    have : outputAt cfg.output (R + 1) = none := by
      have : (cfg.output.length : ℤ) ≤ R + 1 := by
        obtain ⟨_, _, _, _, _, _, h⟩ := hS
        exact h
      exact outputAt_of_ge this
    simp [cNew', promoteMarks, cNew, blankCell, this]
  obtain ⟨hcell, hpl⟩ :=
    updRWrite_spec cfg act cNew' s s.afterOrigin (R + 1) ha hop' hafter' hout
  have hprom :
      cNew' =
        { blankCell (k := k) (Symbol := Symbol) with
          rightMark := true
          inputHead := s.pendInput
          work := ⟨fun _ => none, s.pendWork⟩ } := by
    apply SimCell.ext' <;> simp [cNew', cNew, promoteMarks, blankCell, placePending]
  refine ⟨?_, hpl, hafter'⟩
  · have hfinal := updLFinalCell_at_succR expandL cfg L R act hS
    have hin := updRInputHead_at_succR cfg L R act hS
    have hw : ∀ i, updRWorkHead cfg L R act (R + 1) i =
        pendRightWork (cycleCell input cfg L R R) act i :=
      fun i => updRWorkHead_at_succR cfg L R act hS i
    have hsym : ∀ i, wroteWork cfg act (R + 1) i = none := by
      intro i
      have hheads : cfg.workTapePos i ≠ R + 1 := by
        have := hS.workTapePos_mem_afterUpdL (expandL := expandL) i
        omega
      have hnone : cfg.workTapes i (R + 1) = none := by
        by_contra h
        obtain ⟨_, hused, _, _, _, _, _⟩ := hS
        have := hused i (R + 1) h
        omega
      simp [wroteWork, hheads, hnone]
    calc
      p.1 = { cNew' with output := wroteOutput cfg act (R + 1) } := hcell
      _ = { updRCell expandL cfg L R act (R + 1) with rightMark := true } := by
          rw [hprom]
          apply SimCell.ext'
          · simp [updRCell, hfinal, blankCell]
          · apply TrackCell.ext'
            · funext i
              simp [updRCell, hfinal, updLFinalCell_workSymbols, hsym i, blankCell]
            · funext i
              simp [updRCell, hw i, hpi, hpw i]
          · simp [updRCell]
          · simp [updRCell, hin, hpi]
          · simp [updRCell, blankCell]
          · simp [updRCell, hfinal, blankCell]
          · simp [updRCell]
          · simp [updRCell, hfinal, blankCell]
          · simp [updRCell, blankCell]

theorem RepresentsUpdR_write_rightMark_cleared {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {expandL : Bool} {tape : BiTape (SimCell k Symbol)}
    (hS : InSegment cfg L R)
    (hRep : RepresentsUpdR expandL cfg L R act tape R) :
    ∀ z, tapeAt
        ((tape.write (packCell
          { updRCell expandL cfg L R act R with rightMark := false })).optionMove
          (some Dir.right))
        (R + 1) z =
      packCell (if z = R then
                  { updRCell expandL cfg L R act R with rightMark := false }
                else if afterUpdLLeft expandL L ≤ z ∧ z < R then
                  updRCell expandL cfg L R act z
                else updLFinalCell expandL cfg L R act z) := by
  intro z
  rw [tapeAt_write_optionMove_right, hRep z]
  have hL0 : afterUpdLLeft expandL L ≤ R := afterUpdLLeft_le expandL hS.le
  by_cases hz : z = R
  · have hfalse : ¬ (afterUpdLLeft expandL L ≤ R ∧ R < R) := by omega
    simp [hz, hfalse]
  · by_cases hin : afterUpdLLeft expandL L ≤ z ∧ z < R
    · simp [hz, hin]
    · have hfalse : ¬ (afterUpdLLeft expandL L ≤ z ∧ z < R) := hin
      simp [hz, hfalse]

theorem updR_step_right_expand (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL : Bool}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsUpdR expandL cfg L R act tape R)
    (hp : s.phase = .updR) (ha : s.action = act)
    (hpi : s.pendInput =
      pendRightInput (cycleCell input cfg L R (R - 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendRightWork (cycleCell input cfg L R (R - 1)) act i)
    (hao : s.afterOrigin = updRAfterAt R)
    (hop : s.outputPlaced = updRPlacedAt cfg act R)
    (he : needExpandRAt cfg L R act = true) :
    let c := updLFinalCell expandL cfg L R act R
    let p := updRWrite (promoteMarks (placePending c s)) s
      (s.afterOrigin || c.origin)
    let tape' := (tape.write (packCell { p.1 with rightMark := false })).optionMove
      (some Dir.right)
    let s' : SimState k Symbol State :=
      { s with
        phase := .expandR
        pendInput := pendRightInput (cycleCell input cfg L R R) act
        pendWork := fun i => pendRightWork (cycleCell input cfg L R R) act i
        afterOrigin := s.afterOrigin || c.origin
        outputPlaced := p.2 }
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      p.1 = updRCell expandL cfg L R act R ∧
      s'.action = act ∧
      s'.afterOrigin = updRAfterAfter R ∧
      s'.outputPlaced = updRPlacedAfter cfg act R ∧
      s'.pendInput = pendRightInput (cycleCell input cfg L R R) act ∧
      (∀ i, s'.pendWork i =
        pendRightWork (cycleCell input cfg L R R) act i) := by
  intro c p tape' s'
  have hL0 : afterUpdLLeft expandL L ≤ R := afterUpdLLeft_le expandL hS.le
  have hread : readCell tape.head = c :=
    RepresentsUpdR_readCell hRep hL0
  have hr : c.rightMark = true := by
    have hrm : c.rightMark = decide (R = R) :=
      updLFinalCell_rightMark expandL cfg L R act R hS.lt
    simpa using hrm
  obtain ⟨hcell, hpl, hafter⟩ :=
    updR_apply_eq cfg L R act expandL s R ha hpi hpw hao hop
  have he' : needExpandR c s (s.afterOrigin || c.origin) p.2 = true := by
    have heq := needExpandR_eq_needExpandRAt cfg L R act expandL s
      (s.afterOrigin || c.origin) p.2 ha hafter hpl
    exact heq.trans he
  have hpiC : pendRightInput c act =
      pendRightInput (cycleCell input cfg L R R) act :=
    pendRightInput_updLFinalCell expandL cfg L R act R
  have hpwC : ∀ i, pendRightWork c act i =
      pendRightWork (cycleCell input cfg L R R) act i :=
    fun i => pendRightWork_updLFinalCell expandL cfg L R act R i
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_updR_of_right_expand tm s tape.head hp
      (by simpa [hread] using hr)
      (by
        have : needExpandR (readCell tape.head) s
            (s.afterOrigin || (readCell tape.head).origin)
            (updRWrite (promoteMarks (placePending (readCell tape.head) s)) s
              (s.afterOrigin || (readCell tape.head).origin)).2 = true := by
          simpa [hread, c, p] using he'
        exact this)]
    have hpendW :
        (fun i => pendRightWork c act i) =
          (fun i => pendRightWork (cycleCell input cfg L R R) act i) :=
      funext hpwC
    simp [hread, ha, s', tape', c, p, hpiC, hpendW]
    rfl
  refine ⟨hstep, hcell, by simp [s', ha], ?_, ?_, by simp [s'], fun i => by simp [s']⟩
  · simpa [s'] using hafter
  · simpa [s'] using hpl

theorem expandR_step (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL : Bool}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R) (ha : s.action = act)
    (hp : s.phase = .expandR)
    (hpi : s.pendInput = pendRightInput (cycleCell input cfg L R R) act)
    (hpw : ∀ i, s.pendWork i =
      pendRightWork (cycleCell input cfg L R R) act i)
    (hao : s.afterOrigin = updRAfterAfter R)
    (hop : s.outputPlaced = updRPlacedAfter cfg act R)
    (htape : ∀ z, tapeAt tape (R + 1) z =
      packCell (if z = R then
                  { updRCell expandL cfg L R act R with rightMark := false }
                else if afterUpdLLeft expandL L ≤ z ∧ z < R then
                  updRCell expandL cfg L R act z
                else updLFinalCell expandL cfg L R act z)) :
    let cNew : SimCell k Symbol :=
      { blankCell (k := k) (Symbol := Symbol) with
        rightMark := true
        inputHeadNew := s.pendInput
        workHeadsNew := s.pendWork }
    let p := updRWrite (promoteMarks cNew) s s.afterOrigin
    let tape' := (tape.write (packCell p.1)).optionMove (some Dir.left)
    let s' := updREndState s s.afterOrigin p.2
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      p.1 = { updRCell expandL cfg L R act (R + 1) with rightMark := true } ∧
      s'.action = act ∧
      s'.afterOrigin = updRAfterAfter (R + 1) ∧
      s'.outputPlaced = updRPlacedAfter cfg act (R + 1) := by
  intro cNew p tape' s'
  obtain ⟨hpay, hpl, hafter'⟩ :=
    expandR_payload_eq cfg L R act expandL s hS ha hpi hpw hao hop
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_expandR tm s tape.head hp]
    simp [cNew, p, tape', s', updREndState]
    rfl
  refine ⟨hstep, hpay, by simp [s', updREndState, ha], ?_, ?_⟩
  · simpa [s', updREndState, p, cNew] using hafter'
  · simpa [s', updREndState, p, cNew] using hpl

theorem pendRightInput_of_far {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (act : Action k Symbol State) {expandL : Bool}
    (hS : InSegment cfg L R)
    (hz : z < afterUpdLLeft expandL L ∨ R + 1 < z) :
    pendRightInput (cycleCell input cfg L R (z - 1)) act = false :=
  pendRightInput_outside (act := act) hS (by
    have := afterUpdLLeft_le_L expandL L
    omega)

theorem pendRightWork_of_far {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (act : Action k Symbol State) {expandL : Bool} (i : Fin k)
    (hS : InSegment cfg L R)
    (hz : z < afterUpdLLeft expandL L ∨ R + 1 < z) :
    pendRightWork (cycleCell input cfg L R (z - 1)) act i = false :=
  pendRightWork_outside (act := act) i hS (by
    have := afterUpdLLeft_le_L expandL L
    omega)

theorem wroteOutput_of_far {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (act : Action k Symbol State) {expandL : Bool}
    (hS : InSegment cfg L R)
    (hz : z < afterUpdLLeft expandL L ∨ R + 1 < z) :
    wroteOutput cfg act z = outputAt cfg.output z := by
  unfold wroteOutput placedOutput
  by_cases h0 : 0 ≤ z
  · by_cases hzlen : z = (cfg.output.length : ℤ)
    · have hL0 : afterUpdLLeft expandL L ≤ 0 :=
        afterUpdLLeft_le_zero expandL (by
          obtain ⟨_, _, hL0, _, _, _, _⟩ := hS
          exact hL0)
      have hout : (cfg.output.length : ℤ) ≤ R + 1 := by
        obtain ⟨_, _, _, _, _, _, h⟩ := hS
        exact h
      omega
    · simp [hzlen]
  · simp [h0]

theorem updRCell_eq_updLFinal_far {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (act : Action k Symbol State) {expandL : Bool}
    (hS : InSegment cfg L R)
    (hNoLeft : noLeftExpand expandL cfg L R act)
    (hz : z < afterUpdLLeft expandL L ∨ R + 1 < z) :
    updRCell expandL cfg L R act z = updLFinalCell expandL cfg L R act z := by
  have hout : ¬ (afterUpdLLeft expandL L ≤ z ∧ z ≤ R) := by omega
  have hnewI := newInputHeadMark_of_outside hS hNoLeft hout
  have hnewW : ∀ i, newWorkHeadMark cfg act z i = false :=
    fun i => newWorkHeadMark_of_outside i hS hNoLeft hout
  have hprI := pendRightInput_of_far (expandL := expandL) act hS hz
  have hprW : ∀ i, pendRightWork (cycleCell input cfg L R (z - 1)) act i = false :=
    fun i => pendRightWork_of_far (expandL := expandL) act i hS hz
  have hwrote := wroteOutput_of_far (expandL := expandL) act hS hz
  apply SimCell.ext'
  · simp [updRCell]
  · apply TrackCell.ext'
    · funext i
      simp [updRCell, updLFinalCell_workSymbols]
    · funext i
      have hup : updRWorkHead cfg L R act z i = false := by
        simp [updRWorkHead, hnewW i, hprW i]
      have hold :=
        updLFinalCell_workHeads_of_outside (act := act) i hS hout
      simp [updRCell, hup, hold]
  · simp [updRCell, hwrote, updLFinalCell_output]
  · have hup : updRInputHead cfg L R act z = false := by
      simp [updRInputHead, hnewI, hprI]
    have hold := updLFinalCell_inputHead_of_outside (act := act) hS hout
    simp [updRCell, hup, hold]
  · have : (updLFinalCell expandL cfg L R act z).inputHeadNew = false := by
      simpa [updLFinalCell_inputHeadNew] using hnewI
    simp [updRCell, this]
  · have : (updLFinalCell expandL cfg L R act z).leftMark = false := by
      have hwin : afterUpdLLeft expandL L ≤ R :=
        afterUpdLLeft_le expandL hS.le
      have hne : z ≠ afterUpdLLeft expandL L := by omega
      simp [updLFinalCell_leftMark, hne]
    simp [updRCell, this]
  · have : (updLFinalCell expandL cfg L R act z).rightMark = false := by
      have hwin : afterUpdLLeft expandL L ≤ R :=
        afterUpdLLeft_le expandL hS.le
      have hne : z ≠ R := by omega
      simp [updLFinalCell_rightMark expandL cfg L R act z hS.lt, hne]
    simp [updRCell, this]
  · have : (updLFinalCell expandL cfg L R act z).origin = false := by
      have hne : z ≠ 0 := by
        have hL0 : afterUpdLLeft expandL L ≤ 0 :=
          afterUpdLLeft_le_zero expandL (by
            obtain ⟨_, _, hL0, _, _, _, _⟩ := hS
            exact hL0)
        have hR : 0 ≤ R := by
          obtain ⟨_, _, _, hnR, _, _, _⟩ := hS
          omega
        omega
      simpa [updLFinalCell_origin, hne]
    simp [updRCell, this]
  · funext i
    have : (updLFinalCell expandL cfg L R act z).workHeadsNew i = false := by
      simpa [updLFinalCell_workHeadsNew] using hnewW i
    simp [updRCell, this]

theorem RepresentsAfterUpdR_expand {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    (act : Action k Symbol State) {expandL : Bool}
    {tape : BiTape (SimCell k Symbol)}
    (hS : InSegment cfg L R)
    (hNoLeft : noLeftExpand expandL cfg L R act)
    (htape : ∀ z, tapeAt tape (R + 1) z =
      packCell (if z = R then
                  { updRCell expandL cfg L R act R with rightMark := false }
                else if afterUpdLLeft expandL L ≤ z ∧ z < R then
                  updRCell expandL cfg L R act z
                else updLFinalCell expandL cfg L R act z)) :
    RepresentsAfterUpdR expandL true cfg L R act
      ((tape.write (packCell
        { updRCell expandL cfg L R act (R + 1) with rightMark := true })).optionMove
        (some Dir.left))
      R := by
  intro z
  have hpos : R = (R + 1) - 1 := by omega
  rw [hpos, tapeAt_write_optionMove_left, htape z]
  have hL0leR : afterUpdLLeft expandL L ≤ R :=
    afterUpdLLeft_le expandL hS.le
  by_cases hz1 : z = R + 1
  · have hneR : z ≠ R := by omega
    have hnotin : ¬ (afterUpdLLeft expandL L ≤ z ∧ z < R) := by omega
    simp [hz1, hneR, hnotin, updRFinalCell]
  · by_cases hzR : z = R
    · have hnotin : ¬ (afterUpdLLeft expandL L ≤ R ∧ R < R) := by omega
      simp [hz1, hzR, hnotin, updRFinalCell]
    · by_cases hin : afterUpdLLeft expandL L ≤ z ∧ z < R
      · simp [hz1, hzR, hin, updRFinalCell]
      · have hfar : z < afterUpdLLeft expandL L ∨ R + 1 < z := by omega
        have heq := updRCell_eq_updLFinal_far (expandL := expandL) act hS
          hNoLeft hfar
        simp [hz1, hzR, hin, updRFinalCell, heq]

/-- Mid-window walk of the right-update pass, starting at `pos` in the
post-`updL` window, and finishing in the home phase. The bound is
`(R - pos).toNat + 2`, which covers the final no-expand step or the
two-step right expansion. -/
theorem updR_pass_from (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL : Bool}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hNoLeft : noLeftExpand expandL cfg L R act)
    (hRep : RepresentsUpdR expandL cfg L R act tape pos)
    (hp : s.phase = .updR) (ha : s.action = act)
    (hpi : s.pendInput =
      pendRightInput (cycleCell input cfg L R (pos - 1)) act)
    (hpw : ∀ i, s.pendWork i =
      pendRightWork (cycleCell input cfg L R (pos - 1)) act i)
    (hao : s.afterOrigin = updRAfterAt pos)
    (hop : s.outputPlaced = updRPlacedAt cfg act pos)
    (hposL : afterUpdLLeft expandL L ≤ pos) (hposR : pos ≤ R) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (expandR : Bool),
      RepresentsAfterUpdR expandL expandR cfg L R act tape'
        (if expandR then R else R - 1) ∧
      expandR = needExpandRAt cfg L R act ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩
        ⟨some (updREndState s
          (if expandR then updRAfterAfter (R + 1) else updRAfterAfter R)
          (if expandR then updRPlacedAfter cfg act (R + 1)
            else updRPlacedAfter cfg act R)),
          tape'⟩
        ((R - pos).toNat + 2) := by
  induction hn : (R - pos).toNat generalizing pos tape s with
  | zero =>
    have hposEq : pos = R := by omega
    cases hposEq
    by_cases he : needExpandRAt cfg L R act = true
    · let c := updLFinalCell expandL cfg L R act R
      let p := updRWrite (promoteMarks (placePending c s)) s
        (s.afterOrigin || c.origin)
      let midTape :=
        (tape.write (packCell { p.1 with rightMark := false })).optionMove
          (some Dir.right)
      let midState : SimState k Symbol State :=
        { s with
          phase := .expandR
          pendInput := pendRightInput (cycleCell input cfg L R R) act
          pendWork := fun i =>
            pendRightWork (cycleCell input cfg L R R) act i
          afterOrigin := s.afterOrigin || c.origin
          outputPlaced := p.2 }
      obtain ⟨hstep, hcell, ha', hafter', hpl', hpi', hpw'⟩ :=
        updR_step_right_expand (tm := tm) (cfg := cfg) hS hRep hp ha
          hpi hpw hao hop he
      have htape : ∀ z, tapeAt midTape (R + 1) z =
          packCell (if z = R then
                      { updRCell expandL cfg L R act R with rightMark := false }
                    else if afterUpdLLeft expandL L ≤ z ∧ z < R then
                      updRCell expandL cfg L R act z
                    else updLFinalCell expandL cfg L R act z) := by
        intro z
        simp only [midTape]
        rw [hcell]
        exact RepresentsUpdR_write_rightMark_cleared
          (expandL := expandL) (cfg := cfg) (L := L) (R := R)
          (act := act) hS hRep z
      have hmidA : midState.action = act := by simp [midState, ha]
      have hmidP : midState.phase = .expandR := by simp [midState]
      have hmidI : midState.pendInput =
          pendRightInput (cycleCell input cfg L R R) act := by simp [midState]
      have hmidW : ∀ i, midState.pendWork i =
          pendRightWork (cycleCell input cfg L R R) act i := by
        intro i; simp [midState]
      have hmidO : midState.afterOrigin = updRAfterAfter R := by
        simpa [midState] using hafter'
      have hmidPl : midState.outputPlaced = updRPlacedAfter cfg act R := by
        simpa [midState] using hpl'
      obtain ⟨hstep2, hpay, ha2, hafter2, hpl2⟩ :=
        expandR_step (tm := tm) (cfg := cfg) (act := act) (expandL := expandL)
          (tape := midTape) (s := midState) hS hmidA hmidP hmidI hmidW
          hmidO hmidPl htape
      let endTape :=
        (midTape.write (packCell
          { updRCell expandL cfg L R act (R + 1) with rightMark := true })).optionMove
          (some Dir.left)
      have hRep2 := RepresentsAfterUpdR_expand (expandL := expandL) act hS
        hNoLeft htape
      refine ⟨endTape, true, hRep2, he.symm, ?_⟩
      have h1 : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some s, tape⟩ ⟨some midState, midTape⟩ 1 :=
        RelatesWithinSteps.single hstep
      have h2 : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some midState, midTape⟩
          ⟨some (updREndState s (updRAfterAfter (R + 1))
            (updRPlacedAfter cfg act (R + 1))), endTape⟩ 1 := by
        have h2' : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
            ⟨some midState, midTape⟩
            ⟨some (updREndState midState midState.afterOrigin
              (updRWrite (promoteMarks
                { blankCell (k := k) (Symbol := Symbol) with
                  rightMark := true
                  inputHeadNew := midState.pendInput
                  workHeadsNew := midState.pendWork })
                midState midState.afterOrigin).2),
              (midTape.write (packCell
                (updRWrite (promoteMarks
                  { blankCell (k := k) (Symbol := Symbol) with
                    rightMark := true
                    inputHeadNew := midState.pendInput
                    workHeadsNew := midState.pendWork })
                  midState midState.afterOrigin).1)).optionMove
                (some Dir.left)⟩ 1 :=
          RelatesWithinSteps.single hstep2
        have hafterEq : midState.afterOrigin = updRAfterAfter (R + 1) := by
          simpa [updREndState] using hafter2
        have hplEq :
            (updRWrite (promoteMarks
              { blankCell (k := k) (Symbol := Symbol) with
                rightMark := true
                inputHeadNew := midState.pendInput
                workHeadsNew := midState.pendWork })
              midState midState.afterOrigin).2 =
            updRPlacedAfter cfg act (R + 1) := by
          simpa [updREndState] using hpl2
        have hendSt :
            updREndState midState midState.afterOrigin
              (updRWrite (promoteMarks
                { blankCell (k := k) (Symbol := Symbol) with
                  rightMark := true
                  inputHeadNew := midState.pendInput
                  workHeadsNew := midState.pendWork })
                midState midState.afterOrigin).2 =
            updREndState s (updRAfterAfter (R + 1))
              (updRPlacedAfter cfg act (R + 1)) := by
          simp only [updREndState, midState]
          simp only [midState] at hafterEq hplEq
          apply SimState.ext'
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact hafterEq
          · exact hplEq
        have hendTp :
            (midTape.write (packCell
              (updRWrite (promoteMarks
                { blankCell (k := k) (Symbol := Symbol) with
                  rightMark := true
                  inputHeadNew := midState.pendInput
                  workHeadsNew := midState.pendWork })
                midState midState.afterOrigin).1)).optionMove
              (some Dir.left) = endTape := by
          refine congrArg (fun c =>
            (midTape.write (packCell c)).optionMove (some Dir.left)) ?_
          exact hpay
        rw [hendSt, hendTp] at h2'
        exact h2'
      have hsum := RelatesWithinSteps.trans h1 h2
      have : (R - R).toNat + 2 = 2 := by simp
      simpa [this] using hsum
    · have hnE : needExpandRAt cfg L R act = false :=
        Bool.eq_false_of_ne_true he
      let c := updLFinalCell expandL cfg L R act R
      let p := updRWrite (promoteMarks (placePending c s)) s
        (s.afterOrigin || c.origin)
      let endTape := (tape.write (packCell p.1)).optionMove (some Dir.left)
      obtain ⟨hstep, hcell, hRep', ha', hafter', hpl'⟩ :=
        updR_step_right_noexpand (tm := tm) (cfg := cfg) hS hNoLeft hRep
          hp ha hpi hpw hao hop hnE
      refine ⟨endTape, false, hRep', hnE.symm, ?_⟩
      have hrel : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some s, tape⟩
          ⟨some (updREndState s (s.afterOrigin || c.origin) p.2), endTape⟩ 1 :=
        RelatesWithinSteps.single hstep
      have hendSt :
          updREndState s (s.afterOrigin || c.origin) p.2 =
          updREndState s (updRAfterAfter R) (updRPlacedAfter cfg act R) :=
        congrArg₂ (updREndState s) hafter' hpl'
      have hrel' : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some s, tape⟩
          ⟨some (updREndState s (updRAfterAfter R)
            (updRPlacedAfter cfg act R)), endTape⟩ 1 := by
        simpa [hendSt] using hrel
      have hrel'' : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some s, tape⟩
          ⟨some (updREndState s
            (if false then updRAfterAfter (R + 1) else updRAfterAfter R)
            (if false then updRPlacedAfter cfg act (R + 1)
              else updRPlacedAfter cfg act R)),
            endTape⟩
          ((R - R).toNat + 2) :=
        RelatesWithinSteps.mono (by simp) hrel'
      simpa using hrel''
  | succ n ih =>
    have hlt : pos < R := by omega
    let c := updLFinalCell expandL cfg L R act pos
    let p := updRWrite (promoteMarks (placePending c s)) s
      (s.afterOrigin || c.origin)
    let sMid : SimState k Symbol State :=
      { s with
        phase := .updR
        pendInput := pendRightInput c act
        pendWork := fun i => pendRightWork c act i
        afterOrigin := s.afterOrigin || c.origin
        outputPlaced := p.2 }
    let tapeMid := (tape.write (packCell p.1)).optionMove (some Dir.right)
    obtain ⟨hstep, hcell, hRep', ha', hpi', hpw', hao', hop'⟩ :=
      updR_step_mid (tm := tm) (cfg := cfg) (expandL := expandL) hS hRep
        hp ha hpi hpw hao hop hposL hlt
    have hnat : (R - (pos + 1)).toNat = n := by
      have hsub : R - (pos + 1) = (R - pos) - 1 := by ring
      rw [hsub, toNat_sub_one (by omega), hn]
      simp
    obtain ⟨tape'', expandR, hRep'', heqR, hrel⟩ :=
      ih (tape := tapeMid) (s := sMid) (pos := pos + 1)
        hRep' (by simp [sMid]) ha'
        (by simpa [sMid] using hpi')
        (by intro i; simpa [sMid] using hpw' i)
        (by simpa [sMid] using hao')
        (by simpa [sMid] using hop')
        (by omega) (by omega) hnat
    have hend : updREndState sMid
        (if expandR then updRAfterAfter (R + 1) else updRAfterAfter R)
        (if expandR then updRPlacedAfter cfg act (R + 1)
          else updRPlacedAfter cfg act R) =
      updREndState s
        (if expandR then updRAfterAfter (R + 1) else updRAfterAfter R)
        (if expandR then updRPlacedAfter cfg act (R + 1)
          else updRPlacedAfter cfg act R) := by
      simp [updREndState, sMid]
    rw [hend] at hrel
    have hfirst : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some sMid, tapeMid⟩ 1 :=
      RelatesWithinSteps.single hstep
    have hsum := RelatesWithinSteps.trans hfirst hrel
    refine ⟨tape'', expandR, hRep'', heqR, ?_⟩
    have hbound : 1 + (n + 2) = n + 1 + 2 := by omega
    rwa [← hbound]

/-- Full right-update pass, starting at the post-`updL` left mark with
empty pending flags (as after `updL_pass`). -/
theorem updR_pass (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL : Bool}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hNoLeft : noLeftExpand expandL cfg L R act)
    (hRep : RepresentsAfterUpdL expandL cfg L R act tape
      (afterUpdLLeft expandL L))
    (hp : s.phase = .updR) (ha : s.action = act)
    (hpi : s.pendInput = false)
    (hpw : s.pendWork = fun _ => false)
    (hao : s.afterOrigin = false)
    (hop : s.outputPlaced = false) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (expandR : Bool),
      RepresentsAfterUpdR expandL expandR cfg L R act tape'
        (if expandR then R else R - 1) ∧
      expandR = needExpandRAt cfg L R act ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩
        ⟨some (updREndState s
          (if expandR then updRAfterAfter (R + 1) else updRAfterAfter R)
          (if expandR then updRPlacedAfter cfg act (R + 1)
            else updRPlacedAfter cfg act R)),
          tape'⟩
        ((R - afterUpdLLeft expandL L).toNat + 2) := by
  let L0 := afterUpdLLeft expandL L
  have hL0le : L0 ≤ R := afterUpdLLeft_le expandL hS.le
  have hL0le0 : L0 ≤ 0 :=
    afterUpdLLeft_le_zero expandL (by
      obtain ⟨_, _, hL0, _, _, _, _⟩ := hS
      exact hL0)
  have hRep' : RepresentsUpdR expandL cfg L R act tape L0 :=
    RepresentsUpdR_of_RepresentsAfterUpdL hRep (by simp [L0])
  have hpi' : s.pendInput =
      pendRightInput (cycleCell input cfg L R (L0 - 1)) act := by
    rw [hpi, pendRightInput_outside (act := act) hS (Or.inl (by
      have := afterUpdLLeft_le_L expandL L
      simp [L0]
      omega))]
  have hpw' : ∀ i, s.pendWork i =
      pendRightWork (cycleCell input cfg L R (L0 - 1)) act i := by
    intro i
    rw [show s.pendWork i = false from by simp [hpw],
      pendRightWork_outside (act := act) i hS (Or.inl (by
        have := afterUpdLLeft_le_L expandL L
        simp [L0]
        omega))]
  have hao' : s.afterOrigin = updRAfterAt L0 := by
    have hlt : L0 - 1 < 0 := by
      have := hL0le0
      omega
    have hnot : ¬ (0 ≤ L0 - 1) := by omega
    rw [hao, updRAfterAt, decide_eq_false hnot]
  have hop' : s.outputPlaced = updRPlacedAt cfg act L0 := by
    have hnot : ¬ ((cfg.output.length : ℤ) ≤ L0 - 1) := by
      have hlen : 0 ≤ (cfg.output.length : ℤ) := Int.natCast_nonneg _
      have := hL0le0
      omega
    have hdec : (decide ((cfg.output.length : ℤ) ≤ L0 - 1) : Bool) = false :=
      decide_eq_false hnot
    simp [hop, updRPlacedAt, hdec]
  simpa [L0] using
    updR_pass_from (tm := tm) (cfg := cfg) (expandL := expandL) hS hNoLeft
      hRep' hp ha hpi' hpw' hao' hop' (by simp [L0]) hL0le

theorem updRCell_leftMark {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    (updRCell expandL cfg L R act z).leftMark =
      decide (z = afterUpdLLeft expandL L) := by
  simp [updRCell, updLFinalCell_leftMark]

theorem updRFinalCell_leftMark {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    (expandL expandR : Bool) (act : Action k Symbol State) (z : ℤ)
    (hS : InSegment cfg L R) :
    (updRFinalCell expandL expandR cfg L R act z).leftMark =
      decide (z = afterUpdLLeft expandL L) := by
  have hL0leR : afterUpdLLeft expandL L ≤ R := afterUpdLLeft_le expandL hS.le
  have hL0le0 : afterUpdLLeft expandL L ≤ 0 :=
    afterUpdLLeft_le_zero expandL (by
      obtain ⟨_, _, hL0, _, _, _, _⟩ := hS
      exact hL0)
  have hnR : (input.length : ℤ) + 1 ≤ R := by
    obtain ⟨_, _, _, h, _, _, _⟩ := hS
    exact h
  have hR : 0 ≤ R := by omega
  have hneR : afterUpdLLeft expandL L ≠ R := by omega
  have hneR1 : afterUpdLLeft expandL L ≠ R + 1 := by omega
  unfold updRFinalCell
  by_cases he : expandR = true
  · simp [he]
    by_cases hz1 : z = R + 1
    · simp [hz1, updRCell_leftMark, decide_eq_false (Ne.symm hneR1)]
    · by_cases hzR : z = R
      · simp [hz1, hzR, updRCell_leftMark, decide_eq_false (Ne.symm hneR)]
      · simp [hz1, hzR, updRCell_leftMark]
  · simp [he, updRCell_leftMark]

theorem RepresentsAfterUpdR_readCell {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {expandL expandR : Bool} {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsAfterUpdR expandL expandR cfg L R act tape pos) :
    readCell tape.head = updRFinalCell expandL expandR cfg L R act pos := by
  have hhead := h pos
  rw [← tapeAt_at_pos, hhead, readCell_packCell]

theorem RepresentsAfterUpdR_write_self_moveLeft {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {expandL expandR : Bool} {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (hRep : RepresentsAfterUpdR expandL expandR cfg L R act tape pos) :
    RepresentsAfterUpdR expandL expandR cfg L R act
      ((tape.write (packCell
        (updRFinalCell expandL expandR cfg L R act pos))).optionMove
        (some Dir.left))
      (pos - 1) := by
  intro z
  rw [tapeAt_write_optionMove_left, hRep z]
  by_cases hz : z = pos
  · simp [hz]
  · simp [hz]

theorem RepresentsAfterUpdR_write_self_stay {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ} {act : Action k Symbol State}
    {expandL expandR : Bool} {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (hRep : RepresentsAfterUpdR expandL expandR cfg L R act tape pos) :
    RepresentsAfterUpdR expandL expandR cfg L R act
      ((tape.write (packCell
        (updRFinalCell expandL expandR cfg L R act pos))).optionMove none)
      pos := by
  intro z
  rw [tapeAt_write_optionMove_none, hRep z]
  by_cases hz : z = pos
  · simp [hz]
  · simp [hz]

theorem simTr_home_of_not_left (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .home) (hl : (readCell cell).leftMark = false) :
    simTr tm s cell =
      (⟨packCell (readCell cell), some Dir.left⟩,
        some { s with phase := .home }) := by
  unfold simTr
  rw [hp]
  simp [hl]

theorem simTr_home_of_left_continue (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    {q : State}
    (hp : s.phase = .home) (hl : (readCell cell).leftMark = true)
    (hq : s.action.state = some q) :
    simTr tm s cell =
      (⟨packCell (readCell cell), none⟩,
        some (s.resetCollect (some q))) := by
  unfold simTr
  rw [hp]
  simp [hl, hq, SimState.resetCollect]

theorem simTr_home_of_left_halt (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .home) (hl : (readCell cell).leftMark = true)
    (hq : s.action.state = none) :
    simTr tm s cell =
      (⟨packCell (readCell cell), none⟩,
        some { s with
          phase := .postR
          afterOrigin := false
          outputPlaced := false }) := by
  unfold simTr
  rw [hp]
  simp [hl, hq]

/-- Control state after the home pass reaches the left mark. -/
def homeEndState (s : SimState k Symbol State) : SimState k Symbol State :=
  match s.action.state with
  | none =>
      { s with
        phase := .postR
        afterOrigin := false
        outputPlaced := false }
  | some q => s.resetCollect (some q)

theorem homeEndState_of_mid (s : SimState k Symbol State) :
    homeEndState { s with phase := .home } = homeEndState s := by
  unfold homeEndState SimState.resetCollect
  cases s.action.state <;> simp

theorem home_step_mid (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL expandR : Bool}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsAfterUpdR expandL expandR cfg L R act tape pos)
    (hp : s.phase = .home)
    (hne : pos ≠ afterUpdLLeft expandL L) :
    let c := updRFinalCell expandL expandR cfg L R act pos
    let tape' := (tape.write (packCell c)).optionMove (some Dir.left)
    let s' : SimState k Symbol State := { s with phase := .home }
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      RepresentsAfterUpdR expandL expandR cfg L R act tape' (pos - 1) := by
  intro c tape' s'
  have hread : readCell tape.head = c :=
    RepresentsAfterUpdR_readCell hRep
  have hl : c.leftMark = false := by
    rw [updRFinalCell_leftMark (expandL := expandL) (expandR := expandR)
      act pos hS, decide_eq_false hne]
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_home_of_not_left tm s tape.head hp
      (by simpa [hread] using hl)]
    simp [hread, s', tape', c]
    rfl
  exact ⟨hstep, RepresentsAfterUpdR_write_self_moveLeft hRep⟩

theorem home_step_left (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL expandR : Bool}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsAfterUpdR expandL expandR cfg L R act tape
      (afterUpdLLeft expandL L))
    (hp : s.phase = .home) :
    let c := updRFinalCell expandL expandR cfg L R act
      (afterUpdLLeft expandL L)
    let tape' := (tape.write (packCell c)).optionMove none
    (toSingleTapeTM tm).step ⟨some s, tape⟩ =
        some ⟨some (homeEndState s), tape'⟩ ∧
      RepresentsAfterUpdR expandL expandR cfg L R act tape'
        (afterUpdLLeft expandL L) := by
  intro c tape'
  have hread : readCell tape.head = c :=
    RepresentsAfterUpdR_readCell hRep
  have hl : c.leftMark = true := by
    rw [updRFinalCell_leftMark (expandL := expandL) (expandR := expandR)
      act (afterUpdLLeft expandL L) hS]
    simp
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ =
        some ⟨some (homeEndState s), tape'⟩ := by
    cases hq : s.action.state with
    | none =>
        rw [step_apply_simTr, simTr_home_of_left_halt tm s tape.head hp
          (by simpa [hread] using hl) hq]
        simp [hread, tape', c, homeEndState, hq]
        rfl
    | some q =>
        rw [step_apply_simTr, simTr_home_of_left_continue tm s tape.head hp
          (by simpa [hread] using hl) hq]
        simp [hread, tape', c, homeEndState, hq]
        rfl
  exact ⟨hstep, RepresentsAfterUpdR_write_self_stay hRep⟩

/-- Home pass from a head already on the post-`updR` tape, walking left to
the (possibly expanded) left mark. The bound is
`(pos - afterUpdLLeft).toNat + 1`. -/
theorem home_pass_from (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL expandR : Bool}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsAfterUpdR expandL expandR cfg L R act tape pos)
    (hp : s.phase = .home)
    (hpos : afterUpdLLeft expandL L ≤ pos) :
    ∃ tape',
      RepresentsAfterUpdR expandL expandR cfg L R act tape'
        (afterUpdLLeft expandL L) ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some (homeEndState s), tape'⟩
        ((pos - afterUpdLLeft expandL L).toNat + 1) := by
  induction hn : (pos - afterUpdLLeft expandL L).toNat generalizing pos tape s with
  | zero =>
    have hposEq : pos = afterUpdLLeft expandL L := by omega
    cases hposEq
    obtain ⟨hstep, hRep'⟩ :=
      home_step_left (tm := tm) (cfg := cfg) (expandL := expandL)
        (expandR := expandR) hS hRep hp
    refine ⟨_, hRep', ?_⟩
    have hrel : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩
        ⟨some (homeEndState s),
          (tape.write (packCell (updRFinalCell expandL expandR cfg L R act
            (afterUpdLLeft expandL L)))).optionMove none⟩ 1 :=
      RelatesWithinSteps.single hstep
    simpa using hrel
  | succ n ih =>
    have hne : pos ≠ afterUpdLLeft expandL L := by omega
    obtain ⟨hstep, hRep'⟩ :=
      home_step_mid (tm := tm) (cfg := cfg) (expandL := expandL)
        (expandR := expandR) hS hRep hp hne
    have hnat : (pos - 1 - afterUpdLLeft expandL L).toNat = n := by
      have hsub : pos - 1 - afterUpdLLeft expandL L =
          (pos - afterUpdLLeft expandL L) - 1 := by ring
      rw [hsub, toNat_sub_one (by omega), hn]
      simp
    obtain ⟨tape'', hRep'', hrel⟩ :=
      ih (tape := (tape.write (packCell
            (updRFinalCell expandL expandR cfg L R act pos))).optionMove
          (some Dir.left))
        (s := { s with phase := .home })
        (pos := pos - 1) hRep' (by simp) (by omega) hnat
    have hend : homeEndState { s with phase := .home } = homeEndState s :=
      homeEndState_of_mid s
    rw [hend] at hrel
    have hfirst : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩
        ⟨some { s with phase := .home },
          (tape.write (packCell
            (updRFinalCell expandL expandR cfg L R act pos))).optionMove
            (some Dir.left)⟩ 1 :=
      RelatesWithinSteps.single hstep
    have hsum := RelatesWithinSteps.trans hfirst hrel
    refine ⟨tape'', hRep'', ?_⟩
    have hbound : 1 + (n + 1) = n + 1 + 1 := by omega
    rwa [← hbound]

/-- Full home pass, starting at the post-`updR` head
(`R` after a right expansion, otherwise `R - 1`). -/
theorem home_pass (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL expandR : Bool}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsAfterUpdR expandL expandR cfg L R act tape
      (if expandR then R else R - 1))
    (hp : s.phase = .home) :
    ∃ tape',
      RepresentsAfterUpdR expandL expandR cfg L R act tape'
        (afterUpdLLeft expandL L) ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some (homeEndState s), tape'⟩
        (((if expandR then R else R - 1) - afterUpdLLeft expandL L).toNat
          + 1) := by
  have hpos : afterUpdLLeft expandL L ≤ (if expandR then R else R - 1) := by
    have hL0 : afterUpdLLeft expandL L ≤ R := afterUpdLLeft_le expandL hS.le
    have hL0le0 : afterUpdLLeft expandL L ≤ 0 :=
      afterUpdLLeft_le_zero expandL (by
        obtain ⟨_, _, hL, _, _, _, _⟩ := hS
        exact hL)
    have hnR : (input.length : ℤ) + 1 ≤ R := by
      obtain ⟨_, _, _, h, _, _, _⟩ := hS
      exact h
    have hR : 0 ≤ R := by omega
    split_ifs <;> omega
  exact home_pass_from (tm := tm) (cfg := cfg) (expandL := expandL)
    (expandR := expandR) hS hRep hp hpos

/-- Right end-mark after the right-update pass (and an optional `expandR`). -/
def afterUpdRRight (expandR : Bool) (R : ℤ) : ℤ :=
  if expandR then R + 1 else R

theorem afterUpdRRight_ge (expandR : Bool) (R : ℤ) :
    R ≤ afterUpdRRight expandR R := by
  unfold afterUpdRRight
  split_ifs <;> omega

theorem noLeftExpand_of_imp {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL : Bool}
    (h : expandL = false →
      anyPend (fun i => pendLeftWork (cycleCell input cfg L R L) act i)
        (pendLeftInput (cycleCell input cfg L R L) act) = false) :
    noLeftExpand expandL cfg L R act :=
  h

theorem wroteWork_eq_apply {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State)
    (z : ℤ) (i : Fin k) :
    wroteWork cfg act z i = (act.apply cfg).workTapes i z := by
  unfold wroteWork
  simp only [Action.apply]
  cases hwrite : (act.workTapes i).1 with
  | none =>
      simp [hwrite]
  | some s =>
      by_cases hz : cfg.workTapePos i = z
      · simp [hwrite, hz, Function.update_self]
      · simp [hwrite, hz]
        rw [Function.update_of_ne (Ne.symm hz)]

theorem outputAt_cons_last (y : List Symbol) (a : Symbol) :
    outputAt (y ++ [a]) (y.length : ℤ) = some a := by
  have h0 : 0 ≤ (y.length : ℤ) := Int.natCast_nonneg _
  have hlt : (y.length : ℤ).toNat < (y ++ [a]).length := by
    simp
  simp [outputAt, h0, hlt, List.getElem?_append_right (le_rfl : y.length ≤ y.length)]

theorem outputAt_append_prefix (y : List Symbol) (a : Symbol) {z : ℤ}
    (hz : 0 ≤ z) (hlt : z < (y.length : ℤ)) :
    outputAt (y ++ [a]) z = outputAt y z := by
  have hnat : z.toNat < y.length := by
    have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    omega
  have hnat' : z.toNat < (y ++ [a]).length := by
    simp [List.length_append]; omega
  unfold outputAt
  rw [if_pos ⟨hz, hnat'⟩, if_pos ⟨hz, hnat⟩, List.getElem?_append_left hnat]

theorem wroteOutput_eq_apply {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State) (z : ℤ) :
    wroteOutput cfg act z = outputAt (act.apply cfg).output z := by
  unfold wroteOutput placedOutput
  simp only [Action.apply]
  cases hout : act.output with
  | none =>
      simp [hout, Option.toList]
  | some a =>
      simp [hout, Option.toList]
      by_cases h0 : 0 ≤ z
      · by_cases hzlen : z = (cfg.output.length : ℤ)
        · subst hzlen
          simp [h0]
          exact (outputAt_cons_last cfg.output a).symm
        · simp [h0, hzlen]
          by_cases hlt : z < (cfg.output.length : ℤ)
          · exact (outputAt_append_prefix cfg.output a h0 hlt).symm
          · have hge : (cfg.output.length : ℤ) ≤ z := by omega
            have hge' : ((cfg.output ++ [a]).length : ℤ) ≤ z := by
              simp; omega
            rw [outputAt_of_ge hge, outputAt_of_ge hge']
      · have hzneg : z < 0 := by omega
        simp [h0, outputAt_of_neg (y := cfg.output ++ [a]) hzneg,
          outputAt_of_neg (y := cfg.output) hzneg]

theorem updRWorkHead_eq_apply {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) (i : Fin k) :
    updRWorkHead cfg L R act z i =
      decide ((act.apply cfg).workTapePos i = z) := by
  have hpos : (act.apply cfg).workTapePos i =
      cfg.workTapePos i + (act.workTapes i).2 :=
    rfl
  rw [hpos]
  unfold updRWorkHead newWorkHeadMark pendRightWork
  simp [cycleCell, encodeColumn]
  cases (act.workTapes i).2 with
  | zero =>
      simp
  | pos =>
      simp
      by_cases h : cfg.workTapePos i = z - 1
      · have : cfg.workTapePos i + 1 = z := by omega
        simp [h, this]
      · have : cfg.workTapePos i + 1 ≠ z := by omega
        simp [h, this]
  | neg =>
      simp
      by_cases h : cfg.workTapePos i = z + 1
      · have : cfg.workTapePos i + -1 = z := by omega
        simp [h, this]
      · have : cfg.workTapePos i + -1 ≠ z := by omega
        simp [h, this]

theorem inputPos_coe_nonneg {input : List Symbol}
    (cfg : Cfg k Symbol State input) :
    0 ≤ (cfg.inputPos : ℤ) :=
  Int.natCast_nonneg _

theorem inputPos_coe_le_bound {input : List Symbol}
    (cfg : Cfg k Symbol State input) :
    (cfg.inputPos : ℤ) ≤ (input.length : ℤ) + 1 := by
  have := cfg.inputPos.isLt
  omega

theorem inputPos_apply {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State) :
    ((act.apply cfg).inputPos : ℤ) =
      min ((input.length : ℤ) + 1)
        (max 0 ((cfg.inputPos : ℤ) + act.inputTape.cast)) :=
  official_moveInputPos_clamped cfg.inputPos act.inputTape

theorem inputPos_apply_zero {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State)
    (h : act.inputTape = 0) :
    (act.apply cfg).inputPos = cfg.inputPos := by
  apply Fin.ext
  have hcast : ((act.apply cfg).inputPos : ℤ) = (cfg.inputPos : ℤ) := by
    rw [inputPos_apply, h]
    simp [SignType.cast]
    have := inputPos_coe_nonneg cfg
    have := inputPos_coe_le_bound cfg
    omega
  exact_mod_cast hcast

theorem inputPos_apply_pos {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State)
    (h : act.inputTape = .pos) :
    ((act.apply cfg).inputPos : ℤ) =
      if (cfg.inputPos : ℤ) = (input.length : ℤ) + 1 then
        (input.length : ℤ) + 1
      else (cfg.inputPos : ℤ) + 1 := by
  have hlo := inputPos_coe_nonneg cfg
  have hhi := inputPos_coe_le_bound cfg
  rw [inputPos_apply, h]
  simp [SignType.cast]
  have : 0 ≤ (cfg.inputPos : ℤ) + 1 := by omega
  rw [max_eq_right this]
  by_cases hR : (cfg.inputPos : ℤ) = (input.length : ℤ) + 1
  · simp [hR]; try omega
  · simp [hR]; try omega

theorem inputPos_apply_neg {input : List Symbol}
    (cfg : Cfg k Symbol State input) (act : Action k Symbol State)
    (h : act.inputTape = .neg) :
    ((act.apply cfg).inputPos : ℤ) =
      max 0 ((cfg.inputPos : ℤ) - 1) := by
  have hlo := inputPos_coe_nonneg cfg
  have hhi := inputPos_coe_le_bound cfg
  rw [inputPos_apply, h]
  simp [SignType.cast]
  have hle : max 0 ((cfg.inputPos : ℤ) + -1) ≤ (input.length : ℤ) + 1 := by
    omega
  rw [min_eq_right hle]
  first | (congr 1; omega) | rfl

theorem inputAt_isSome_of_inner {w : List Symbol} {z : ℤ}
    (h0 : 0 < z) (hle : z ≤ (w.length : ℤ)) :
    (inputAt w z).isSome = true := by
  have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hmem : 1 ≤ z.toNat ∧ z.toNat ≤ w.length := by omega
  have hget : z.toNat - 1 < w.length := by omega
  rw [← hz', inputAt_of_mem w (z := z.toNat) hmem, List.getElem?_eq_getElem hget]
  rfl

theorem pendRightInput_cycleCell {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    pendRightInput (cycleCell input cfg L R z) act =
      (decide (z = (cfg.inputPos : ℤ)) &&
        decide (act.inputTape = .pos) &&
        !((inputAt input z).isNone && !decide (z = 0))) := by
  simp [pendRightInput, cycleCell]

theorem pendRightInput_at_old_pos {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State)
    (hδ : act.inputTape = .pos)
    (hR : (cfg.inputPos : ℤ) ≠ (input.length : ℤ) + 1) :
    pendRightInput (cycleCell input cfg L R (cfg.inputPos : ℤ)) act = true := by
  rw [pendRightInput_cycleCell, hδ]
  simp only [decide_true, Bool.and_true]
  by_cases h0 : (cfg.inputPos : ℤ) = (0 : ℤ)
  · have hdec : decide ((cfg.inputPos : ℤ) = (0 : ℤ)) = true :=
      decide_eq_true h0
    simp only [hdec, Bool.not_true, Bool.and_false, Bool.not_false]
    rfl
  · have hpos : 0 < (cfg.inputPos : ℤ) := by
      have := inputPos_coe_nonneg cfg
      omega
    have hle : (cfg.inputPos : ℤ) ≤ (input.length : ℤ) := by
      have := inputPos_coe_le_bound cfg
      omega
    have hs : (inputAt input (cfg.inputPos : ℤ)).isSome = true :=
      inputAt_isSome_of_inner hpos hle
    have hnn : (inputAt input (cfg.inputPos : ℤ)).isNone = false := by
      cases hopt : inputAt input (cfg.inputPos : ℤ) with
      | none =>
          have : (inputAt input (cfg.inputPos : ℤ)).isSome = false := by
            simp [hopt]
          cases this.symm.trans hs
      | some _ =>
          simp
    simp only [hnn, Bool.false_and, Bool.not_false]
    rfl

theorem decide_eq_add_one (a b : ℤ) :
    decide (a - 1 = b) = decide (a = b + 1) := by
  by_cases h : a - 1 = b
  · have : a = b + 1 := by omega
    simp [h, this]
  · have : a ≠ b + 1 := by omega
    simp [h, this]

theorem decide_eq_sub_one (a b : ℤ) :
    decide (a + 1 = b) = decide (a = b - 1) := by
  by_cases h : a + 1 = b
  · have : a = b - 1 := by omega
    simp [h, this]
  · have : a ≠ b - 1 := by omega
    simp [h, this]

/-- Pending official +1 input motion from the predecessor cell is exactly
a non-clamped right move from the old official input head. -/
theorem pendRightInput_pred {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    pendRightInput (cycleCell input cfg L R (z - 1)) act =
      (decide (z - 1 = (cfg.inputPos : ℤ)) &&
        decide (act.inputTape = .pos) &&
        !decide ((cfg.inputPos : ℤ) = (input.length : ℤ) + 1)) := by
  rw [pendRightInput_cycleCell]
  by_cases hz : z - 1 = (cfg.inputPos : ℤ)
  · rw [hz, inputAt_isNone_at_inputPos]
  · simp only [hz, decide_false, Bool.false_and, Bool.and_false]

/-- The right-update input-head mark is the official `moveInputPos` location,
including the official clamps at `0` and `n+1`. -/
theorem updRInputHead_eq_apply {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    updRInputHead cfg L R act z =
      decide (z = ((act.apply cfg).inputPos : ℤ)) := by
  unfold updRInputHead newInputHeadMark
  rw [pendRightInput_pred]
  cases hδ : act.inputTape with
  | zero =>
      rw [inputPos_apply_zero cfg act hδ]
      simp [hδ]
  | pos =>
      rw [inputPos_apply_pos cfg act hδ]
      simp [hδ]
      by_cases hR : (cfg.inputPos : ℤ) = (input.length : ℤ) + 1
      · simp [hR]
      · simp [hR]
        simp only [← Bool.decide_and, ← Bool.decide_or]
        have hiff :
            ((z = (cfg.inputPos : ℤ) ∧ z = (input.length : ℤ) + 1) ∨
              z - 1 = (cfg.inputPos : ℤ)) ↔
              z = (cfg.inputPos : ℤ) + 1 := by
          constructor
          · intro h
            rcases h with ⟨hz, hzR⟩ | hpred
            · exact (hR (hz.symm.trans hzR)).elim
            · omega
          · intro hz
            right
            omega
        simp [hiff]
  | neg =>
      rw [inputPos_apply_neg cfg act hδ]
      simp [hδ]
      simp only [← Bool.decide_and, ← Bool.decide_or, ← decide_not]
      have hiff :
          ((z = (cfg.inputPos : ℤ) ∧ z = 0) ∨
            (z + 1 = (cfg.inputPos : ℤ) ∧ ¬ z + 1 = 0)) ↔
            z = max 0 ((cfg.inputPos : ℤ) - 1) := by
        constructor
        · intro h
          rcases h with ⟨hz, hz0⟩ | ⟨hpred, hne⟩
          · have : (cfg.inputPos : ℤ) = 0 := hz.symm.trans hz0
            omega
          · omega
        · intro hznew
          by_cases hL : (cfg.inputPos : ℤ) = (0 : ℤ)
          · left
            constructor
            · omega
            · omega
          · right
            constructor
            · omega
            · omega
      simp [hiff]

/-- The official successor of a windowed configuration stays inside the
post-cycle window `[afterUpdLLeft, afterUpdRRight]`. Work heads move by
at most one cell and are kept in range by `noLeftExpand` and
`needExpandRAt`; official input motion is already clamped to
`[0, n+1]`, which is contained in the new window. A new output symbol
at `R+1` forces `needExpandRAt`. -/
theorem InSegment_apply {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State} {expandL expandR : Bool}
    (hS : InSegment cfg L R)
    (hNoLeft : noLeftExpand expandL cfg L R act)
    (hExpR : expandR = true ∨ needExpandRAt cfg L R act = false) :
    InSegment (act.apply cfg)
      (afterUpdLLeft expandL L) (afterUpdRRight expandR R) := by
  obtain ⟨hpos, hused, hL0, hnR, _hiL, _hiR, hout⟩ := hS
  have hL0leL : afterUpdLLeft expandL L ≤ L := afterUpdLLeft_le_L expandL L
  have hL0le0 : afterUpdLLeft expandL L ≤ 0 :=
    afterUpdLLeft_le_zero expandL hL0
  have hRleR1 : R ≤ afterUpdRRight expandR R := afterUpdRRight_ge expandR R
  have hnR' : (input.length : ℤ) + 1 ≤ afterUpdRRight expandR R :=
    le_trans hnR hRleR1
  refine ⟨?_, ?_, hL0le0, hnR', ?_, ?_, ?_⟩
  · intro i
    have hold := hpos i
    have hnew : (act.apply cfg).workTapePos i =
        cfg.workTapePos i + (act.workTapes i).2 := rfl
    rw [hnew]
    cases hδ : (act.workTapes i).2 with
    | zero =>
        simp [hδ]
        constructor <;> omega
    | pos =>
        simp [hδ, SignType.cast]
        constructor
        · omega
        · by_cases hRexp : expandR = true
          · have : afterUpdRRight expandR R = R + 1 := by
              simp [afterUpdRRight, hRexp]
            omega
          · have hneed : needExpandRAt cfg L R act = false :=
              hExpR.resolve_left hRexp
            have hany :
                anyPend (fun j =>
                    pendRightWork (cycleCell input cfg L R R) act j)
                  (pendRightInput (cycleCell input cfg L R R) act) = false := by
              have hor : (anyPend
                    (fun j => pendRightWork (cycleCell input cfg L R R) act j)
                    (pendRightInput (cycleCell input cfg L R R) act) ||
                  (updRAfterAfter R &&
                    !updRPlacedAfter cfg act R && act.output.isSome)) = false := by
                simpa [needExpandRAt] using hneed
              exact (Bool.or_eq_false_iff.mp hor).1
            have hpw : pendRightWork (cycleCell input cfg L R R) act i =
                false := (anyPend_eq_false_imp hany).2 i
            have holdR : cfg.workTapePos i ≠ R := by
              have : (decide (cfg.workTapePos i = R) &&
                  decide ((act.workTapes i).2 = .pos)) = false := by
                simpa [pendRightWork, cycleCell, encodeColumn] using hpw
              simp [hδ] at this
              exact this
            have : afterUpdRRight expandR R = R := by
              simp [afterUpdRRight, hRexp]
            omega
    | neg =>
        simp [hδ, SignType.cast]
        constructor
        · by_cases hLexp : expandL = true
          · have : afterUpdLLeft expandL L = L - 1 := by
              simp [afterUpdLLeft, hLexp]
            omega
          · have hexp : expandL = false := eq_false_of_ne_true hLexp
            have hpend := hNoLeft hexp
            have hpw : pendLeftWork (cycleCell input cfg L R L) act i =
                false := (anyPend_eq_false_imp hpend).2 i
            have holdL : cfg.workTapePos i ≠ L := by
              have : (decide (cfg.workTapePos i = L) &&
                  decide ((act.workTapes i).2 = .neg)) = false := by
                simpa [pendLeftWork_cycle] using hpw
              simp [hδ] at this
              exact this
            have : afterUpdLLeft expandL L = L := by
              simp [afterUpdLLeft, hexp]
            omega
        · omega
  · intro i z hz
    cases hwr : (act.workTapes i).1 with
    | none =>
        have hz' : cfg.workTapes i z ≠ none := by
          simpa [Action.apply, hwr] using hz
        have := hused i z hz'
        constructor <;> omega
    | some s =>
        by_cases hzpos : cfg.workTapePos i = z
        · have := hpos i
          constructor <;> omega
        · have hz' : cfg.workTapes i z ≠ none := by
            have hupd :
                (act.apply cfg).workTapes i z = cfg.workTapes i z := by
              simp [Action.apply, hwr, Function.update_of_ne (Ne.symm hzpos)]
            simpa [hupd] using hz
          have := hused i z hz'
          constructor <;> omega
  · exact le_trans hL0le0 (inputPos_coe_nonneg (act.apply cfg))
  · exact le_trans (inputPos_coe_le_bound (act.apply cfg)) hnR'
  · have hR1 : R ≤ afterUpdRRight expandR R + 1 := by omega
    cases houtA : act.output with
    | none =>
        have : ((act.apply cfg).output.length : ℤ) =
            (cfg.output.length : ℤ) := by
          simp [Action.apply, houtA, Option.toList]
        omega
    | some a =>
        have hlen : ((act.apply cfg).output.length : ℤ) =
            (cfg.output.length : ℤ) + 1 := by
          simp [Action.apply, houtA, Option.toList]
        by_cases hle : (cfg.output.length : ℤ) ≤ R
        · omega
        · have heq : (cfg.output.length : ℤ) = R + 1 := by omega
          have hR0 : updRAfterAfter R = true := by
            have : 0 ≤ R := by
              have hn0 : (0 : ℤ) ≤ (input.length : ℤ) + 1 := by
                have := Int.natCast_nonneg input.length
                omega
              exact le_trans hn0 hnR
            simp [updRAfterAfter, this]
          have hpl : updRPlacedAfter cfg act R = false := by
            have hnot : ¬ ((cfg.output.length : ℤ) ≤ R) := by omega
            simp [updRPlacedAfter, houtA, decide_eq_false hnot]
          have hneed : needExpandRAt cfg L R act = true := by
            simp [needExpandRAt, hR0, hpl, houtA]
          have hRexp : expandR = true := by
            cases hExpR with
            | inl h => exact h
            | inr h =>
                exact (Bool.false_ne_true (h.symm.trans hneed)).elim
          have : afterUpdRRight expandR R = R + 1 := by
            simp [afterUpdRRight, hRexp]
          omega

theorem updLFinalCell_input {input : List Symbol}
    (expandL : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) :
    (updLFinalCell expandL cfg L R act z).input = inputAt input z := by
  unfold updLFinalCell updLCell
  split_ifs <;> simp [cycleCell]

theorem updRFinalCell_rightMark {input : List Symbol}
    (expandL expandR : Bool) (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) (hLR : L < R) :
    (updRFinalCell expandL expandR cfg L R act z).rightMark =
      decide (z = afterUpdRRight expandR R) := by
  unfold updRFinalCell afterUpdRRight
  cases expandR
  · simp [updRCell, updLFinalCell_rightMark expandL cfg L R act z hLR]
  · simp only [Bool.true_and]
    by_cases hz : z = R + 1
    · simp [hz]
    · by_cases hzR : z = R
      · simp [hz, hzR]
      · simp [hz, hzR, updRCell,
          updLFinalCell_rightMark expandL cfg L R act z hLR]

/-- After the right-update (and optional right expansion of the mark),
the ideal cell is exactly the official successor's `cycleCell` on the
new window. -/
theorem updRFinalCell_eq_cycleCell_apply {input : List Symbol}
    (expandL expandR : Bool)
    (cfg : Cfg k Symbol State input) (L R : ℤ)
    (act : Action k Symbol State) (z : ℤ) (hLR : L < R) :
    updRFinalCell expandL expandR cfg L R act z =
      cycleCell input (act.apply cfg)
        (afterUpdLLeft expandL L) (afterUpdRRight expandR R) z := by
  apply SimCell.ext'
  · unfold updRFinalCell
    split_ifs <;> simp [updRCell, updLFinalCell_input, cycleCell]
  · apply TrackCell.ext'
    · funext i
      have hsym :
          (updRFinalCell expandL expandR cfg L R act z).work.symbols i =
            wroteWork cfg act z i := by
        unfold updRFinalCell
        split_ifs <;> simp [updRCell, updLFinalCell_workSymbols]
      rw [hsym, wroteWork_eq_apply]
      simp [cycleCell, encodeColumn]
    · funext i
      have hhd :
          (updRFinalCell expandL expandR cfg L R act z).work.heads i =
            updRWorkHead cfg L R act z i := by
        unfold updRFinalCell
        split_ifs <;> simp [updRCell]
      rw [hhd, updRWorkHead_eq_apply]
      simp [cycleCell, encodeColumn]
  · have hout :
        (updRFinalCell expandL expandR cfg L R act z).output =
          wroteOutput cfg act z := by
      unfold updRFinalCell
      split_ifs <;> simp [updRCell]
    rw [hout, wroteOutput_eq_apply]
    simp [cycleCell]
  · have hih :
        (updRFinalCell expandL expandR cfg L R act z).inputHead =
          updRInputHead cfg L R act z := by
      unfold updRFinalCell
      split_ifs <;> simp [updRCell]
    rw [hih, updRInputHead_eq_apply]
    simp [cycleCell]
  · unfold updRFinalCell
    split_ifs <;> simp [updRCell, cycleCell]
  · have hl :
        (updRFinalCell expandL expandR cfg L R act z).leftMark =
          (updLFinalCell expandL cfg L R act z).leftMark := by
      unfold updRFinalCell
      split_ifs <;> simp [updRCell]
    rw [hl, updLFinalCell_leftMark]
    simp [cycleCell]
  · rw [updRFinalCell_rightMark expandL expandR cfg L R act z hLR]
    simp [cycleCell]
  · have ho :
        (updRFinalCell expandL expandR cfg L R act z).origin =
          decide (z = 0) := by
      unfold updRFinalCell
      split_ifs <;> simp [updRCell, updLFinalCell_origin]
    rw [ho]
    simp [cycleCell]
  · funext i
    unfold updRFinalCell
    split_ifs <;> simp [updRCell, cycleCell]

theorem RepresentsAfterUpdR_to_RepresentsTape {input : List Symbol}
    {expandL expandR : Bool}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    {act : Action k Symbol State}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (hRep : RepresentsAfterUpdR expandL expandR cfg L R act tape pos)
    (hLR : L < R) :
    RepresentsTape (act.apply cfg)
      (afterUpdLLeft expandL L) (afterUpdRRight expandR R) tape pos := by
  intro z
  rw [hRep z, updRFinalCell_eq_cycleCell_apply expandL expandR cfg L R act z hLR]

/-- Exact simulator step budget of one official cycle: the sum of the
four scan-pass bounds (collect, updL, updR, home). -/
def cycleBound (L R : ℤ) (expandL expandR : Bool) : ℕ :=
  ((R - L).toNat + 1) +
    ((R - L).toNat + 2) +
    ((R - afterUpdLLeft expandL L).toNat + 2) +
    (((if expandR then R else R - 1) - afterUpdLLeft expandL L).toNat + 1)

/-- A uniform upper bound on `cycleBound`, independent of the expansion flags.
This is `4W + 8` for window width `W = (R - L).toNat`. -/
def cycleBoundMax (L R : ℤ) : ℕ :=
  4 * (R - L).toNat + 8

theorem toNat_add_one {z : ℤ} (h : 0 ≤ z) :
    (z + 1).toNat = z.toNat + 1 := by
  have hz1 : 0 ≤ z + 1 := by omega
  apply Nat.cast_injective (R := ℤ)
  rw [Int.toNat_of_nonneg hz1, Nat.cast_add, Int.toNat_of_nonneg h]
  norm_cast

theorem cycleBound_le {L R : ℤ} {expandL expandR : Bool} (hLR : L < R) :
    cycleBound L R expandL expandR ≤ cycleBoundMax L R := by
  have hW : 0 ≤ R - L := by omega
  have hL0 : afterUpdLLeft expandL L ≤ L := afterUpdLLeft_le_L expandL L
  have hL0R : afterUpdLLeft expandL L ≤ R := by omega
  have hR1 : (if expandR then R else R - 1) ≤ R := by
    cases expandR <;> simp <;> omega
  have hstart : afterUpdLLeft expandL L ≤ (if expandR then R else R - 1) := by
    cases expandR
    · have : afterUpdLLeft expandL L ≤ R - 1 := by
        cases expandL <;> simp [afterUpdLLeft] <;> omega
      simpa using this
    · simpa using hL0R
  unfold cycleBound cycleBoundMax
  have hupdR : (R - afterUpdLLeft expandL L).toNat ≤ (R - L).toNat + 1 := by
    cases expandL
    · simp [afterUpdLLeft]
    · have : R - afterUpdLLeft true L = (R - L) + 1 := by
        simp [afterUpdLLeft]
        omega
      rw [this, toNat_add_one hW]
  have hhome :
      ((if expandR then R else R - 1) - afterUpdLLeft expandL L).toNat ≤
        (R - L).toNat + 1 := by
    cases expandL <;> cases expandR <;> simp [afterUpdLLeft] <;>
      first | (rw [toNat_add_one hW]; omega) | omega
  omega

theorem homeEndState_after_passes (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (q : State)
    (s : SimState k Symbol State) (after placed : Bool) :
    homeEndState (updREndState (updLEndState (collectEndState tm cfg q s))
      after placed) =
      homeEndState (collectEndState tm cfg q s) := by
  unfold homeEndState updREndState updLEndState collectEndState
    SimState.resetCollect
  cases (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state <;> simp

/-- One official cycle of `toSingleTapeTM`: collect, updL, updR, and home.
The resulting tape represents the official successor
`(tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg` on the updated
window, in `cycleBound` simulator steps. -/
theorem cycle_pass (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {s : SimState k Symbol State} {q : State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .collect) (hq : s.q = some q)
    (hin : s.inputSym = none) (hw : s.workSyms = fun _ => none) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (expandL expandR : Bool),
      InSegment ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg)
        (afterUpdLLeft expandL L) (afterUpdRRight expandR R) ∧
      RepresentsTape
        ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg)
        (afterUpdLLeft expandL L) (afterUpdRRight expandR R)
        tape' (afterUpdLLeft expandL L) ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩
        ⟨some (homeEndState (collectEndState tm cfg q s)), tape'⟩
        (cycleBound L R expandL expandR) := by
  set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
  obtain ⟨tapeC, hRepC, hrelC⟩ := collect_pass tm hS hRep hp hq hin hw
  have hRepU : RepresentsUpdL cfg L R act tapeC R :=
    RepresentsUpdL_of_RepresentsTape hRepC le_rfl
  have hpL : (collectEndState tm cfg q s).phase = .updL := rfl
  have haL : (collectEndState tm cfg q s).action = act := rfl
  have hpiL : (collectEndState tm cfg q s).pendInput = false := rfl
  have hpwL : (collectEndState tm cfg q s).pendWork = fun _ => false := rfl
  obtain ⟨tapeL, expandL, hRepL, hNoLeftImp, hrelL⟩ :=
    updL_pass (tm := tm) (cfg := cfg) (act := act) (s := collectEndState tm cfg q s)
      hS hRepU hpL haL hpiL hpwL
  have hNoLeft : noLeftExpand expandL cfg L R act :=
    noLeftExpand_of_imp hNoLeftImp
  have hposL : (if expandL then L - 1 else L) = afterUpdLLeft expandL L := by
    cases expandL <;> simp [afterUpdLLeft]
  rw [hposL] at hRepL
  have hpR : (updLEndState (collectEndState tm cfg q s)).phase = .updR := rfl
  have haR : (updLEndState (collectEndState tm cfg q s)).action = act := by
    simp [updLEndState, collectEndState, act]
  have hpiR : (updLEndState (collectEndState tm cfg q s)).pendInput = false :=
    rfl
  have hpwR : (updLEndState (collectEndState tm cfg q s)).pendWork =
      fun _ => false := rfl
  have haoR : (updLEndState (collectEndState tm cfg q s)).afterOrigin = false :=
    rfl
  have hopR : (updLEndState (collectEndState tm cfg q s)).outputPlaced = false :=
    rfl
  obtain ⟨tapeR, expandR, hRepR, hExpR, hrelR⟩ :=
    updR_pass (tm := tm) (cfg := cfg) (act := act) (expandL := expandL)
      (s := updLEndState (collectEndState tm cfg q s))
      hS hNoLeft hRepL hpR haR hpiR hpwR haoR hopR
  have hpH : (updREndState (updLEndState (collectEndState tm cfg q s))
      (if expandR then updRAfterAfter (R + 1) else updRAfterAfter R)
      (if expandR then updRPlacedAfter cfg act (R + 1)
        else updRPlacedAfter cfg act R)).phase = .home := rfl
  obtain ⟨tapeH, hRepH, hrelH⟩ :=
    home_pass (tm := tm) (cfg := cfg) (act := act) (expandL := expandL)
      (expandR := expandR)
      (s := updREndState (updLEndState (collectEndState tm cfg q s))
        (if expandR then updRAfterAfter (R + 1) else updRAfterAfter R)
        (if expandR then updRPlacedAfter cfg act (R + 1)
          else updRPlacedAfter cfg act R))
      hS hRepR hpH
  have hIn' : InSegment (act.apply cfg)
      (afterUpdLLeft expandL L) (afterUpdRRight expandR R) :=
    InSegment_apply hS hNoLeft (by
      cases hR : expandR
      · exact Or.inr (by simpa [hR] using hExpR.symm)
      · exact Or.inl rfl)
  have hRep' : RepresentsTape (act.apply cfg)
      (afterUpdLLeft expandL L) (afterUpdRRight expandR R)
      tapeH (afterUpdLLeft expandL L) :=
    RepresentsAfterUpdR_to_RepresentsTape hRepH hS.lt
  have hend : homeEndState (updREndState (updLEndState
      (collectEndState tm cfg q s))
      (if expandR then updRAfterAfter (R + 1) else updRAfterAfter R)
      (if expandR then updRPlacedAfter cfg act (R + 1)
        else updRPlacedAfter cfg act R)) =
      homeEndState (collectEndState tm cfg q s) :=
    homeEndState_after_passes tm cfg q s _ _
  have hrelCL := RelatesWithinSteps.trans hrelC hrelL
  have hrelCLR := RelatesWithinSteps.trans hrelCL hrelR
  have hrel := RelatesWithinSteps.trans hrelCLR hrelH
  rw [hend] at hrel
  refine ⟨tapeH, expandL, expandR, hIn', hRep', ?_⟩
  · convert hrel
    unfold cycleBound
    ac_rfl

theorem cycle_pass_max (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {s : SimState k Symbol State} {q : State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .collect) (hq : s.q = some q)
    (hin : s.inputSym = none) (hw : s.workSyms = fun _ => none) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (expandL expandR : Bool),
      InSegment ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg)
        (afterUpdLLeft expandL L) (afterUpdRRight expandR R) ∧
      RepresentsTape
        ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg)
        (afterUpdLLeft expandL L) (afterUpdRRight expandR R)
        tape' (afterUpdLLeft expandL L) ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩
        ⟨some (homeEndState (collectEndState tm cfg q s)), tape'⟩
        (cycleBoundMax L R) := by
  obtain ⟨tape', expandL, expandR, hIn', hRep', hrel⟩ :=
    cycle_pass tm hS hRep hp hq hin hw
  refine ⟨tape', expandL, expandR, hIn', hRep', ?_⟩
  exact RelatesWithinSteps.mono (cycleBound_le hS.lt) hrel

/-- Official successor of a multi-tape configuration: `Action.apply` of the
transition at a live state, or the configuration itself if already halted.
This is the official live-step rule (cslib `step_of_state`, which the
current module does not export). -/
noncomputable def officialSucc (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) :
    Cfg k Symbol State input :=
  match cfg.state with
  | none => cfg
  | some q => (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg

noncomputable def officialIter (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) : ℕ →
    Cfg k Symbol State input
  | 0 => cfg
  | n + 1 => officialSucc tm (officialIter tm cfg n)

theorem officialSucc_of_state (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {q : State}
    (h : cfg.state = some q) :
    officialSucc tm cfg =
      (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
  simp [officialSucc, h]

theorem officialIter_zero (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) :
    officialIter tm cfg 0 = cfg :=
  rfl

theorem officialIter_succ (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (n : ℕ) :
    officialIter tm cfg (n + 1) = officialSucc tm (officialIter tm cfg n) :=
  rfl

theorem officialIter_succ_left (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (n : ℕ) :
    officialIter tm cfg (n + 1) = officialIter tm (officialSucc tm cfg) n := by
  induction n with
  | zero =>
      simp [officialIter]
  | succ n ih =>
      change officialSucc tm (officialIter tm cfg (n + 1)) =
        officialSucc tm (officialIter tm (officialSucc tm cfg) n)
      rw [ih]

theorem officialIter_add (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (a b : ℕ) :
    officialIter tm cfg (a + b) = officialIter tm (officialIter tm cfg a) b := by
  induction b with
  | zero =>
      simp [officialIter]
  | succ b ih =>
      simp [officialIter, Nat.add_succ, ih]

theorem homeEndState_of_continue (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (q : State)
    (s : SimState k Symbol State) {q' : State}
    (h : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state = some q') :
    homeEndState (collectEndState tm cfg q s) =
      (collectEndState tm cfg q s).resetCollect (some q') := by
  unfold homeEndState collectEndState
  simp [h]

theorem cycleEndState_continue (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (q : State)
    (s : SimState k Symbol State) {q' : State}
    (h : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state = some q') :
    (homeEndState (collectEndState tm cfg q s)).phase = .collect ∧
      (homeEndState (collectEndState tm cfg q s)).q = some q' ∧
      (homeEndState (collectEndState tm cfg q s)).inputSym = none ∧
      (homeEndState (collectEndState tm cfg q s)).workSyms = fun _ => none := by
  rw [homeEndState_of_continue tm cfg q s h]
  simp [SimState.resetCollect]

theorem cycleBoundMax_le_simStepTime {L R : ℤ} {S : ℕ}
    (h : (R - L).toNat ≤ 2 * S) :
    cycleBoundMax L R ≤ simStepTime S := by
  unfold cycleBoundMax
  rw [simStepTime_eq]
  omega

/-- Budget for `n` official cycles starting from a window of width
`(R - L).toNat`. Each cycle is charged as if both ends expanded on every
previous step, which is an upper bound on the true window. -/
def cyclesBound (n : ℕ) (L R : ℤ) : ℕ :=
  4 * n * ((R - L).toNat + n + 1)

theorem toNat_add_two {z : ℤ} (h : 0 ≤ z) :
    (z + 2).toNat = z.toNat + 2 := by
  have h1 : 0 ≤ z + 1 := by omega
  rw [show z + 2 = (z + 1) + 1 by omega, toNat_add_one h1, toNat_add_one h]

theorem window_toNat_le {L R L1 R1 : ℤ}
    (hLlo : L - 1 ≤ L1) (hLhi : L1 ≤ L)
    (hRlo : R ≤ R1) (hRhi : R1 ≤ R + 1)
    (hLR : L ≤ R) :
    (R1 - L1).toNat ≤ (R - L).toNat + 2 := by
  have h0 : 0 ≤ R - L := by omega
  have h0' : 0 ≤ R1 - L1 := by omega
  have hdiff : R1 - L1 ≤ (R - L) + 2 := by omega
  have := Int.toNat_le_toNat hdiff
  rwa [toNat_add_two h0] at this

theorem cyclesBound_succ (n : ℕ) {L R L1 R1 : ℤ}
    (hLlo : L - 1 ≤ L1) (hLhi : L1 ≤ L)
    (hRlo : R ≤ R1) (hRhi : R1 ≤ R + 1)
    (hLR : L ≤ R) :
    cycleBoundMax L R + cyclesBound n L1 R1 ≤ cyclesBound (n + 1) L R := by
  have hW1 := window_toNat_le hLlo hLhi hRlo hRhi hLR
  have hrest : (R1 - L1).toNat + n + 1 ≤ (R - L).toNat + n + 3 := by
    omega
  unfold cycleBoundMax cyclesBound
  have hmul :
      4 * n * ((R1 - L1).toNat + n + 1) ≤
        4 * n * ((R - L).toNat + n + 3) :=
    Nat.mul_le_mul_left (4 * n) hrest
  have hidx : (R - L).toNat + (n + 1) + 1 = (R - L).toNat + n + 2 := by
    omega
  rw [hidx]
  have heq : 4 * (R - L).toNat + 8 + 4 * n * ((R - L).toNat + n + 3) =
      4 * (n + 1) * ((R - L).toNat + n + 2) := by
    ring
  exact (Nat.add_le_add_left hmul (4 * (R - L).toNat + 8)).trans (le_of_eq heq)

theorem afterUpdLLeft_mem (expandL : Bool) (L : ℤ) :
    L - 1 ≤ afterUpdLLeft expandL L ∧ afterUpdLLeft expandL L ≤ L := by
  cases expandL <;> simp [afterUpdLLeft] <;> omega

theorem afterUpdRRight_mem (expandR : Bool) (R : ℤ) :
    R ≤ afterUpdRRight expandR R ∧ afterUpdRRight expandR R ≤ R + 1 := by
  cases expandR <;> simp [afterUpdRRight] <;> omega

/-- `n` official live cycles of `toSingleTapeTM`, starting from a collect
state that represents `cfg` on `[L, R]`. The window grows by at most one
cell on each side per cycle. The step budget is `cyclesBound n L R`. -/
theorem cycles_pass (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {s : SimState k Symbol State}
    (n : ℕ)
    (hS : InSegment cfg L R)
    (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .collect)
    (hin : s.inputSym = none) (hw : s.workSyms = fun _ => none)
    (hqs : s.q = cfg.state)
    (hlive : ∀ i < n, ∃ q, (officialIter tm cfg i).state = some q) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (L' R' : ℤ)
      (s' : SimState k Symbol State),
      InSegment (officialIter tm cfg n) L' R' ∧
      RepresentsTape (officialIter tm cfg n) L' R' tape' L' ∧
      L - n ≤ L' ∧ L' ≤ L ∧ R ≤ R' ∧ R' ≤ R + n ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some s', tape'⟩ (cyclesBound n L R) := by
  induction n generalizing cfg L R tape s with
  | zero =>
      refine ⟨tape, L, R, s, hS, hRep, ?_, le_rfl, le_rfl, ?_, ?_⟩
      · simp
      · simp
      · simpa [cyclesBound] using
          (RelatesWithinSteps.refl (r := (toSingleTapeTM tm).TransitionRelation)
            ⟨some s, tape⟩)
  | succ n ih =>
      obtain ⟨q, hq0⟩ := hlive 0 (Nat.zero_lt_succ n)
      have hqcfg : cfg.state = some q := by
        simpa [officialIter_zero] using hq0
      have hq : s.q = some q := by
        simpa [hqcfg] using hqs
      obtain ⟨tape1, expandL, expandR, hIn1, hRep1, hrel1⟩ :=
        cycle_pass tm hS hRep hp hq hin hw
      set cfg1 := officialSucc tm cfg
      have hcfg1 : officialSucc tm cfg =
          (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
        officialSucc_of_state tm hqcfg
      rw [← hcfg1] at hIn1 hRep1
      set L1 := afterUpdLLeft expandL L
      set R1 := afterUpdRRight expandR R
      have hLmem := afterUpdLLeft_mem expandL L
      have hRmem := afterUpdRRight_mem expandR R
      cases n with
      | zero =>
          refine ⟨tape1, L1, R1,
            homeEndState (collectEndState tm cfg q s), hIn1, ?_, ?_, ?_, ?_, ?_,
            ?_⟩
          · simpa [officialIter, cfg1] using hRep1
          · have : (L : ℤ) - 1 ≤ L1 := hLmem.1
            simpa using this
          · exact hLmem.2
          · exact hRmem.1
          · have : R1 ≤ (R : ℤ) + 1 := hRmem.2
            simpa using this
          · have hmax : RelatesWithinSteps
                (toSingleTapeTM tm).TransitionRelation
                ⟨some s, tape⟩
                ⟨some (homeEndState (collectEndState tm cfg q s)), tape1⟩
                (cycleBoundMax L R) :=
              RelatesWithinSteps.mono (cycleBound_le hS.lt) hrel1
            have hle : cycleBoundMax L R ≤ cyclesBound 1 L R := by
              unfold cycleBoundMax cyclesBound
              omega
            exact RelatesWithinSteps.mono hle hmax
      | succ n =>
          obtain ⟨q', hq1⟩ := hlive 1 (by omega)
          have hact : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state =
              some q' := by
            have : (officialIter tm cfg 1).state = some q' := hq1
            rw [officialIter_succ, officialIter_zero, officialSucc_of_state tm hqcfg]
              at this
            simpa [Action.apply] using this
          obtain ⟨hp1, hqs1, hin1, hw1⟩ :=
            cycleEndState_continue tm cfg q s hact
          have hqs1' :
              (homeEndState (collectEndState tm cfg q s)).q = cfg1.state := by
            rw [hqs1]
            simp [cfg1, officialSucc_of_state tm hqcfg, Action.apply, hact]
          have hlive1 : ∀ i < n + 1,
              ∃ q'', (officialIter tm cfg1 i).state = some q'' := by
            intro i hi
            have hi' : i + 1 < n + 1 + 1 + 1 := by omega
            have ⟨q'', hq''⟩ := hlive (i + 1) (by omega)
            refine ⟨q'', ?_⟩
            simpa [cfg1, officialIter_succ_left] using hq''
          obtain ⟨tape', L', R', s', hS', hRep', hLlo, hLhi, hRlo, hRhi, hrel'⟩ :=
            ih (cfg := cfg1) (L := L1) (R := R1) (tape := tape1)
              (s := homeEndState (collectEndState tm cfg q s))
              hIn1 hRep1 hp1 hin1 hw1 hqs1' hlive1
          refine ⟨tape', L', R', s', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [officialIter_succ_left, cfg1] using hS'
          · simpa [officialIter_succ_left, cfg1] using hRep'
          · have : (L : ℤ) - (n + 1 + 1) ≤ L' := by
              have : L1 - (n + 1) ≤ L' := hLlo
              have : (L : ℤ) - 1 ≤ L1 := hLmem.1
              omega
            simpa [Nat.succ_eq_add_one] using this
          · exact le_trans hLhi hLmem.2
          · exact le_trans hRmem.1 hRlo
          · have : R' ≤ (R : ℤ) + (n + 1 + 1) := by
              have : R' ≤ R1 + (n + 1) := hRhi
              have : R1 ≤ (R : ℤ) + 1 := hRmem.2
              omega
            simpa [Nat.succ_eq_add_one] using this
          · have hfirst : RelatesWithinSteps
                (toSingleTapeTM tm).TransitionRelation
                ⟨some s, tape⟩
                ⟨some (homeEndState (collectEndState tm cfg q s)), tape1⟩
                (cycleBoundMax L R) :=
              RelatesWithinSteps.mono (cycleBound_le hS.lt) hrel1
            have hsum := RelatesWithinSteps.trans hfirst hrel'
            have hle := cyclesBound_succ (n + 1) hLmem.1 hLmem.2 hRmem.1
              hRmem.2 hS.le
            exact RelatesWithinSteps.mono hle hsum

/-- `officialSucc` coincides with cslib's official `MultiTapeTM.step`,
by the exported official lemmas `step_of_state` (live) and `step_of_halt`
(already halted). -/
theorem officialSucc_eq_step (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) :
    officialSucc tm cfg = tm.step cfg := by
  cases h : cfg.state with
  | none =>
      rw [officialSucc, h, MultiTapeTM.step_of_halt h]
  | some q =>
      rw [officialSucc, h, MultiTapeTM.step_of_state h]

/-- `officialIter` coincides with cslib's official `MultiTapeTM.runFrom`,
which is defined as iteration of `tm.step`. -/
theorem officialIter_eq_runFrom (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (n : ℕ) :
    officialIter tm cfg n = tm.runFrom cfg n := by
  induction n with
  | zero =>
      simp [officialIter, MultiTapeTM.runFrom]
  | succ n ih =>
      rw [officialIter, officialSucc_eq_step, ih]
      change tm.step (tm.runFrom cfg n) = tm.runFrom cfg (n + 1)
      simp [MultiTapeTM.runFrom, Function.iterate_succ_apply']

/-- `cycles_pass` restated with cslib's official `runFrom`. -/
theorem cycles_pass_runFrom (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {s : SimState k Symbol State}
    (n : ℕ)
    (hS : InSegment cfg L R)
    (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .collect)
    (hin : s.inputSym = none) (hw : s.workSyms = fun _ => none)
    (hqs : s.q = cfg.state)
    (hlive : ∀ i < n, ∃ q, (tm.runFrom cfg i).state = some q) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (L' R' : ℤ)
      (s' : SimState k Symbol State),
      InSegment (tm.runFrom cfg n) L' R' ∧
      RepresentsTape (tm.runFrom cfg n) L' R' tape' L' ∧
      L - n ≤ L' ∧ L' ≤ L ∧ R ≤ R' ∧ R' ≤ R + n ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some s', tape'⟩ (cyclesBound n L R) := by
  have hlive' : ∀ i < n, ∃ q, (officialIter tm cfg i).state = some q := by
    intro i hi
    simpa [officialIter_eq_runFrom] using hlive i hi
  obtain ⟨tape', L', R', s', hS', hRep', hLlo, hLhi, hRlo, hRhi, hrel⟩ :=
    cycles_pass tm n hS hRep hp hin hw hqs hlive'
  refine ⟨tape', L', R', s', ?_, ?_, hLlo, hLhi, hRlo, hRhi, hrel⟩
  · simpa [officialIter_eq_runFrom] using hS'
  · simpa [officialIter_eq_runFrom] using hRep'


theorem homeEndState_of_halt (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (q : State)
    (s : SimState k Symbol State)
    (h : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state = none) :
    (homeEndState (collectEndState tm cfg q s)).phase = .postR ∧
      (homeEndState (collectEndState tm cfg q s)).afterOrigin = false := by
  unfold homeEndState collectEndState
  simp [h]

/-- `cycles_pass` together with the official end-state: a live official
successor leaves the simulator in a collect-ready state, and a halted
official successor (after at least one cycle) leaves it in `postR`. -/
theorem cycles_pass_full (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {s : SimState k Symbol State}
    (n : ℕ)
    (hS : InSegment cfg L R)
    (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .collect)
    (hin : s.inputSym = none) (hw : s.workSyms = fun _ => none)
    (hqs : s.q = cfg.state)
    (hlive : ∀ i < n, ∃ q, (officialIter tm cfg i).state = some q) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (L' R' : ℤ)
      (s' : SimState k Symbol State),
      InSegment (officialIter tm cfg n) L' R' ∧
      RepresentsTape (officialIter tm cfg n) L' R' tape' L' ∧
      L - n ≤ L' ∧ L' ≤ L ∧ R ≤ R' ∧ R' ≤ R + n ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some s', tape'⟩ (cyclesBound n L R) ∧
      (∀ q, (officialIter tm cfg n).state = some q →
        s'.phase = .collect ∧ s'.q = some q ∧
          s'.inputSym = none ∧ s'.workSyms = fun _ => none) ∧
      (0 < n → (officialIter tm cfg n).state = none →
        s'.phase = .postR ∧ s'.afterOrigin = false) := by
  induction n generalizing cfg L R tape s with
  | zero =>
      refine ⟨tape, L, R, s, hS, hRep, ?_, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simpa [cyclesBound] using
          (RelatesWithinSteps.refl (r := (toSingleTapeTM tm).TransitionRelation)
            ⟨some s, tape⟩)
      · intro q hq
        have : cfg.state = some q := by simpa [officialIter_zero] using hq
        refine ⟨hp, ?_, hin, hw⟩
        simpa [this] using hqs
      · intro hpos; omega
  | succ n ih =>
      obtain ⟨q, hq0⟩ := hlive 0 (Nat.zero_lt_succ n)
      have hqcfg : cfg.state = some q := by
        simpa [officialIter_zero] using hq0
      have hq : s.q = some q := by
        simpa [hqcfg] using hqs
      obtain ⟨tape1, expandL, expandR, hIn1, hRep1, hrel1⟩ :=
        cycle_pass tm hS hRep hp hq hin hw
      set cfg1 := officialSucc tm cfg
      have hcfg1 : officialSucc tm cfg =
          (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
        officialSucc_of_state tm hqcfg
      rw [← hcfg1] at hIn1 hRep1
      set L1 := afterUpdLLeft expandL L
      set R1 := afterUpdRRight expandR R
      have hLmem := afterUpdLLeft_mem expandL L
      have hRmem := afterUpdRRight_mem expandR R
      cases n with
      | zero =>
          refine ⟨tape1, L1, R1,
            homeEndState (collectEndState tm cfg q s), hIn1, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_⟩
          · simpa [officialIter, cfg1] using hRep1
          · have : (L : ℤ) - 1 ≤ L1 := hLmem.1
            simpa using this
          · exact hLmem.2
          · exact hRmem.1
          · have : R1 ≤ (R : ℤ) + 1 := hRmem.2
            simpa using this
          · have hmax : RelatesWithinSteps
                (toSingleTapeTM tm).TransitionRelation
                ⟨some s, tape⟩
                ⟨some (homeEndState (collectEndState tm cfg q s)), tape1⟩
                (cycleBoundMax L R) :=
              RelatesWithinSteps.mono (cycleBound_le hS.lt) hrel1
            have hle : cycleBoundMax L R ≤ cyclesBound 1 L R := by
              unfold cycleBoundMax cyclesBound
              omega
            exact RelatesWithinSteps.mono hle hmax
          · intro q' hq'
            have hact : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state =
                some q' := by
              have : (officialIter tm cfg 1).state = some q' := by
                simpa [officialIter, cfg1] using hq'
              rw [officialIter_succ, officialIter_zero,
                officialSucc_of_state tm hqcfg] at this
              simpa [Action.apply] using this
            exact cycleEndState_continue tm cfg q s hact
          · intro _ hnone
            have hact : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state =
                none := by
              have : (officialIter tm cfg 1).state = none := by
                simpa [officialIter, cfg1] using hnone
              rw [officialIter_succ, officialIter_zero,
                officialSucc_of_state tm hqcfg] at this
              simpa [Action.apply] using this
            exact homeEndState_of_halt tm cfg q s hact
      | succ n =>
          obtain ⟨q', hq1⟩ := hlive 1 (by omega)
          have hact : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state =
              some q' := by
            have : (officialIter tm cfg 1).state = some q' := hq1
            rw [officialIter_succ, officialIter_zero, officialSucc_of_state tm hqcfg]
              at this
            simpa [Action.apply] using this
          obtain ⟨hp1, hqs1, hin1, hw1⟩ :=
            cycleEndState_continue tm cfg q s hact
          have hqs1' :
              (homeEndState (collectEndState tm cfg q s)).q = cfg1.state := by
            rw [hqs1]
            simp [cfg1, officialSucc_of_state tm hqcfg, Action.apply, hact]
          have hlive1 : ∀ i < n + 1,
              ∃ q'', (officialIter tm cfg1 i).state = some q'' := by
            intro i hi
            have ⟨q'', hq''⟩ := hlive (i + 1) (by omega)
            refine ⟨q'', ?_⟩
            simpa [cfg1, officialIter_succ_left] using hq''
          obtain ⟨tape', L', R', s', hS', hRep', hLlo, hLhi, hRlo, hRhi, hrel',
              hliveEnd, hhaltEnd⟩ :=
            ih (cfg := cfg1) (L := L1) (R := R1) (tape := tape1)
              (s := homeEndState (collectEndState tm cfg q s))
              hIn1 hRep1 hp1 hin1 hw1 hqs1' hlive1
          refine ⟨tape', L', R', s', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [officialIter_succ_left, cfg1] using hS'
          · simpa [officialIter_succ_left, cfg1] using hRep'
          · have : (L : ℤ) - (n + 1 + 1) ≤ L' := by
              have : L1 - (n + 1) ≤ L' := hLlo
              have : (L : ℤ) - 1 ≤ L1 := hLmem.1
              omega
            simpa [Nat.succ_eq_add_one] using this
          · exact le_trans hLhi hLmem.2
          · exact le_trans hRmem.1 hRlo
          · have : R' ≤ (R : ℤ) + (n + 1 + 1) := by
              have : R' ≤ R1 + (n + 1) := hRhi
              have : R1 ≤ (R : ℤ) + 1 := hRmem.2
              omega
            simpa [Nat.succ_eq_add_one] using this
          · have hfirst : RelatesWithinSteps
                (toSingleTapeTM tm).TransitionRelation
                ⟨some s, tape⟩
                ⟨some (homeEndState (collectEndState tm cfg q s)), tape1⟩
                (cycleBoundMax L R) :=
              RelatesWithinSteps.mono (cycleBound_le hS.lt) hrel1
            have hsum := RelatesWithinSteps.trans hfirst hrel'
            have hle := cyclesBound_succ (n + 1) hLmem.1 hLmem.2 hRmem.1
              hRmem.2 hS.le
            exact RelatesWithinSteps.mono hle hsum
          · intro q'' hq''
            have : (officialIter tm cfg1 (n + 1)).state = some q'' := by
              simpa [officialIter_succ_left, cfg1] using hq''
            exact hliveEnd q'' this
          · intro hpos hnone
            have : (officialIter tm cfg1 (n + 1)).state = none := by
              simpa [officialIter_succ_left, cfg1] using hnone
            exact hhaltEnd (by omega) this

/-- `cycles_pass_full` restated with cslib's official `runFrom`. -/
theorem cycles_pass_runFrom_full (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {s : SimState k Symbol State}
    (n : ℕ)
    (hS : InSegment cfg L R)
    (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .collect)
    (hin : s.inputSym = none) (hw : s.workSyms = fun _ => none)
    (hqs : s.q = cfg.state)
    (hlive : ∀ i < n, ∃ q, (tm.runFrom cfg i).state = some q) :
    ∃ (tape' : BiTape (SimCell k Symbol)) (L' R' : ℤ)
      (s' : SimState k Symbol State),
      InSegment (tm.runFrom cfg n) L' R' ∧
      RepresentsTape (tm.runFrom cfg n) L' R' tape' L' ∧
      L - n ≤ L' ∧ L' ≤ L ∧ R ≤ R' ∧ R' ≤ R + n ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some s', tape'⟩ (cyclesBound n L R) ∧
      (∀ q, (tm.runFrom cfg n).state = some q →
        s'.phase = .collect ∧ s'.q = some q ∧
          s'.inputSym = none ∧ s'.workSyms = fun _ => none) ∧
      (0 < n → (tm.runFrom cfg n).state = none →
        s'.phase = .postR ∧ s'.afterOrigin = false) := by
  have hlive' : ∀ i < n, ∃ q, (officialIter tm cfg i).state = some q := by
    intro i hi
    simpa [officialIter_eq_runFrom] using hlive i hi
  obtain ⟨tape', L', R', s', hS', hRep', hLlo, hLhi, hRlo, hRhi, hrel, hliveEnd, hhaltEnd⟩ :=
    cycles_pass_full tm n hS hRep hp hin hw hqs hlive'
  refine ⟨tape', L', R', s', ?_, ?_, hLlo, hLhi, hRlo, hRhi, hrel, ?_, ?_⟩
  · simpa [officialIter_eq_runFrom] using hS'
  · simpa [officialIter_eq_runFrom] using hRep'
  · intro q hq
    apply hliveEnd
    simpa [officialIter_eq_runFrom] using hq
  · intro hpos hnone
    apply hhaltEnd hpos
    simpa [officialIter_eq_runFrom] using hnone

theorem cycleCell_origin {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R z : ℤ) :
    (cycleCell input cfg L R z).origin = true ↔ z = 0 := by
  simp [cycleCell]

theorem outputCell_ne_blank (a : Symbol) :
    outputCell (k := k) (Symbol := Symbol) a ≠ blankCell := by
  intro h
  have := congrArg SimCell.output h
  simp [outputCell, blankCell] at this

theorem packCell_cleanOutput (c : SimCell k Symbol) (y : List Symbol) (z : ℤ)
    (h : c.output = outputAt y z) :
    packCell (cleanOutput c) =
      tapeLook (BiTape.mk₁ (simEncodeOutput (k := k) y)) z := by
  unfold cleanOutput
  rw [h]
  cases hout : outputAt y z with
  | none =>
      simp [packCell]
      rw [tapeLook_mk₁]
      rcases outputAt_eq_none_of hout with hz | hz
      · simp [show ¬ 0 ≤ z by omega]
      · by_cases h0 : 0 ≤ z
        · have hlen : y.length ≤ z.toNat := le_toNat_of_le h0 hz
          simp [h0, simEncodeOutput, List.getElem?_map, List.getElem?_eq_none hlen]
        · simp [show ¬ 0 ≤ z by omega]
  | some a =>
      have hne : outputCell (k := k) a ≠ blankCell := outputCell_ne_blank a
      simp [packCell, hne]
      have ⟨h0, hlt⟩ := outputAt_eq_some_imp hout
      have hltn : z.toNat < y.length := by
        have hzval : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h0
        omega
      have hget : y[z.toNat]? = some a := by
        unfold outputAt at hout
        rw [if_pos ⟨h0, hltn⟩] at hout
        exact hout
      rw [tapeLook_mk₁]
      simp [h0, simEncodeOutput, List.getElem?_map, hget]

theorem packCell_cleanOutput_cycleCell {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R z : ℤ) :
    packCell (cleanOutput (cycleCell input cfg L R z)) =
      tapeLook (BiTape.mk₁ (simEncodeOutput (k := k) cfg.output)) z :=
  packCell_cleanOutput _ _ _ (by simp [cycleCell])

theorem cleanOutput_origin (c : SimCell k Symbol) :
    (cleanOutput c).origin = false := by
  unfold cleanOutput
  cases c.output <;> simp [blankCell, outputCell]

theorem cleanOutputKeepOrigin_of_not_origin (c : SimCell k Symbol)
    (h : c.origin = false) :
    cleanOutputKeepOrigin c = cleanOutput c := by
  apply SimCell.ext' <;> first | rfl | exact (h.trans (cleanOutput_origin c).symm)

theorem cleanOutputKeepOrigin_blank :
    cleanOutputKeepOrigin (blankCell (k := k) (Symbol := Symbol)) = blankCell := by
  simp [cleanOutputKeepOrigin, cleanOutput, blankCell]

theorem simTr_postR_of_not_right (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .postR) (hr : (readCell cell).rightMark = false) :
    simTr tm s cell =
      (⟨packCell
          (if s.afterOrigin || (readCell cell).origin then
              cleanOutputKeepOrigin (readCell cell)
            else blankCell),
          some Dir.right⟩,
        some { s with
          phase := .postR
          afterOrigin := s.afterOrigin || (readCell cell).origin }) := by
  unfold simTr
  rw [hp]
  simp [hr]

theorem simTr_postR_of_right (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .postR) (hr : (readCell cell).rightMark = true) :
    simTr tm s cell =
      (⟨packCell
          (if s.afterOrigin || (readCell cell).origin then
              cleanOutputKeepOrigin (readCell cell)
            else blankCell),
          some Dir.left⟩,
        some { s with
          phase := .postL
          afterOrigin := s.afterOrigin || (readCell cell).origin }) := by
  unfold simTr
  rw [hp]
  simp [hr]

theorem simTr_postL_of_origin (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .postL) (ho : (readCell cell).origin = true) :
    simTr tm s cell =
      (⟨packCell (cleanOutput (readCell cell)), none⟩, none) := by
  unfold simTr
  rw [hp]
  simp [ho]

theorem simTr_postL_of_not_origin (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol))
    (hp : s.phase = .postL) (ho : (readCell cell).origin = false) :
    simTr tm s cell =
      (⟨packCell (cleanOutput (readCell cell)), some Dir.left⟩,
        some { s with phase := .postL }) := by
  unfold simTr
  rw [hp]
  simp [ho]

/-- The cell written by the postamble right pass at absolute column `z`. -/
def postambleCell {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R z : ℤ) : SimCell k Symbol :=
  cleanOutputKeepOrigin (cycleCell input cfg L R z)

/-- Mid-postamble right-pass layout: columns strictly left of the head have
already been rewritten; the head and everything to its right still show the
between-cycle cells. -/
def RepresentsPostR {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) (tape : BiTape (SimCell k Symbol)) (pos : ℤ) : Prop :=
  ∀ z, tapeAt tape pos z =
    if z < pos then packCell (postambleCell cfg L R z)
    else packCell (cycleCell input cfg L R z)

/-- Mid-postamble left-pass layout: columns in `(pos, R)` have been
origin-stripped; every other column still has the right-pass rewrite
(origin kept at `0`). -/
def RepresentsPostL {input : List Symbol} (cfg : Cfg k Symbol State input)
    (L R : ℤ) (tape : BiTape (SimCell k Symbol)) (pos : ℤ) : Prop :=
  ∀ z, tapeAt tape pos z =
    if pos < z ∧ z < R then packCell (cleanOutput (cycleCell input cfg L R z))
    else packCell (postambleCell cfg L R z)

theorem packCell_postamble_outside {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R z : ℤ}
    (hS : InSegment cfg L R) (h : z < L ∨ R < z) :
    packCell (postambleCell cfg L R z) = none := by
  have : cycleCell input cfg L R z = blankCell := cycleCell_blank_outside hS h
  simp [postambleCell, this, cleanOutputKeepOrigin_blank, packCell]

theorem RepresentsPostR_of_RepresentsTape {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)}
    (hS : InSegment cfg L R) (h : RepresentsTape cfg L R tape L) :
    RepresentsPostR cfg L R tape L := by
  intro z
  by_cases hz : z < L
  · have heq : packCell (postambleCell cfg L R z) =
        packCell (cycleCell input cfg L R z) := by
      rw [packCell_postamble_outside hS (Or.inl hz),
        packCell_cycleCell_outside hS (Or.inl hz)]
    simpa [RepresentsPostR, hz] using (h z).trans heq.symm
  · have hz' : ¬ z < L := by omega
    rw [if_neg hz']
    exact h z

theorem RepresentsPostR_readCell {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsPostR cfg L R tape pos) :
    readCell tape.head = cycleCell input cfg L R pos := by
  have hhead : tape.head = packCell (cycleCell input cfg L R pos) := by
    have hz := h pos
    have hlt : ¬ (pos < pos) := by omega
    simpa [tapeAt_at_pos, hlt] using hz
  rw [hhead, readCell_packCell]

theorem postRWrite_eq_postamble {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R pos : ℤ) (after : Bool)
    (hafter : after = decide (0 < pos)) :
    (if after || (cycleCell input cfg L R pos).origin then
        cleanOutputKeepOrigin (cycleCell input cfg L R pos)
      else blankCell) =
      postambleCell cfg L R pos := by
  unfold postambleCell
  by_cases h : (after || (cycleCell input cfg L R pos).origin) = true
  · simp [h]
  · have hfalse : (after || (cycleCell input cfg L R pos).origin) = false :=
      Bool.eq_false_iff.mpr h
    have h1 : after = false := (Bool.or_eq_false_iff.mp hfalse).1
    have h2 : (cycleCell input cfg L R pos).origin = false :=
      (Bool.or_eq_false_iff.mp hfalse).2
    have hpos : pos < 0 := by
      have hn : ¬ 0 < pos := by
        rw [hafter] at h1
        exact of_decide_eq_false h1
      have hne : pos ≠ 0 := by
        intro hz
        have : (cycleCell input cfg L R pos).origin = true :=
          (cycleCell_origin cfg L R pos).mpr hz
        exact Bool.false_ne_true (h2.symm.trans this)
      omega
    have hout : (cycleCell input cfg L R pos).output = none := by
      simp [cycleCell, outputAt_of_neg hpos]
    have : cleanOutputKeepOrigin (cycleCell input cfg L R pos) = blankCell := by
      unfold cleanOutputKeepOrigin cleanOutput
      simp [hout, h2, blankCell]
    simp [hfalse, this]



theorem decide_origin_after_succ (pos : ℤ) :
    (decide (0 < pos) || decide (pos = 0)) = decide (0 < pos + 1) := by
  by_cases h : 0 < pos
  · have hs : 0 < pos + 1 := by omega
    have hne : pos ≠ 0 := by omega
    simp [h, hs, hne]
  · by_cases h0 : pos = 0
    · subst h0
      simp
    · have hs : ¬ 0 < pos + 1 := by omega
      simp [h, h0, hs]

/-- Mid-window postamble right step: rewrite the current column and move right. -/
theorem postR_step_mid (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hRep : RepresentsPostR cfg L R tape pos)
    (hp : s.phase = .postR)
    (hafter : s.afterOrigin = decide (0 < pos))
    (hposR : pos < R) :
    let c := cycleCell input cfg L R pos
    let after' := s.afterOrigin || c.origin
    let c' :=
      if after' then cleanOutputKeepOrigin c else blankCell
    let tape' := (tape.write (packCell c')).optionMove (some Dir.right)
    let s' : SimState k Symbol State :=
      { s with phase := .postR, afterOrigin := after' }
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      RepresentsPostR cfg L R tape' (pos + 1) ∧
      s'.afterOrigin = decide (0 < pos + 1) ∧
      s'.phase = .postR := by
  intro c after' c' tape' s'
  have hread : readCell tape.head = c := RepresentsPostR_readCell hRep
  have hr : c.rightMark = false := by
    change decide (pos = R) = false
    exact decide_eq_false (by omega)
  have hwrite : c' = postambleCell cfg L R pos := by
    change (if s.afterOrigin || c.origin then cleanOutputKeepOrigin c else blankCell) =
      postambleCell cfg L R pos
    simpa [c] using postRWrite_eq_postamble cfg L R pos s.afterOrigin hafter
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_postR_of_not_right tm s tape.head hp
      (by simpa [hread] using hr)]
    simp [hread, c, after', c', tape', s']
    rfl
  refine ⟨hstep, ?_, ?_, rfl⟩
  · intro z
    rw [tapeAt_write_optionMove_right]
    have hz := hRep z
    by_cases heq : z = pos
    · have hlt : z < pos + 1 := by omega
      simp [heq, hlt, hwrite]
    · by_cases hlt : z < pos + 1
      · have hlt' : z < pos := by omega
        simp [heq, hlt, hz, hlt']
      · have hn : ¬ z < pos := by omega
        simp [heq, hlt, hz, hn]
  · change after' = decide (0 < pos + 1)
    simp [after', hafter, c, cycleCell]
    exact decide_origin_after_succ pos

/-- Last postamble right step, at the right mark: rewrite and turn left into `postL`. -/
theorem postR_step_right (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsPostR cfg L R tape R)
    (hp : s.phase = .postR)
    (hafter : s.afterOrigin = decide (0 < R)) :
    let c := cycleCell input cfg L R R
    let after' := s.afterOrigin || c.origin
    let c' :=
      if after' then cleanOutputKeepOrigin c else blankCell
    let tape' := (tape.write (packCell c')).optionMove (some Dir.left)
    let s' : SimState k Symbol State :=
      { s with phase := .postL, afterOrigin := after' }
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      RepresentsPostL cfg L R tape' (R - 1) ∧
      s'.phase = .postL := by
  intro c after' c' tape' s'
  have hread : readCell tape.head = c := RepresentsPostR_readCell hRep
  have hr : c.rightMark = true := (cycleCell_rightMark cfg L R R).mpr rfl
  have hwrite : c' = postambleCell cfg L R R := by
    change (if s.afterOrigin || c.origin then cleanOutputKeepOrigin c else blankCell) =
      postambleCell cfg L R R
    simpa [c] using postRWrite_eq_postamble cfg L R R s.afterOrigin hafter
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_postR_of_right tm s tape.head hp
      (by simpa [hread] using hr)]
    simp [hread, c, after', c', tape', s']
    rfl
  refine ⟨hstep, ?_, rfl⟩
  intro z
  rw [tapeAt_write_optionMove_left]
  have hz := hRep z
  have hmid : ¬ (R - 1 < z ∧ z < R) := by omega
  by_cases hzR : z = R
  · subst hzR
    simp [hmid, hwrite]
  · simp [hmid, hzR]
    by_cases hlt : z < R
    · simp [hz, hlt]
    · have hout : R < z := by omega
      have hn : ¬ z < R := by omega
      rw [hz, show (if z < R then packCell (postambleCell cfg L R z)
          else packCell (cycleCell input cfg L R z)) =
          packCell (cycleCell input cfg L R z) by simp [hn]]
      rw [packCell_cycleCell_outside hS (Or.inr hout),
        packCell_postamble_outside hS (Or.inr hout)]

/-- From a `postR` state at `pos ≤ R`, reach `postL` at `R-1` in `(R-pos).toNat+1` steps. -/
theorem postR_pass_from (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsPostR cfg L R tape pos)
    (hp : s.phase = .postR)
    (hafter : s.afterOrigin = decide (0 < pos))
    (hpos : L ≤ pos) (hposR : pos ≤ R) :
    ∃ tape' s',
      RepresentsPostL cfg L R tape' (R - 1) ∧
      s'.phase = .postL ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some s', tape'⟩ ((R - pos).toNat + 1) := by
  induction hn : (R - pos).toNat generalizing pos tape s with
  | zero =>
      have hposEq : pos = R := by omega
      cases hposEq
      obtain ⟨hstep, hRep', hph⟩ := postR_step_right tm hS hRep hp hafter
      refine ⟨_, _, hRep', hph, RelatesWithinSteps.single ?_⟩
      exact hstep
  | succ n ih =>
      have hlt : pos < R := by omega
      obtain ⟨hstep, hRep', hafter', hph'⟩ :=
        postR_step_mid (tm := tm) (cfg := cfg) (L := L) (R := R) hRep hp hafter hlt
      have hnat : (R - (pos + 1)).toNat = n := by
        have hsub : R - (pos + 1) = (R - pos) - 1 := by ring
        rw [hsub, toNat_sub_one (by omega), hn]
        simp
      obtain ⟨tape'', s'', hRep'', hph'', hrel⟩ :=
        ih (tape := (tape.write (packCell
              (if s.afterOrigin || (cycleCell input cfg L R pos).origin then
                  cleanOutputKeepOrigin (cycleCell input cfg L R pos)
                else blankCell))).optionMove (some Dir.right))
          (s := { s with
            phase := .postR
            afterOrigin := s.afterOrigin || (cycleCell input cfg L R pos).origin })
          (pos := pos + 1) hRep' (by simp) hafter' (by omega) (by omega) hnat
      refine ⟨tape'', s'', hRep'', hph'', ?_⟩
      have hfirst : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some s, tape⟩
          ⟨some { s with
              phase := .postR
              afterOrigin := s.afterOrigin || (cycleCell input cfg L R pos).origin },
            (tape.write (packCell
              (if s.afterOrigin || (cycleCell input cfg L R pos).origin then
                  cleanOutputKeepOrigin (cycleCell input cfg L R pos)
                else blankCell))).optionMove (some Dir.right)⟩
          1 :=
        RelatesWithinSteps.single hstep
      have hsum := RelatesWithinSteps.trans hfirst hrel
      have hbound : 1 + (n + 1) = n + 1 + 1 := by omega
      rwa [hbound] at hsum

/-- Full postamble right pass, starting at the left mark. -/
theorem postR_pass (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .postR)
    (hafter : s.afterOrigin = false) :
    ∃ tape' s',
      RepresentsPostL cfg L R tape' (R - 1) ∧
      s'.phase = .postL ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨some s', tape'⟩ ((R - L).toNat + 1) := by
  have hL : L ≤ 0 := hS.2.2.1
  have hafter' : s.afterOrigin = decide (0 < L) := by
    have : ¬ 0 < L := by omega
    simpa [hafter, decide_eq_false this]
  exact postR_pass_from tm hS (RepresentsPostR_of_RepresentsTape hS hRep)
    hp hafter' le_rfl (le_of_lt hS.lt)



theorem cleanOutput_keepOrigin (c : SimCell k Symbol) :
    cleanOutput (cleanOutputKeepOrigin c) = cleanOutput c := by
  unfold cleanOutputKeepOrigin cleanOutput
  cases c.output <;> simp [blankCell, outputCell, cleanOutput]

theorem postambleCell_origin {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R z : ℤ) :
    (postambleCell cfg L R z).origin = decide (z = 0) := by
  simp [postambleCell, cleanOutputKeepOrigin, cycleCell]

theorem RepresentsPostL_readCell {input : List Symbol}
    {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    (h : RepresentsPostL cfg L R tape pos) :
    readCell tape.head = postambleCell cfg L R pos := by
  have hz := h pos
  have hn : ¬ (pos < pos ∧ pos < R) := by omega
  have hhead : tape.head = packCell (postambleCell cfg L R pos) := by
    simpa [tapeAt_at_pos, hn] using hz
  rw [hhead, readCell_packCell]

theorem cleanOutput_postambleCell {input : List Symbol}
    (cfg : Cfg k Symbol State input) (L R z : ℤ) :
    cleanOutput (postambleCell cfg L R z) =
      cleanOutput (cycleCell input cfg L R z) :=
  cleanOutput_keepOrigin _

/-- Mid-window postamble left step: origin-strip the current column and move left. -/
theorem postL_step_mid (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hRep : RepresentsPostL cfg L R tape pos)
    (hp : s.phase = .postL)
    (hpos : 0 < pos) (hposR : pos < R) :
    let c := postambleCell cfg L R pos
    let tape' :=
      (tape.write (packCell (cleanOutput c))).optionMove (some Dir.left)
    let s' : SimState k Symbol State := { s with phase := .postL }
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ ∧
      RepresentsPostL cfg L R tape' (pos - 1) ∧
      s'.phase = .postL := by
  intro c tape' s'
  have hread : readCell tape.head = c := RepresentsPostL_readCell hRep
  have ho : c.origin = false := by
    have hne : pos ≠ 0 := by omega
    simp [c, postambleCell_origin, hne]
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨some s', tape'⟩ := by
    rw [step_apply_simTr, simTr_postL_of_not_origin tm s tape.head hp
      (by simpa [hread] using ho)]
    simp [hread, c, tape', s']
    rfl
  refine ⟨hstep, ?_, rfl⟩
  intro z
  rw [tapeAt_write_optionMove_left]
  have hz := hRep z
  by_cases heq : z = pos
  · have hmid : pos - 1 < z ∧ z < R := by omega
    rw [show (if z = pos then packCell (cleanOutput c) else tapeAt tape pos z) =
          packCell (cleanOutput c) by simp [heq]]
    rw [show (if pos - 1 < z ∧ z < R then
          packCell (cleanOutput (cycleCell input cfg L R z))
        else packCell (postambleCell cfg L R z)) =
          packCell (cleanOutput (cycleCell input cfg L R z)) by simp [hmid]]
    simp [c, heq, cleanOutput_postambleCell]
  · by_cases hmid : pos - 1 < z ∧ z < R
    · have hold : pos < z ∧ z < R := by omega
      simp [heq, hmid, hz, hold]
    · have hold : ¬ (pos < z ∧ z < R) := by omega
      simp [heq, hmid, hz, hold]

/-- Last postamble left step, at the origin: write the official output cell and halt. -/
theorem postL_step_origin (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsPostL cfg L R tape 0)
    (hp : s.phase = .postL) :
    let c := postambleCell cfg L R 0
    let tape' := (tape.write (packCell (cleanOutput c))).optionMove none
    (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨none, tape'⟩ ∧
      (∀ z, tapeLook tape' z =
        tapeLook (BiTape.mk₁ (simEncodeOutput (k := k) cfg.output)) z) := by
  intro c tape'
  have hread : readCell tape.head = c := RepresentsPostL_readCell hRep
  have ho : c.origin = true := by simp [c, postambleCell_origin]
  have hstep :
      (toSingleTapeTM tm).step ⟨some s, tape⟩ = some ⟨none, tape'⟩ := by
    rw [step_apply_simTr, simTr_postL_of_origin tm s tape.head hp
      (by simpa [hread] using ho)]
    simp [hread, c, tape']
    rfl
  refine ⟨hstep, ?_⟩
  intro z
  have hlook : tapeLook tape' z = tapeAt tape' 0 z := by
    simp [tapeAt]
  rw [hlook, tapeAt_write_optionMove_none]
  have hz := hRep z
  have hpack :
      packCell (cleanOutput c) =
        tapeLook (BiTape.mk₁ (simEncodeOutput (k := k) cfg.output)) 0 := by
    simpa [c, cleanOutput_postambleCell] using
      packCell_cleanOutput_cycleCell (cfg := cfg) L R 0
  by_cases heq : z = 0
  · simp [heq, hpack]
  · have hmid : ¬ (0 < z ∧ z < R) ∨ (0 < z ∧ z < R) := by
      by_cases h : 0 < z ∧ z < R
      · exact Or.inr h
      · exact Or.inl h
    -- tapeAt old 0 z = if 0<z ∧ z<R then packCell clean else packCell postamble
    -- both equal packCell (cleanOutput (cycleCell z)) when z≠0 (origin false)
    have hclean :
        packCell (cleanOutput (cycleCell input cfg L R z)) =
          tapeLook (BiTape.mk₁ (simEncodeOutput (k := k) cfg.output)) z :=
      packCell_cleanOutput_cycleCell cfg L R z
    by_cases hmid' : 0 < z ∧ z < R
    · simp [heq, hz, hmid', hclean]
    · have hpost :
          packCell (postambleCell cfg L R z) =
            packCell (cleanOutput (cycleCell input cfg L R z)) := by
        have horig : (cycleCell input cfg L R z).origin = false := by
          have : z ≠ 0 := by omega
          simpa [cycleCell, this]
        simp [postambleCell, cleanOutputKeepOrigin_of_not_origin _ horig]
      simp [heq, hz, hmid', hpost, hclean]

/-- From a `postL` state at `pos` with `0 ≤ pos < R`, halt at the origin
in `pos.toNat + 1` steps, with the tape agreeing pointwise with
`BiTape.mk₁ (simEncodeOutput cfg.output)`. -/
theorem postL_pass_from (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)} {pos : ℤ}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsPostL cfg L R tape pos)
    (hp : s.phase = .postL)
    (hpos : 0 ≤ pos) (hposR : pos < R) :
    ∃ tape',
      (∀ z, tapeLook tape' z =
        tapeLook (BiTape.mk₁ (simEncodeOutput (k := k) cfg.output)) z) ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨none, tape'⟩ (pos.toNat + 1) := by
  induction hn : pos.toNat generalizing pos tape s with
  | zero =>
      have hposEq : pos = 0 := by omega
      cases hposEq
      obtain ⟨hstep, hlook⟩ := postL_step_origin tm hS hRep hp
      refine ⟨_, hlook, RelatesWithinSteps.single ?_⟩
      exact hstep
  | succ n ih =>
      have hlt : 0 < pos := by omega
      obtain ⟨hstep, hRep', hph'⟩ :=
        postL_step_mid (tm := tm) (cfg := cfg) (L := L) (R := R)
          hRep hp hlt hposR
      have hnat : (pos - 1).toNat = n := by
        have : 1 ≤ pos := by omega
        rw [toNat_sub_one this, hn]
        simp
      obtain ⟨tape'', hlook, hrel⟩ :=
        ih (tape := (tape.write (packCell (cleanOutput
              (postambleCell cfg L R pos)))).optionMove (some Dir.left))
          (s := { s with phase := .postL })
          (pos := pos - 1) hRep' (by simp) (by omega) (by omega) hnat
      refine ⟨tape'', hlook, ?_⟩
      have hfirst : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
          ⟨some s, tape⟩
          ⟨some { s with phase := .postL },
            (tape.write (packCell (cleanOutput
              (postambleCell cfg L R pos)))).optionMove (some Dir.left)⟩
          1 :=
        RelatesWithinSteps.single hstep
      have hsum := RelatesWithinSteps.trans hfirst hrel
      have hbound : 1 + (n + 1) = n + 1 + 1 := by omega
      rwa [hbound] at hsum

/-- Full postamble: from `postR` at the left mark, rewrite the window and
halt with a tape that agrees pointwise with `mk₁ (simEncodeOutput output)`. -/
def postambleBound (L R : ℤ) : ℕ :=
  (R - L).toNat + 1 + (R - 1).toNat + 1

theorem postamble_pass (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .postR)
    (hafter : s.afterOrigin = false) :
    ∃ tape',
      (∀ z, tapeLook tape' z =
        tapeLook (BiTape.mk₁ (simEncodeOutput (k := k) cfg.output)) z) ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨none, tape'⟩ (postambleBound L R) := by
  obtain ⟨tape1, s1, hRep1, hph1, hrel1⟩ := postR_pass tm hS hRep hp hafter
  have hR : (1 : ℤ) ≤ R := le_trans (by omega) hS.2.2.2.1
  have hpos : 0 ≤ R - 1 := by omega
  have hposR : R - 1 < R := by omega
  obtain ⟨tape', hlook, hrel2⟩ :=
    postL_pass_from tm hS hRep1 hph1 hpos hposR
  refine ⟨tape', hlook, ?_⟩
  have hsum := RelatesWithinSteps.trans hrel1 hrel2
  have hbound : (R - L).toNat + 1 + ((R - 1).toNat + 1) = postambleBound L R := by
    unfold postambleBound
    exact (Nat.add_assoc _ _ 1).symm
  exact hbound ▸ hsum



theorem stackGet_eq_getD {Γ : Type*} (s : StackTape Γ) (n : ℕ) :
    stackGet s n = s.toList[n]?.getD none := by
  induction n generalizing s with
  | zero =>
      cases hs : s.toList with
      | nil =>
          have hh : s.head = none := by
            unfold StackTape.head
            rw [hs]
          simp [stackGet, hh, hs]
      | cons x t =>
          have hh : s.head = x := by
            unfold StackTape.head
            rw [hs]
          simp [stackGet, hh, hs]
  | succ n ih =>
      have ht : s.tail.toList = s.toList.tail := by
        unfold StackTape.tail
        split <;> rename_i hl
        · simp [StackTape.nil_toList, hl]
        · simp [hl]
      rw [stackGet_succ, ih, ht]
      cases s.toList <;> simp

theorem eq_nil_of_toList_nil {Γ : Type*} (s : StackTape Γ)
    (h : s.toList = []) : s = StackTape.nil := by
  cases s
  cases h
  rfl

theorem exists_some_of_toList_ne_nil {Γ : Type*} (s : StackTape Γ)
    (hs : s.toList ≠ []) : ∃ n a, stackGet s n = some a := by
  have hlast := s.toList_getLast?_ne_some_none
  have hgl : s.toList.getLast? = some (s.toList.getLast hs) :=
    List.getLast?_eq_getLast hs
  have hne : s.toList.getLast hs ≠ none := by
    intro hn
    exact hlast (hgl.trans (congrArg some hn))
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨s.toList.length - 1, a, ?_⟩
  have hi : s.toList.length - 1 < s.toList.length := by
    have : 0 < s.toList.length := List.length_pos_of_ne_nil hs
    omega
  rw [stackGet_eq_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have : s.toList[s.toList.length - 1] = s.toList.getLast hs :=
    (List.getLast_eq_getElem hs).symm
  exact this.trans ha

theorem eq_nil_of_stackGet_none {Γ : Type*} (s : StackTape Γ)
    (h : ∀ n, stackGet s n = none) : s = StackTape.nil := by
  by_cases hs : s.toList = []
  · exact eq_nil_of_toList_nil s hs
  · obtain ⟨n, a, ha⟩ := exists_some_of_toList_ne_nil s hs
    cases (h n).symm.trans ha

theorem toList_length_tail {Γ : Type*} (s : StackTape Γ) :
    s.tail.toList.length = s.toList.length - 1 := by
  unfold StackTape.tail
  split <;> rename_i hl
  · simp [StackTape.nil_toList, hl]
  · simp [hl]

theorem eq_of_stackGet {Γ : Type*} {s₁ s₂ : StackTape Γ}
    (h : ∀ n, stackGet s₁ n = stackGet s₂ n) : s₁ = s₂ := by
  induction hn : s₁.toList.length generalizing s₁ s₂ with
  | zero =>
      have hs1 : s₁.toList = [] := List.length_eq_zero_iff.mp hn
      have hs1' : s₁ = StackTape.nil := eq_nil_of_toList_nil s₁ hs1
      have hs2 : s₂ = StackTape.nil := by
        apply eq_nil_of_stackGet_none
        intro n
        rw [← h n, hs1']
        exact stackGet_nil n
      exact hs1'.trans hs2.symm
  | succ n ih =>
      refine (StackTape.eq_iff s₁ s₂).mpr ⟨?_, ?_⟩
      · simpa [stackGet_zero] using h 0
      · apply ih
        · intro k
          simpa [stackGet_succ] using h (k + 1)
        · have : 0 < s₁.toList.length := by omega
          rw [toList_length_tail, hn]
          simp

theorem tapeLook_of_pos {Γ : Type*} (t : BiTape Γ) {d : ℤ} (hd : 0 < d) :
    tapeLook t d = stackGet t.right (d - 1).toNat := by
  simp [tapeLook, show d ≠ 0 by omega, hd]

theorem tapeLook_of_neg {Γ : Type*} (t : BiTape Γ) {d : ℤ} (hd : d < 0) :
    tapeLook t d = stackGet t.left (-d - 1).toNat := by
  simp [tapeLook, show d ≠ 0 by omega, show ¬ 0 < d by omega]

theorem stackGet_right_eq_tapeLook {Γ : Type*} (t : BiTape Γ) (n : ℕ) :
    stackGet t.right n = tapeLook t ((n : ℤ) + 1) := by
  have hd : (0 : ℤ) < n + 1 := by omega
  have hidx : ((n : ℤ) + 1 - 1).toNat = n := by
    have : (n : ℤ) + 1 - 1 = n := by omega
    simp [this]
  rw [tapeLook_of_pos t hd, hidx]

theorem stackGet_left_eq_tapeLook {Γ : Type*} (t : BiTape Γ) (n : ℕ) :
    stackGet t.left n = tapeLook t (-(n : ℤ) - 1) := by
  have hd : (-(n : ℤ) - 1) < 0 := by omega
  have hidx : (-(-(n : ℤ) - 1) - 1).toNat = n := by
    have : -(-(n : ℤ) - 1) - 1 = n := by omega
    simp [this]
  rw [tapeLook_of_neg t hd, hidx]

theorem eq_of_tapeLook {Γ : Type*} {t₁ t₂ : BiTape Γ}
    (h : ∀ z, tapeLook t₁ z = tapeLook t₂ z) : t₁ = t₂ := by
  have hhead : t₁.head = t₂.head := by simpa [tapeLook_zero] using h 0
  have hleft : t₁.left = t₂.left := by
    apply eq_of_stackGet
    intro n
    rw [stackGet_left_eq_tapeLook, stackGet_left_eq_tapeLook, h]
  have hright : t₁.right = t₂.right := by
    apply eq_of_stackGet
    intro n
    rw [stackGet_right_eq_tapeLook, stackGet_right_eq_tapeLook, h]
  cases t₁; cases t₂
  simp_all

/-- After the postamble the simulator tape is exactly the official
single-tape halt tape of the encoded output. -/
theorem postamble_haltTape (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {cfg : Cfg k Symbol State input} {L R : ℤ}
    {tape : BiTape (SimCell k Symbol)}
    {s : SimState k Symbol State}
    (hS : InSegment cfg L R)
    (hRep : RepresentsTape cfg L R tape L)
    (hp : s.phase = .postR)
    (hafter : s.afterOrigin = false) :
    ∃ tape',
      tape' = BiTape.mk₁ (simEncodeOutput (k := k) cfg.output) ∧
      RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
        ⟨some s, tape⟩ ⟨none, tape'⟩ (postambleBound L R) := by
  obtain ⟨tape', hlook, hrel⟩ := postamble_pass tm hS hRep hp hafter
  refine ⟨tape', eq_of_tapeLook hlook, hrel⟩



theorem exists_first_halt (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) {t : ℕ}
    (h : (tm.runFrom cfg t).state = none) :
    ∃ τ ≤ t, (tm.runFrom cfg τ).state = none ∧
      ∀ i < τ, ∃ q, (tm.runFrom cfg i).state = some q := by
  induction t with
  | zero =>
      refine ⟨0, le_rfl, h, ?_⟩
      intro i hi
      exact (Nat.not_lt_zero i hi).elim
  | succ t ih =>
      by_cases h0 : (tm.runFrom cfg t).state = none
      · obtain ⟨τ, hτle, hτ, hlive⟩ := ih h0
        exact ⟨τ, Nat.le_succ_of_le hτle, hτ, hlive⟩
      · refine ⟨t + 1, le_rfl, h, ?_⟩
        intro i hi
        have hi' : i ≤ t := Nat.lt_succ_iff.mp hi
        rcases eq_or_lt_of_le hi' with rfl | hlt
        · exact Option.ne_none_iff_exists'.mp h0
        · have hlive_i : (tm.runFrom cfg i).state ≠ none := by
            intro hnone
            have heq := MultiTapeTM.runFrom_eq_of_halt tm cfg (le_of_lt hlt) hnone
            have : (tm.runFrom cfg t).state = none := by
              rw [heq]
              exact hnone
            exact h0 this
          exact Option.ne_none_iff_exists'.mp hlive_i

theorem initCfg_state (tm : MultiTapeTM k Symbol State) (input : List Symbol) :
    (tm.initCfg input).state = some tm.q₀ := by
  simp [MultiTapeNTM.initCfg, Cfg.init]

theorem initCfg_runFrom_zero_not_halt
    (tm : MultiTapeTM k Symbol State) (input : List Symbol) :
    (tm.runFrom (tm.initCfg input) 0).state ≠ none := by
  simp [MultiTapeTM.runFrom, initCfg_state]

theorem first_halt_pos (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {t τ : ℕ}
    (hτ : (tm.runFrom (tm.initCfg input) τ).state = none)
    (hlive : ∀ i < τ, ∃ q, (tm.runFrom (tm.initCfg input) i).state = some q) :
    0 < τ := by
  cases τ with
  | zero => exact (initCfg_runFrom_zero_not_halt tm input hτ).elim
  | succ _ => exact Nat.succ_pos _

theorem cyclesBound_le_simTime (n t : ℕ) :
    cyclesBound t 0 ((n : ℤ) + 1) ≤ simTime t (n + 1) := by
  unfold cyclesBound
  have hW : (((n : ℤ) + 1) - (0 : ℤ)).toNat = n + 1 := by simp
  rw [hW, simTime_eq]
  have h1 : 4 * (n + t + 2) ≤ 8 * (n + 1 + t) + 12 := by omega
  have h2 : 4 * t * (n + 1 + t + 1) = t * (4 * (n + t + 2)) := by
    ring
  have h3 : t * (4 * (n + t + 2)) ≤ t * (8 * (n + 1 + t) + 12) :=
    Nat.mul_le_mul_left t h1
  omega

theorem toNat_nat_add (n t : ℕ) :
    ((n : ℤ) + t).toNat = n + t := by
  rw [show (n : ℤ) + t = ((n + t : ℕ) : ℤ) by simp]
  exact Int.toNat_natCast _

theorem toNat_nat_add_add (n a b : ℕ) :
    ((n : ℤ) + a + b).toNat = n + a + b := by
  rw [show (n : ℤ) + a + b = ((n + a + b : ℕ) : ℤ) by simp]
  exact Int.toNat_natCast _

theorem postambleBound_le_of_window (n t m : ℕ) {L' R' : ℤ}
    (hLlo : (0 : ℤ) - t ≤ L') (hLhi : L' ≤ 0)
    (hRlo : ((n : ℤ) + 1) ≤ R') (hRhi : R' ≤ (n : ℤ) + 1 + t) :
    postambleBound L' R' ≤ simPostamble (n + t + m + 2) := by
  have hW : (R' - L').toNat ≤ n + 1 + 2 * t := by
    have : R' - L' ≤ (n : ℤ) + 1 + 2 * t := by omega
    have : (R' - L').toNat ≤ ((n : ℤ) + 1 + 2 * t).toNat :=
      Int.toNat_le_toNat this
    have hcast : ((n : ℤ) + 1 + 2 * t).toNat = n + 1 + 2 * t := by
      rw [show (n : ℤ) + 1 + 2 * t = ((n + 1 + 2 * t : ℕ) : ℤ) by simp]
      exact Int.toNat_natCast _
    omega
  have hR : (R' - 1).toNat ≤ n + t := by
    have : R' - 1 ≤ (n : ℤ) + t := by omega
    have : (R' - 1).toNat ≤ ((n : ℤ) + t).toNat := Int.toNat_le_toNat this
    rw [toNat_nat_add] at this
    exact this
  have hle : postambleBound L' R' ≤ 8 * (n + t + m + 2) + 12 := by
    unfold postambleBound
    have : (R' - L').toNat + 1 + (R' - 1).toNat + 1 ≤
        n + 1 + 2 * t + 1 + (n + t) + 1 := by omega
    omega
  have heq : 8 * (n + t + m + 2) + 12 = simPostamble (n + t + m + 2) := by
    unfold simPostamble simStepCells
    omega
  rwa [heq] at hle



theorem simTime_mono_t {t t' S : ℕ} (h : t ≤ t') :
    simTime t S ≤ simTime t' S := by
  rw [simTime_eq, simTime_eq]
  have h1 : 8 * (S + t) + 12 ≤ 8 * (S + t') + 12 := by omega
  have h2 : t * (8 * (S + t) + 12) ≤ t * (8 * (S + t') + 12) :=
    Nat.mul_le_mul_left t h1
  have h3 : t * (8 * (S + t') + 12) ≤ t' * (8 * (S + t') + 12) :=
    Nat.mul_le_mul_right _ h
  omega

theorem simPostamble_mono {W W' : ℕ} (h : W ≤ W') :
    simPostamble W ≤ simPostamble W' := by
  unfold simPostamble simStepCells
  omega

theorem runFrom_init_halted_of_runsInTime (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {t : ℕ} (h : tm.RunsInTime input t) :
    (tm.runFrom (tm.initCfg input) t).Halted := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm input t
  have hp := h p le_rfl
  have hlast : p.last = tm.runFrom (tm.initCfg input) p.time :=
    MultiTapeTM.computationPath_last_eq_runFrom p
  have htime : p.time = t := rfl
  rw [htime] at hlast
  exact hlast ▸ hp

/-- The official multi-tape computation is simulated by `toSingleTapeTM`
within the explicit polynomial budget `simBound`, against cslib's own
`ComputesInTimeAndSpace` and `OutputsWithinTime`. -/
theorem toSingleTapeTM_outputsWithinTime (tm : MultiTapeTM k Symbol State)
    {input output : List Symbol} {t s : ℕ}
    (hcomp : tm.ComputesInTimeAndSpace input output t s) :
    (toSingleTapeTM tm).OutputsWithinTime
      (simEncode (k := k) input)
      (simEncodeOutput (k := k) output)
      (simBound t input.length output.length) := by
  obtain ⟨⟨u, hu, hout⟩, htime, _hspace⟩ := hcomp
  have ht : (tm.runFrom (tm.initCfg input) t).state = none := by
    simpa [Cfg.Halted] using runFrom_init_halted_of_runsInTime tm htime
  obtain ⟨τ, hτle, hτ, hlive⟩ := exists_first_halt tm (tm.initCfg input) ht
  have hτpos : 0 < τ := first_halt_pos (t := t) tm hτ hlive
  have hcfg_t : tm.runFrom (tm.initCfg input) t =
      tm.runFrom (tm.initCfg input) τ :=
    MultiTapeTM.runFrom_eq_of_halt tm _ hτle hτ
  have houtτ : (tm.runFrom (tm.initCfg input) τ).output = output := by
    rcases le_total u t with hule | htule
    · have : tm.runFrom (tm.initCfg input) t =
          tm.runFrom (tm.initCfg input) u :=
        MultiTapeTM.runFrom_eq_of_halt tm _ hule (by simpa [Cfg.Halted] using hu)
      rw [← hcfg_t, this]
      exact hout
    · have : tm.runFrom (tm.initCfg input) u =
          tm.runFrom (tm.initCfg input) t :=
        MultiTapeTM.runFrom_eq_of_halt tm _ htule ht
      rw [← hcfg_t, ← this]
      exact hout
  set cfg0 := tm.initCfg input
  have hS0 : InSegment cfg0 0 ((input.length : ℤ) + 1) :=
    InSegment_init tm.q₀ input
  have hRep0 : RepresentsTape cfg0 0 ((input.length : ℤ) + 1)
      (BiTape.mk₁ (simEncode (k := k) input)) 0 :=
    RepresentsTape_init tm.q₀ input
  have hp0 : (SimState.start (k := k) (Symbol := Symbol) tm.q₀).phase = .collect :=
    rfl
  have hin0 : (SimState.start (k := k) (Symbol := Symbol) tm.q₀).inputSym = none :=
    rfl
  have hw0 : (SimState.start (k := k) (Symbol := Symbol) tm.q₀).workSyms =
      fun _ => none :=
    rfl
  have hqs0 : (SimState.start (k := k) (Symbol := Symbol) tm.q₀).q = cfg0.state := by
    simp [cfg0, SimState.start, initCfg_state]
  obtain ⟨tape1, L', R', s', hS1, hRep1, hLlo, hLhi, hRlo, hRhi, hrel1, _, hhaltEnd⟩ :=
    cycles_pass_runFrom_full tm τ hS0 hRep0 hp0 hin0 hw0 hqs0 hlive
  obtain ⟨hp1, hafter1⟩ := hhaltEnd hτpos hτ
  obtain ⟨tape', htape, hrel2⟩ :=
    postamble_haltTape tm hS1 hRep1 hp1 hafter1
  have hout' : tape' = BiTape.mk₁ (simEncodeOutput (k := k) output) := by
    rw [htape, houtτ]
  have hinit : (toSingleTapeTM tm).initCfg (simEncode (k := k) input) =
      ⟨some (SimState.start (k := k) (Symbol := Symbol) tm.q₀),
        BiTape.mk₁ (simEncode (k := k) input)⟩ :=
    initCfg_eq tm input
  have hrel : RelatesWithinSteps (toSingleTapeTM tm).TransitionRelation
      ((toSingleTapeTM tm).initCfg (simEncode (k := k) input))
      ((toSingleTapeTM tm).haltCfg (simEncodeOutput (k := k) output))
      (cyclesBound τ 0 ((input.length : ℤ) + 1) + postambleBound L' R') := by
    have hsum := RelatesWithinSteps.trans hrel1 hrel2
    simpa [hinit, SingleTapeTM.haltCfg, hout'] using hsum
  have hbound :
      cyclesBound τ 0 ((input.length : ℤ) + 1) + postambleBound L' R' ≤
        simBound t input.length output.length := by
    have hcy : cyclesBound τ 0 ((input.length : ℤ) + 1) ≤
        simTime τ (input.length + 1) :=
      cyclesBound_le_simTime input.length τ
    have hpost : postambleBound L' R' ≤
        simPostamble (input.length + τ + output.length + 2) :=
      postambleBound_le_of_window input.length τ output.length
        (by simpa using hLlo) hLhi hRlo (by
          have : R' ≤ (input.length : ℤ) + 1 + τ := hRhi
          simpa [Int.add_assoc] using this)
    have htime : simTime τ (input.length + 1) ≤ simTime t (input.length + 1) :=
      simTime_mono_t hτle
    have hW : input.length + τ + output.length + 2 ≤
        input.length + t + output.length + 2 := by omega
    have hpost' : simPostamble (input.length + τ + output.length + 2) ≤
        simPostamble (input.length + t + output.length + 2) :=
      simPostamble_mono hW
    unfold simBound
    omega
  exact RelatesWithinSteps.mono hbound hrel


end Env.MultiToSingle
