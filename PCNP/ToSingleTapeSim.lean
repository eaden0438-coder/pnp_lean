/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import PCNP.ToSingleTape

/-!
# Single-tape alphabet and I/O layout for the multi-tape simulator

A `SingleTapeTM` starts on `BiTape.mk₁` of a list in its own alphabet, so
the official input `List Symbol` is laid out as a list of `SimCell`s. The
same alphabet carries work-tape columns, an output track, head marks, and
end / origin marks used by the scan cycle.

## Proved in this file

* `SimCell` and the initial layout `simEncode`, with length, recovery and
  injectivity lemmas. The left cell is the work-tape origin and carries
  every work-head mark; the input head starts at index `1`; end marks sit
  at the two ends of the encoded input.
* `simEncodeOutput` / `simDecode` for the postamble tape.

The machine `toSingleTapeTM` and its `OutputsWithinTime` bound live in
`PCNP/ToSingleTapeTM.lean`.
-/

namespace Env.MultiToSingle

variable {k : ℕ} {Symbol : Type*}

/-- One column of the simulator tape. -/
structure SimCell (k : ℕ) (Symbol : Type*) where
  input : Option Symbol
  work : TrackCell k Symbol
  output : Option Symbol
  inputHead : Bool
  inputHeadNew : Bool
  leftMark : Bool
  rightMark : Bool
  origin : Bool
  workHeadsNew : Fin k → Bool
  deriving DecidableEq, Repr, Inhabited

def simCellEquiv (k : ℕ) (Symbol : Type*) :
    SimCell k Symbol ≃
      (Option Symbol × TrackCell k Symbol × Option Symbol ×
        Bool × Bool × Bool × Bool × Bool × (Fin k → Bool)) where
  toFun c :=
    (c.input, c.work, c.output, c.inputHead, c.inputHeadNew, c.leftMark,
      c.rightMark, c.origin, c.workHeadsNew)
  invFun p :=
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
      p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩
  left_inv := by intro c; cases c; rfl
  right_inv := by intro p; rcases p with ⟨i, w, o, a, b, c, d, e, f⟩; rfl

instance [Fintype Symbol] [DecidableEq Symbol] : Fintype (SimCell k Symbol) :=
  Fintype.ofEquiv _ (simCellEquiv k Symbol).symm

/-- A completely blank column: no symbols and no marks. -/
def blankCell : SimCell k Symbol :=
  ⟨none, ⟨fun _ => none, fun _ => false⟩, none, false, false, false, false, false,
    fun _ => false⟩

/-- A postamble payload cell: only the official output symbol is set. -/
def outputCell (a : Symbol) : SimCell k Symbol :=
  ⟨none, ⟨fun _ => none, fun _ => false⟩, some a, false, false, false, false, false,
    fun _ => false⟩

/-- The column of the initial layout at index `z` of an official input `w`. -/
def initialCell (w : List Symbol) (z : ℕ) : SimCell k Symbol where
  input := if h : 1 ≤ z ∧ z - 1 < w.length then some (w[z - 1]'(h.2)) else none
  work := ⟨fun _ => none, fun _ => decide (z = 0)⟩
  output := none
  inputHead := decide (z = 1)
  inputHeadNew := false
  leftMark := decide (z = 0)
  rightMark := decide (z = w.length + 1)
  origin := decide (z = 0)
  workHeadsNew := fun _ => false

/-- Layout of an official input word, of length `|w| + 2`: a left blank
(the work-tape origin, every work-head mark, the left and origin marks),
the symbols, and a right blank (the right mark). The input head starts at
index `1`, matching `Cfg.init`. -/
def simEncode (w : List Symbol) : List (SimCell k Symbol) :=
  (List.range (w.length + 2)).map (initialCell (k := k) w)

/-- Recover the official output word from a postamble tape. -/
def simDecode (cs : List (SimCell k Symbol)) : List Symbol :=
  cs.filterMap fun c => c.output

theorem length_simEncode (w : List Symbol) :
    (simEncode (k := k) w).length = w.length + 2 := by
  simp [simEncode]

theorem simEncode_get (w : List Symbol) (i : ℕ) (hi : i < w.length + 2) :
    (simEncode (k := k) w)[i]'(by rw [length_simEncode]; omega) =
      initialCell (k := k) w i := by
  simp [simEncode, List.getElem_range]

theorem simEncode_zero (w : List Symbol) :
    (simEncode (k := k) w)[0]'(by rw [length_simEncode]; omega) =
      initialCell (k := k) w 0 :=
  simEncode_get w 0 (by omega)

theorem simEncode_last (w : List Symbol) :
    (simEncode (k := k) w)[w.length + 1]'(by rw [length_simEncode]; omega) =
      initialCell (k := k) w (w.length + 1) :=
  simEncode_get w (w.length + 1) (by omega)

theorem initialCell_input_symbol (w : List Symbol) (i : ℕ) (hi : i < w.length) :
    (initialCell (k := k) w (i + 1)).input = some w[i] := by
  simp [initialCell, hi]

theorem simEncode_input (w : List Symbol) (i : ℕ) (hi : i < w.length) :
    ((simEncode (k := k) w)[i + 1]'(by rw [length_simEncode]; omega)).input =
      some w[i] := by
  rw [simEncode_get w (i + 1) (by omega), initialCell_input_symbol w i hi]

@[simp] theorem outputCell_output (a : Symbol) :
    (outputCell (k := k) a).output = some a :=
  rfl

@[simp] theorem blankCell_output :
    (blankCell (k := k) (Symbol := Symbol)).output = none :=
  rfl

theorem simDecode_map_outputCell (y : List Symbol) :
    simDecode (y.map (outputCell (k := k))) = y := by
  unfold simDecode
  induction y with
  | nil => simp
  | cons a y ih => simp [outputCell, ih]

theorem simDecode_nil : simDecode (k := k) (Symbol := Symbol) [] = [] :=
  rfl

theorem simEncode_injective :
    Function.Injective (simEncode (k := k) (Symbol := Symbol)) := by
  intro w w' h
  have hlen : w.length = w'.length := by
    have := congrArg List.length h
    simpa [length_simEncode] using this
  refine List.ext_getElem hlen fun i hi hi' => ?_
  have hcell :
      (simEncode (k := k) w)[i + 1]'(by rw [length_simEncode]; omega) =
        (simEncode (k := k) w')[i + 1]'(by rw [length_simEncode]; omega) :=
    List.getElem_of_eq h (w := by rw [length_simEncode]; omega)
  have hw := simEncode_input (k := k) w i hi
  have hw' := simEncode_input (k := k) w' i hi'
  have : (some w[i] : Option Symbol) = some w'[i] := by
    rw [← hw, ← hw', hcell]
  injection this

/-- The intended postamble tape, for use with `haltCfg` / `Outputs`. -/
def simEncodeOutput (y : List Symbol) : List (SimCell k Symbol) :=
  y.map outputCell

theorem simDecode_simEncodeOutput (y : List Symbol) :
    simDecode (simEncodeOutput (k := k) y) = y :=
  simDecode_map_outputCell y

theorem length_simEncodeOutput (y : List Symbol) :
    (simEncodeOutput (k := k) y).length = y.length := by
  simp [simEncodeOutput]


theorem initialCell_zero_marks (w : List Symbol) (i : Fin k) :
    (initialCell (k := k) w 0).leftMark = true ∧
    (initialCell (k := k) w 0).origin = true ∧
    (initialCell (k := k) w 0).rightMark = false ∧
    (initialCell (k := k) w 0).inputHead = false ∧
    (initialCell (k := k) w 0).work.heads i = true ∧
    (initialCell (k := k) w 0).input = none := by
  simp [initialCell]

theorem initialCell_one_inputHead (w : List Symbol) :
    (initialCell (k := k) w 1).inputHead = true ∧
    (initialCell (k := k) w 1).leftMark = false ∧
    (initialCell (k := k) w 1).origin = false ∧
    (initialCell (k := k) w 1).rightMark = decide (w.length = 0) := by
  cases w <;> simp [initialCell]

theorem initialCell_rightMark (w : List Symbol) :
    (initialCell (k := k) w (w.length + 1)).rightMark = true ∧
    (initialCell (k := k) w (w.length + 1)).leftMark = false ∧
    (initialCell (k := k) w (w.length + 1)).origin = false ∧
    (initialCell (k := k) w (w.length + 1)).inputHead = decide (w.length = 0) ∧
    (initialCell (k := k) w (w.length + 1)).input = none := by
  cases w <;> simp [initialCell]

theorem initialCell_input_none_boundary (w : List Symbol) {z : ℕ}
    (h : z = 0 ∨ z = w.length + 1) :
    (initialCell (k := k) w z).input = none := by
  rcases h with rfl | rfl <;> simp [initialCell]

end Env.MultiToSingle
