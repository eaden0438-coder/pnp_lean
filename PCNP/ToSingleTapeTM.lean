/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import PCNP.ToSingleTapeSim

/-!
# Multi-tape → single-tape simulator machine

Constructs `toSingleTapeTM`, a `SingleTapeTM` on the `SimCell` alphabet that
simulates a `MultiTapeTM k` by a four-pass scan cycle (collect, update-left,
update-right, home), with constant-time end-mark expansion and a postamble
that rewrites the used window into `BiTape.mk₁ (simEncodeOutput y)`.

The intended correctness statement is

```
(toSingleTapeTM tm).OutputsWithinTime
  (simEncode input) (simEncodeOutput output) (simBound t input.length output.length)
```

from `tm.ComputesInTimeAndSpace input output t s`. That theorem is added
only once the cycle and postamble simulation lemmas are proved.
-/

namespace Env.MultiToSingle

open Turing Cslib
open Cslib.Turing
open Relation
open _root_.Turing (Dir)

variable {k : ℕ} {Symbol State : Type}

/-! ### Virtual tape: a `BiTape` as a function of an integer offset -/

/-- The `n`-th entry of a `StackTape`, or `none` past its last non-blank. -/
def stackGet {Γ : Type*} (s : StackTape Γ) : ℕ → Option Γ
  | 0 => s.head
  | n + 1 => stackGet s.tail n

theorem stackGet_zero {Γ : Type*} (s : StackTape Γ) : stackGet s 0 = s.head :=
  rfl

theorem stackGet_succ {Γ : Type*} (s : StackTape Γ) (n : ℕ) :
    stackGet s (n + 1) = stackGet s.tail n :=
  rfl

theorem stackGet_cons {Γ : Type*} (x : Option Γ) (s : StackTape Γ) :
    stackGet (StackTape.cons x s) 0 = x := by
  simp [stackGet]

theorem stackGet_cons_succ {Γ : Type*} (x : Option Γ) (s : StackTape Γ) (n : ℕ) :
    stackGet (StackTape.cons x s) (n + 1) = stackGet s n := by
  simp [stackGet]

theorem head_nil {Γ : Type*} : (StackTape.nil : StackTape Γ).head = none := by
  unfold StackTape.head
  rw [StackTape.nil_toList]

theorem tail_nil {Γ : Type*} : (StackTape.nil : StackTape Γ).tail = StackTape.nil := by
  simp [StackTape.tail, StackTape.nil_toList]

theorem stackGet_nil {Γ : Type*} (n : ℕ) :
    stackGet (StackTape.nil : StackTape Γ) n = none := by
  induction n with
  | zero => exact head_nil
  | succ n ih =>
    rw [stackGet_succ, tail_nil, ih]

theorem stackGet_empty {Γ : Type*} (n : ℕ) : stackGet (∅ : StackTape Γ) n = none := by
  rw [StackTape.empty_eq_nil, stackGet_nil]

theorem mapSome_nil {Γ : Type*} :
    StackTape.mapSome ([] : List Γ) = StackTape.nil :=
  rfl

theorem mapSome_cons {Γ : Type*} (a : Γ) (t : List Γ) :
    StackTape.mapSome (a :: t) = StackTape.cons (some a) (StackTape.mapSome t) :=
  rfl

theorem stackGet_mapSome {Γ : Type*} (L : List Γ) (n : ℕ) :
    stackGet (StackTape.mapSome L) n = L[n]? := by
  induction L generalizing n with
  | nil =>
    simp [mapSome_nil, stackGet_nil]
  | cons a t ih =>
    cases n with
    | zero =>
      simp [mapSome_cons, stackGet_cons]
    | succ n =>
      simpa [mapSome_cons, stackGet_cons_succ, List.getElem?_cons_succ] using ih n

/-- Symbol at signed offset `off` from the head of `t` (`0` is the head). -/
def tapeLook {Γ : Type*} (t : BiTape Γ) (off : ℤ) : Option Γ :=
  if off = 0 then t.head
  else if 0 < off then stackGet t.right (Int.toNat (off - 1))
  else stackGet t.left (Int.toNat (-off - 1))

/-- Symbol at absolute position `z` when the head sits at `pos`. -/
def tapeAt {Γ : Type*} (t : BiTape Γ) (pos z : ℤ) : Option Γ :=
  tapeLook t (z - pos)

theorem tapeLook_zero {Γ : Type*} (t : BiTape Γ) : tapeLook t 0 = t.head := by
  simp [tapeLook]

theorem tapeLook_write_zero {Γ : Type*} (t : BiTape Γ) (a : Option Γ) :
    tapeLook (t.write a) 0 = a := by
  simp [tapeLook, BiTape.write]

theorem tapeLook_write_ne {Γ : Type*} (t : BiTape Γ) (a : Option Γ) {d : ℤ}
    (hd : d ≠ 0) : tapeLook (t.write a) d = tapeLook t d := by
  simp [tapeLook, BiTape.write, hd]

private theorem toNat_pred_succ {d : ℤ} (h : 0 < d) :
    (d - 1).toNat + 1 = d.toNat := by
  have hp : 0 ≤ d - 1 := by omega
  have h1 : (0 : ℤ) ≤ 1 := by omega
  calc
    (d - 1).toNat + 1 = ((d - 1) + 1).toNat := (Int.toNat_add hp h1).symm
    _ = d.toNat := by congr 1; ring

private theorem toNat_neg_pred {d : ℤ} (h : d ≤ -2) :
    (-d - 1).toNat = (-d - 2).toNat + 1 := by
  have h1 : 0 ≤ -d - 2 := by omega
  have h2 : (0 : ℤ) ≤ 1 := by omega
  calc
    (-d - 1).toNat = ((-d - 2) + 1).toNat := by congr 1; ring
    _ = (-d - 2).toNat + 1 := Int.toNat_add h1 h2

theorem tapeLook_moveRight {Γ : Type*} (t : BiTape Γ) (d : ℤ) :
    tapeLook t.moveRight d = tapeLook t (d + 1) := by
  unfold tapeLook BiTape.moveRight
  by_cases h0 : d = 0
  · subst h0
    simp [stackGet]
  · by_cases hp : 0 < d
    · have h1 : 0 < d + 1 := by omega
      have h1ne : d + 1 ≠ 0 := by omega
      have : ¬ d = 0 := h0
      simp only [this, hp, h1, h1ne, ↓reduceIte]
      have heq : (d + 1 - 1).toNat = (d - 1).toNat + 1 := by
        have : d + 1 - 1 = d := by ring
        rw [this, toNat_pred_succ hp]
      rw [heq, stackGet]
    · have hn : d < 0 := by omega
      by_cases hm : d = -1
      · subst hm
        simp [stackGet]
      · have hd2 : d ≤ -2 := by omega
        have hsum : d + 1 ≠ 0 := by omega
        have hnpos : ¬ 0 < d + 1 := by omega
        have : ¬ d = 0 := h0
        have : ¬ 0 < d := hp
        simp only [this, h0, hp, hsum, hnpos, ↓reduceIte]
        have heq : (-d - 1).toNat = (-(d + 1) - 1).toNat + 1 := by
          have : -(d + 1) - 1 = -d - 2 := by ring
          rw [this, toNat_neg_pred hd2]
        rw [heq, stackGet_cons_succ]

theorem tapeLook_moveLeft {Γ : Type*} (t : BiTape Γ) (d : ℤ) :
    tapeLook t.moveLeft d = tapeLook t (d - 1) := by
  unfold tapeLook BiTape.moveLeft
  by_cases h0 : d = 0
  · subst h0
    simp [stackGet]
  · by_cases hn : d < 0
    · have hne : d - 1 ≠ 0 := by omega
      have hnpos : ¬ 0 < d := by omega
      have hnpos' : ¬ 0 < d - 1 := by omega
      have : ¬ d = 0 := h0
      simp only [this, h0, hnpos, hne, hnpos', ↓reduceIte]
      have heq : (-d - 1).toNat + 1 = (-(d - 1) - 1).toNat := by
        have hd : 0 < -d := by omega
        have : -(d - 1) - 1 = -d := by ring
        rw [this, toNat_pred_succ hd]
      rw [← heq, stackGet]
    · have hp : 0 < d := by omega
      by_cases h1 : d = 1
      · subst h1
        simp [stackGet]
      · have hd2 : 2 ≤ d := by omega
        have hsum : d - 1 ≠ 0 := by omega
        have hpos' : 0 < d - 1 := by omega
        have : ¬ d = 0 := h0
        have : ¬ d < 0 := hn
        simp only [this, h0, hn, hp, hsum, hpos', ↓reduceIte]
        have hpos1 : 0 < d - 1 := hpos'
        have hnn : 0 ≤ d - 2 := by omega
        have hcast : (d - 1).toNat = (d - 2).toNat + 1 := by
          have : d - 1 = (d - 2) + 1 := by ring
          rw [this, Int.toNat_add hnn (by omega : (0 : ℤ) ≤ 1)]
          simp
        have : stackGet (StackTape.cons t.head t.right) (d - 1).toNat =
            stackGet t.right (d - 2).toNat := by
          rw [hcast, stackGet_cons_succ]
        have hrhs : (d - 1 - 1).toNat = (d - 2).toNat := by congr 1; ring
        rw [this, hrhs]

theorem tapeLook_move {Γ : Type*} (t : BiTape Γ) (dir : Dir) (d : ℤ) :
    tapeLook (t.move dir) d =
      tapeLook t (d + match dir with | .left => (-1 : ℤ) | .right => 1) := by
  cases dir with
  | left =>
    have h := tapeLook_moveLeft t d
    have : d + (-1 : ℤ) = d - 1 := by ring
    simpa [BiTape.move, this] using h
  | right =>
    simpa [BiTape.move] using tapeLook_moveRight t d

theorem tapeLook_optionMove {Γ : Type*} (t : BiTape Γ) (dir : Option Dir) (d : ℤ) :
    tapeLook (t.optionMove dir) d =
      tapeLook t (d + match dir with | none => (0 : ℤ) | some .left => -1 | some .right => 1) := by
  cases dir with
  | none => simp [BiTape.optionMove]
  | some dir =>
    cases dir <;> simp [BiTape.optionMove, tapeLook_move]

theorem tapeLook_mk₁ {Γ : Type*} (L : List Γ) (d : ℤ) :
    tapeLook (BiTape.mk₁ L) d = if 0 ≤ d then L[d.toNat]? else none := by
  cases L with
  | nil =>
    have hlook : tapeLook (BiTape.mk₁ ([] : List Γ)) d = none := by
      simp only [BiTape.mk₁, tapeLook]
      by_cases h0 : d = 0
      · subst h0; simp [BiTape.nil]
      · by_cases hp : 0 < d
        · simp [h0, hp, BiTape.nil, stackGet_nil]
        · simp [h0, hp, BiTape.nil, stackGet_nil]
    rw [hlook]
    split_ifs with h
    · simp
    · rfl
  | cons a t =>
    by_cases h0 : d = 0
    · subst h0
      simp [tapeLook, BiTape.mk₁]
    · by_cases hp : 0 < d
      · have hidx : d.toNat = (d - 1).toNat + 1 := (toNat_pred_succ hp).symm
        have hlook : tapeLook (BiTape.mk₁ (a :: t)) d =
            stackGet (StackTape.mapSome t) (d - 1).toNat := by
          simp [tapeLook, BiTape.mk₁, h0, hp]
        rw [hlook, stackGet_mapSome, hidx]
        simp [le_of_lt hp, List.getElem?_cons_succ]
      · have hlook : tapeLook (BiTape.mk₁ (a :: t)) d = none := by
          simp [tapeLook, BiTape.mk₁, h0, show ¬ 0 < d by omega, stackGet_nil]
        rw [hlook]
        split_ifs with h
        · omega
        · rfl

theorem tapeLook_mk₁_of_mem {Γ : Type*} (L : List Γ) (d : ℕ) (hd : d < L.length) :
    tapeLook (BiTape.mk₁ L) d = some L[d] := by
  rw [tapeLook_mk₁]
  have : 0 ≤ (d : ℤ) := by omega
  have ht : (d : ℤ).toNat = d := Int.toNat_natCast d
  simp [this, ht, List.getElem?_eq_getElem hd]

theorem tapeLook_mk₁_of_neg {Γ : Type*} (L : List Γ) {d : ℤ} (hd : d < 0) :
    tapeLook (BiTape.mk₁ L) d = none := by
  rw [tapeLook_mk₁]
  simp [show ¬ 0 ≤ d by omega]

theorem tapeLook_mk₁_of_ge {Γ : Type*} (L : List Γ) {d : ℤ}
    (hd : (0 ≤ d ∧ L.length ≤ d.toNat) ∨ d < 0) :
    tapeLook (BiTape.mk₁ L) d = none := by
  rw [tapeLook_mk₁]
  rcases hd with h | h
  · simp [h.1, List.getElem?_eq_none h.2]
  · simp [show ¬ 0 ≤ d by omega]

/-! ### Simulator control state -/

/-- Phases of one official step, plus the output postamble. -/
inductive SimPhase where
  | collect
  | updL
  | expandL
  | updR
  | expandR
  | home
  | postR
  | postL
  deriving DecidableEq, Repr, Inhabited, Fintype

/-- Dummy official action used before the first collect finishes. -/
def dummyAction : Action k Symbol State :=
  ⟨0, fun _ => (none, 0), none, none⟩

/-- Control state of `toSingleTapeTM`. -/
structure SimState (k : ℕ) (Symbol State : Type*) where
  phase : SimPhase
  q : Option State
  inputSym : Option Symbol
  workSyms : Fin k → Option Symbol
  action : Action k Symbol State
  pendInput : Bool
  pendWork : Fin k → Bool
  afterOrigin : Bool
  outputPlaced : Bool

def actionEquiv (k : ℕ) (Symbol State : Type*) :
    Action k Symbol State ≃
      (SignType × (Fin k → ((Option (Option Symbol)) × SignType)) ×
        Option Symbol × Option State) where
  toFun a := (a.inputTape, a.workTapes, a.output, a.state)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv := by intro a; cases a; rfl
  right_inv := by intro p; rcases p with ⟨a, b, c, d⟩; rfl

theorem Action.ext' {a b : Action k Symbol State}
    (h1 : a.inputTape = b.inputTape) (h2 : a.workTapes = b.workTapes)
    (h3 : a.output = b.output) (h4 : a.state = b.state) : a = b := by
  cases a; cases b; simp_all

instance [DecidableEq Symbol] [DecidableEq State] :
    DecidableEq (Action k Symbol State) := fun a b =>
  if h1 : a.inputTape = b.inputTape then
    if h2 : a.workTapes = b.workTapes then
      if h3 : a.output = b.output then
        if h4 : a.state = b.state then
          .isTrue (Action.ext' h1 h2 h3 h4)
        else
          .isFalse (fun h => by cases a; cases b; simp_all)
      else
        .isFalse (fun h => by cases a; cases b; simp_all)
    else
      .isFalse (fun h => by cases a; cases b; simp_all)
  else
    .isFalse (fun h => by cases a; cases b; simp_all)

instance [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] :
    Fintype (Action k Symbol State) :=
  Fintype.ofEquiv _ (actionEquiv k Symbol State).symm

def simStateEquiv (k : ℕ) (Symbol State : Type*) :
    SimState k Symbol State ≃
      (SimPhase × Option State × Option Symbol × (Fin k → Option Symbol) ×
        Action k Symbol State × Bool × (Fin k → Bool) × Bool × Bool) where
  toFun s :=
    (s.phase, s.q, s.inputSym, s.workSyms, s.action, s.pendInput, s.pendWork,
      s.afterOrigin, s.outputPlaced)
  invFun p :=
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
      p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩
  left_inv := by intro s; cases s; rfl
  right_inv := by
    intro p
    rcases p with ⟨a, b, c, d, e, f, g, h, i⟩
    rfl

instance [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] :
    Fintype (SimState k Symbol State) :=
  Fintype.ofEquiv _ (simStateEquiv k Symbol State).symm

instance : Inhabited (SimState k Symbol State) where
  default :=
    ⟨.collect, none, none, fun _ => none, dummyAction, false, fun _ => false, false, false⟩

/-- Initial control state: collect from the official start state, marks already
laid out by `simEncode`. -/
def SimState.start (q₀ : State) : SimState k Symbol State where
  phase := .collect
  q := some q₀
  inputSym := none
  workSyms := fun _ => none
  action := dummyAction
  pendInput := false
  pendWork := fun _ => false
  afterOrigin := false
  outputPlaced := false

/-- Reset collected symbols and pending flags at the start of a new cycle. -/
def SimState.resetCollect (s : SimState k Symbol State) (q : Option State) :
    SimState k Symbol State :=
  { s with
    phase := .collect
    q := q
    inputSym := none
    workSyms := fun _ => none
    pendInput := false
    pendWork := fun _ => false
    afterOrigin := false
    outputPlaced := false }

/-! ### Local cell updates -/

/-- Treat a blank `BiTape` cell as a fully unmarked `blankCell`. -/
def readCell : Option (SimCell k Symbol) → SimCell k Symbol
  | none => blankCell
  | some c => c

/-- Write `none` when the column is a complete blank, so the `StackTape`
normalisation can drop it. -/
def packCell [DecidableEq Symbol] (c : SimCell k Symbol) : Option (SimCell k Symbol) :=
  if c = blankCell then none else some c

/-- Apply official work-tape writes on the columns that currently carry a
(old) work-head mark. -/
def applyWrites (c : SimCell k Symbol) (act : Action k Symbol State) :
    SimCell k Symbol :=
  { c with
    work :=
      ⟨fun i =>
        if c.work.heads i then
          match (act.workTapes i).1 with
          | none => c.work.symbols i
          | some s => s
        else c.work.symbols i,
        c.work.heads⟩ }

/-- Record new-head marks that are already pending from the previous column. -/
def placePending (c : SimCell k Symbol) (s : SimState k Symbol State) :
    SimCell k Symbol :=
  { c with
    inputHeadNew := c.inputHeadNew || s.pendInput
    workHeadsNew := fun i => c.workHeadsNew i || s.pendWork i }

/-- True when the input head is on the official left input boundary (`z = 0`).

The official input head is a value of type `Fin (n + 2)`, moved by
`Turing.moveInputPos` in
`Cslib.Computability.Machines.Turing.MultiTape.Configuration`
(cslib `5d861be6`, `Configuration.lean` lines 119–128). That definition
adds the step in `ℤ` and clamps the result to `[0, n+1]`; the integer
form is `val_moveInputPos_eq` (same file, lines 166–168):
`(moveInputPos pos m).val = min (n+1) (max 0 (pos + m.cast))`.
`Action.apply` (line 250) and `MultiTapeTM.step` use this for every
live official step. Frontier does not replace it: it calls the same
`moveInputPos` (e.g. `FiniteConfiguration.lean` line 105). Work-tape
heads are not clamped (`Action.apply` adds `δ` in `ℤ`). The local
detectors and the stay/pending rules below follow that official clamp,
not a modified semantics. -/
def atInputLeftBound (c : SimCell k Symbol) : Bool :=
  c.inputHead && c.origin

/-- True when the input head is on the official right input boundary
(`z = input.length + 1`): the unique official head position that is a
blank and is not the origin. -/
def atInputRightBound (c : SimCell k Symbol) : Bool :=
  c.inputHead && c.input.isNone && !c.origin

/-- Place stay-marks on the current column during the left update.
An official input move that would leave `[0, n+1]` is clamped, and is
treated as a stay so the head is not lost. -/
def placeStayMarks (c : SimCell k Symbol) (act : Action k Symbol State) :
    SimCell k Symbol :=
  { c with
    inputHeadNew :=
      c.inputHeadNew ||
        (c.inputHead &&
          (decide (act.inputTape = 0) ||
            (decide (act.inputTape = .neg) && c.origin) ||
            (decide (act.inputTape = .pos) && c.input.isNone && !c.origin)))
    workHeadsNew := fun i =>
      c.workHeadsNew i || (c.work.heads i && decide ((act.workTapes i).2 = 0)) }

/-- Promote new-head marks to current marks and clear the new-mark plane. -/
def promoteMarks (c : SimCell k Symbol) : SimCell k Symbol :=
  { c with
    inputHead := c.inputHeadNew
    inputHeadNew := false
    work := ⟨c.work.symbols, c.workHeadsNew⟩
    workHeadsNew := fun _ => false }

/-- Pending left-moves (`δ = -1`) to be written on the next column to the left.
A left input move at the origin is clamped by the official machine, so it
is not propagated. -/
def pendLeftInput (c : SimCell k Symbol) (act : Action k Symbol State) : Bool :=
  c.inputHead && decide (act.inputTape = .neg) && !c.origin

def pendLeftWork (c : SimCell k Symbol) (act : Action k Symbol State) (i : Fin k) : Bool :=
  c.work.heads i && decide ((act.workTapes i).2 = .neg)

/-- Pending right-moves (`δ = +1`) to be written on the next column to the right.
A right input move on the official right blank is clamped, so it is not
propagated. -/
def pendRightInput (c : SimCell k Symbol) (act : Action k Symbol State) : Bool :=
  c.inputHead && decide (act.inputTape = .pos) && !(c.input.isNone && !c.origin)

def pendRightWork (c : SimCell k Symbol) (act : Action k Symbol State) (i : Fin k) : Bool :=
  c.work.heads i && decide ((act.workTapes i).2 = .pos)

def anyTrue (p : Fin k → Bool) : Bool :=
  (List.finRange k).any p

def anyPend (p : Fin k → Bool) (b : Bool) : Bool :=
  b || anyTrue p

/-- The right-update pass must extend the window when a pending official
right-move remains, or when an official output symbol still has no cell.
`InSegment` allows `output.length = R + 1`, so the next output may land
at `R + 1` even if no head is pending rightward. Without this second
disjunct the simulator would drop that symbol, which official
`Action.apply` appends (`Configuration.lean` line 255:
`output := cfg.output ++ action.output.toList`). -/
def needExpandR (c : SimCell k Symbol) (s : SimState k Symbol State)
    (after placed : Bool) : Bool :=
  anyPend (fun i => pendRightWork c s.action i) (pendRightInput c s.action) ||
    (after && !placed && s.action.output.isSome)

/-- Write the official output symbol onto a cell, leaving other fields alone. -/
def writeOutput (c : SimCell k Symbol) (a : Symbol) : SimCell k Symbol :=
  { c with output := some a }

/-- During `updR` / `expandR`, write the official output symbol on the first
cell at or after the origin whose output field is still empty. -/
def updRWrite (c : SimCell k Symbol) (s : SimState k Symbol State)
    (after : Bool) : SimCell k Symbol × Bool :=
  if after && !s.outputPlaced then
    match s.action.output, c.output with
    | some a, none => (writeOutput c a, true)
    | _, _ => (c, s.outputPlaced)
  else
    (c, s.outputPlaced)

/-- A postamble payload: keep only the output symbol, or a complete blank. -/
def cleanOutput (c : SimCell k Symbol) : SimCell k Symbol :=
  match c.output with
  | none => blankCell
  | some a => outputCell a

/-- Same as `cleanOutput`, but retains the origin mark so the postamble
home pass can find position `0`. The origin is stripped on the halt step. -/
def cleanOutputKeepOrigin (c : SimCell k Symbol) : SimCell k Symbol :=
  { cleanOutput c with origin := c.origin }

/-- Collect the official symbols under any head marks on this column. -/
def collectOn (s : SimState k Symbol State) (c : SimCell k Symbol) :
    SimState k Symbol State :=
  { s with
    inputSym := if c.inputHead then c.input else s.inputSym
    workSyms := fun i => if c.work.heads i then c.work.symbols i else s.workSyms i }

/-! ### Transition function -/

variable [DecidableEq Symbol]

/-- One simulator step: write and optional move, plus the next control state
(or `none` to halt). -/
noncomputable def simTr (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol)) :
    SingleTapeTM.Stmt (SimCell k Symbol) × Option (SimState k Symbol State) :=
  let c := readCell cell
  match s.phase with
  | .collect =>
    let s' := collectOn s c
    if c.rightMark then
      match s'.q with
      | none =>
          -- Official machine already halted: go home to the left mark
          -- and start the postamble. (This branch is unused on the first
          -- cell of a well-formed run; it is kept so the function is total.)
          (⟨packCell c, some .left⟩, some { s' with phase := .home })
      | some q =>
          -- Stay on the right mark so the leftward update pass
          -- still visits column `R` (writes and stay/left marks).
          let act := tm.tr q s'.inputSym s'.workSyms
          (⟨packCell c, none⟩,
            some { s' with
              phase := .updL
              action := act
              pendInput := false
              pendWork := fun _ => false
              afterOrigin := false
              outputPlaced := false })
    else
      (⟨packCell c, some .right⟩, some { s' with phase := .collect })
  | .updL =>
    let c1 := placeStayMarks (placePending (applyWrites c s.action) s) s.action
    let pendI := pendLeftInput c s.action
    let pendW := fun i => pendLeftWork c s.action i
    if c.leftMark then
      if anyPend pendW pendI then
        -- Drop the left mark here; the new cell to the left will carry it.
        let c2 := { c1 with leftMark := false }
        (⟨packCell c2, some .left⟩,
          some { s with
            phase := .expandL
            pendInput := pendI
            pendWork := pendW })
      else
        (⟨packCell c1, none⟩,
          some { s with
            phase := .updR
            pendInput := false
            pendWork := fun _ => false
            afterOrigin := false
            outputPlaced := false })
    else
      (⟨packCell c1, some .left⟩,
        some { s with
          phase := .updL
          pendInput := pendI
          pendWork := pendW })
  | .expandL =>
    let cNew : SimCell k Symbol :=
      { blankCell (k := k) (Symbol := Symbol) with
        leftMark := true
        inputHeadNew := s.pendInput
        workHeadsNew := s.pendWork }
    (⟨packCell cNew, none⟩,
      some { s with
        phase := .updR
        pendInput := false
        pendWork := fun _ => false
        afterOrigin := false
        outputPlaced := false })
  | .updR =>
    let c1 := placePending c s
    let c2 := promoteMarks c1
    let after := s.afterOrigin || c.origin
    let (c3, placed) := updRWrite c2 s after
    let pendI := pendRightInput c s.action
    let pendW := fun i => pendRightWork c s.action i
    -- `pendRight` inspects *old* head marks, which `promoteMarks` has already
    -- replaced on `c2`. Use the pre-promotion cell `c` for that test, as above.
    if c.rightMark then
      if needExpandR c s after placed then
        let c4 := { c3 with rightMark := false }
        (⟨packCell c4, some .right⟩,
          some { s with
            phase := .expandR
            pendInput := pendI
            pendWork := pendW
            afterOrigin := after
            outputPlaced := placed })
      else
        (⟨packCell c3, some .left⟩,
          some { s with
            phase := .home
            pendInput := false
            pendWork := fun _ => false
            afterOrigin := after
            outputPlaced := placed })
    else
      (⟨packCell c3, some .right⟩,
        some { s with
          phase := .updR
          pendInput := pendI
          pendWork := pendW
          afterOrigin := after
          outputPlaced := placed })
  | .expandR =>
    let cNew : SimCell k Symbol :=
      { blankCell (k := k) (Symbol := Symbol) with
        rightMark := true
        inputHeadNew := s.pendInput
        workHeadsNew := s.pendWork }
    let cNew' := promoteMarks cNew
    -- Same output rule as `updR`: if the next official symbol belongs at
    -- `R+1`, write it here. Head-only expansion leaves this branch inert.
    let (cNew'', placed) := updRWrite cNew' s s.afterOrigin
    (⟨packCell cNew'', some .left⟩,
      some { s with
        phase := .home
        pendInput := false
        pendWork := fun _ => false
        outputPlaced := placed })
  | .home =>
    if c.leftMark then
      match s.action.state with
      | none =>
          -- The official machine has halted: start the postamble here.
          (⟨packCell c, none⟩,
            some { s with
              phase := .postR
              afterOrigin := false
              outputPlaced := false })
      | some _ =>
          (⟨packCell c, none⟩, some (s.resetCollect s.action.state))
    else
      (⟨packCell c, some .left⟩, some { s with phase := .home })
  | .postR =>
    -- Turn only on the right mark. Mid-window `packCell` holes are blanks
    -- (`readCell none = blankCell`) and must be walked through; they are not
    -- the end of the official window.
    let after := s.afterOrigin || c.origin
    let c' : SimCell k Symbol :=
      if after then cleanOutputKeepOrigin c else blankCell
    if c.rightMark then
      (⟨packCell c', some .left⟩,
        some { s with phase := .postL, afterOrigin := after })
    else
      (⟨packCell c', some .right⟩,
        some { s with phase := .postR, afterOrigin := after })
  | .postL =>
    -- Mid-window holes (`cell = none`) are packed blanks, not an overshoot.
    -- Keep walking left until the residual origin mark, then halt.
    if c.origin then
      (⟨packCell (cleanOutput c), none⟩, none)
    else
      (⟨packCell (cleanOutput c), some .left⟩,
        some { s with phase := .postL })

/-- The single-tape machine that simulates `tm`. -/
noncomputable def toSingleTapeTM
    [Fintype Symbol] [DecidableEq State] [Fintype State]
    (tm : MultiTapeTM k Symbol State) :
    SingleTapeTM (SimCell k Symbol) where
  State := SimState k Symbol State
  stateFintype := inferInstance
  q₀ := SimState.start tm.q₀
  tr := fun s cell => simTr tm s cell

/-! ### Initial tape agrees with `simEncode` -/

omit [DecidableEq Symbol] in
theorem tapeLook_simEncode (w : List Symbol) (d : ℤ) :
    tapeLook (BiTape.mk₁ (simEncode (k := k) w)) d =
      if 0 ≤ d ∧ d.toNat < w.length + 2 then
        some (initialCell (k := k) w d.toNat)
      else
        none := by
  rw [tapeLook_mk₁]
  by_cases h0 : 0 ≤ d
  · by_cases hlt : d.toNat < w.length + 2
    · have hlen : d.toNat < (simEncode (k := k) w).length := by
        simpa [length_simEncode] using hlt
      simp [h0, hlt, List.getElem?_eq_getElem hlen, simEncode_get (k := k) w d.toNat hlt]
    · have hlen : (simEncode (k := k) w).length ≤ d.toNat := by
        simp [length_simEncode]; omega
      simp [h0, hlt, List.getElem?_eq_none hlen]
  · simp [h0]

omit [DecidableEq Symbol] in
theorem tapeLook_simEncode_start (w : List Symbol) {z : ℕ} (hz : z < w.length + 2) :
    tapeLook (BiTape.mk₁ (simEncode (k := k) w)) z = some (initialCell (k := k) w z) := by
  have h := tapeLook_simEncode (k := k) w z
  have : 0 ≤ (z : ℤ) := by omega
  have : (z : ℤ).toNat = z := Int.toNat_natCast z
  simp [h, this, hz]

variable [Inhabited Symbol] [Fintype Symbol] [DecidableEq State] [Fintype State]

omit [Inhabited Symbol] in
theorem toSingleTapeTM_q₀ (tm : MultiTapeTM k Symbol State) :
    (toSingleTapeTM tm).q₀ = SimState.start tm.q₀ :=
  rfl

omit [Inhabited Symbol] in
theorem toSingleTapeTM_init_head (tm : MultiTapeTM k Symbol State) (input : List Symbol) :
    ((toSingleTapeTM tm).initCfg (simEncode (k := k) input)).state =
      some (SimState.start (k := k) (Symbol := Symbol) tm.q₀) :=
  rfl

omit [Inhabited Symbol] in
theorem toSingleTapeTM_init_tape (tm : MultiTapeTM k Symbol State) (input : List Symbol) :
    ((toSingleTapeTM tm).initCfg (simEncode (k := k) input)).BiTape =
      BiTape.mk₁ (simEncode (k := k) input) :=
  rfl


/-! ### Unfolding the first simulator steps -/

omit [Inhabited Symbol] in
theorem toSingleTapeTM_tr (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (cell : Option (SimCell k Symbol)) :
    (toSingleTapeTM tm).tr s cell = simTr tm s cell :=
  rfl

omit [Inhabited Symbol] in
/-- One collect step on a cell that is not the right end-mark: recorded
head symbols are updated and the simulator head moves right. -/
theorem simTr_collect_not_right (tm : MultiTapeTM k Symbol State)
    (s : SimState k Symbol State) (c : SimCell k Symbol)
    (hr : c.rightMark = false) :
    simTr tm { s with phase := .collect } (some c) =
      (⟨packCell c, some Dir.right⟩,
        some { collectOn { s with phase := .collect } c with phase := .collect }) := by
  unfold simTr readCell
  simp [hr]

theorem initialCell_zero_not_right (w : List Symbol) :
    (initialCell (k := k) w 0).rightMark = false := by
  simp [initialCell]

omit [Inhabited Symbol] in
theorem initCfg_head_initialCell (tm : MultiTapeTM k Symbol State)
    (input : List Symbol) :
    ((toSingleTapeTM tm).initCfg (simEncode (k := k) input)).BiTape.head =
      some (initialCell (k := k) input 0) := by
  have h : tapeLook (BiTape.mk₁ (simEncode (k := k) input)) (0 : ℤ) =
      some (initialCell (k := k) input 0) :=
    tapeLook_simEncode_start (k := k) input (z := 0) (by omega)
  rw [← tapeLook_zero, toSingleTapeTM_init_tape, h]

omit [Inhabited Symbol] in
theorem step_apply_simTr (tm : MultiTapeTM k Symbol State)
    (q : SimState k Symbol State) (tape : BiTape (SimCell k Symbol)) :
    (toSingleTapeTM tm).step ⟨some q, tape⟩ =
      some ⟨(simTr tm q tape.head).2,
        (tape.write (simTr tm q tape.head).1.symbol).optionMove
          (simTr tm q tape.head).1.movement⟩ := by
  simp [SingleTapeTM.step, toSingleTapeTM_tr]

omit [Inhabited Symbol] in
theorem initCfg_eq (tm : MultiTapeTM k Symbol State) (input : List Symbol) :
    (toSingleTapeTM tm).initCfg (simEncode (k := k) input) =
      ⟨some (SimState.start (k := k) (Symbol := Symbol) tm.q₀),
        BiTape.mk₁ (simEncode (k := k) input)⟩ := by
  simp [SingleTapeTM.initCfg, toSingleTapeTM_q₀]

end Env.MultiToSingle
