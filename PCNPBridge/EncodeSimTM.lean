/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNP.CslibTMPost
import PCNP.Encoding
import PCNP.ToSingleTapeTM

/-!
# Official Cook machine: encode `simEncode (encWord w)`, simulate, check output

A frontier Boolean decider on `encWord`, realized by `toSingleTapeTM`, is
turned into a Cook machine over the original alphabet `σ` by a
three-phase construction:

1. a shuttle preamble writes `simEncode (encWord σ w)` to the right of
   the input, then erases the original symbols;
2. a lift of `fromCslibHaltTM (toSingleTapeTM tm)` simulates that
   single-tape machine (and, on cslib halt, enters a check state
   instead of accepting);
3. a one-step postamble accepts iff the parked output cell has
   `output = some true`.

This file defines the alphabet, the finite bit-table, the machine, and
the layout lemmas for the cells it writes. Correctness of the three
phases, the polynomial time bound, and membership transfer are not
claimed here.
-/

namespace Env

open Cslib.Encoding
open MultiToSingle

variable {σ : Type} [Fintype σ]

theorem encWordWidth_pos (σ : Type) [Fintype σ] : 0 < encWordWidth σ :=
  Nat.succ_pos _

/-- The official delimited code of one input symbol. -/
noncomputable def symbolCode (σ : Type) [Fintype σ] (a : σ) : List Bool :=
  delimit (encFintype σ a)

theorem length_symbolCode (a : σ) :
    (symbolCode σ a).length = encWordWidth σ := by
  simp [symbolCode, encWordWidth, length_delimit, length_encFintype]

/-- The `i`-th bit of `symbolCode σ a`. -/
noncomputable def symbolCodeBit (a : σ) (i : Fin (encWordWidth σ)) : Bool :=
  (symbolCode σ a)[i.val]'(by rw [length_symbolCode]; exact i.isLt)

/-- Concatenating per-symbol codes recovers `encWord`. -/
theorem encWord_eq_flatMap_symbolCode {σ : Type} [Fintype σ] (w : List σ) :
    (encWord σ : List σ → List Bool) w = w.flatMap (symbolCode σ) :=
  rfl

/-! ### Simulator cells written by the preamble -/

theorem TrackCell.ext {k : ℕ} {Symbol : Type*} {c₁ c₂ : TrackCell k Symbol}
    (hs : c₁.symbols = c₂.symbols) (hh : c₁.heads = c₂.heads) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

theorem SimCell.ext {k : ℕ} {Symbol : Type*} {c₁ c₂ : SimCell k Symbol}
    (h1 : c₁.input = c₂.input) (h2 : c₁.work = c₂.work)
    (h3 : c₁.output = c₂.output) (h4 : c₁.inputHead = c₂.inputHead)
    (h5 : c₁.inputHeadNew = c₂.inputHeadNew) (h6 : c₁.leftMark = c₂.leftMark)
    (h7 : c₁.rightMark = c₂.rightMark) (h8 : c₁.origin = c₂.origin)
    (h9 : c₁.workHeadsNew = c₂.workHeadsNew) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

def originCell (k : ℕ) : SimCell k Bool :=
  { input := none
    work := ⟨fun _ => none, fun _ => true⟩
    output := none
    inputHead := false
    inputHeadNew := false
    leftMark := true
    rightMark := false
    origin := true
    workHeadsNew := fun _ => false }

/-- Right-end column. `isHead` is true only for the empty word, where this
column is also index `1` and therefore carries the input head. -/
def rightCell (k : ℕ) (isHead : Bool) : SimCell k Bool :=
  { input := none
    work := ⟨fun _ => none, fun _ => false⟩
    output := none
    inputHead := isHead
    inputHeadNew := false
    leftMark := false
    rightMark := true
    origin := false
    workHeadsNew := fun _ => false }

def bitCell (k : ℕ) (b : Bool) (isHead : Bool) : SimCell k Bool :=
  { input := some b
    work := ⟨fun _ => none, fun _ => false⟩
    output := none
    inputHead := isHead
    inputHeadNew := false
    leftMark := false
    rightMark := false
    origin := false
    workHeadsNew := fun _ => false }

theorem originCell_eq_initialCell_zero (k : ℕ) (w : List Bool) :
    originCell k = initialCell (k := k) w 0 := by
  apply SimCell.ext
  · simp [originCell, initialCell]
  · refine TrackCell.ext ?_ ?_
    · simp [originCell, initialCell]
    · funext _; simp [originCell, initialCell]
  · simp [originCell, initialCell]
  · simp [originCell, initialCell]
  · simp [originCell, initialCell]
  · simp [originCell, initialCell]
  · simp [originCell, initialCell]
  · simp [originCell, initialCell]
  · simp [originCell, initialCell]

theorem rightCell_eq_initialCell_last (k : ℕ) (w : List Bool) :
    rightCell k (decide (w.length = 0)) =
      initialCell (k := k) w (w.length + 1) := by
  apply SimCell.ext
  · simp [rightCell, initialCell]
  · refine TrackCell.ext ?_ ?_
    · simp [rightCell, initialCell]
    · funext _; simp [rightCell, initialCell]
  · simp [rightCell, initialCell]
  · simp [rightCell, initialCell]
  · simp [rightCell, initialCell]
  · simp [rightCell, initialCell]
  · simp [rightCell, initialCell]
  · simp [rightCell, initialCell]
  · simp [rightCell, initialCell]

theorem bitCell_eq_initialCell (k : ℕ) (w : List Bool) (i : ℕ)
    (hi : i < w.length) :
    bitCell k w[i] (decide (i = 0)) = initialCell (k := k) w (i + 1) := by
  apply SimCell.ext
  · simp [bitCell, initialCell, hi]
  · refine TrackCell.ext ?_ ?_
    · simp [bitCell, initialCell]
    · funext _; simp [bitCell, initialCell]
  · simp [bitCell, initialCell]
  · simp [bitCell, initialCell]
  · simp [bitCell, initialCell]
  · simp [bitCell, initialCell]
  · simp only [bitCell, initialCell, add_left_inj]
    exact (decide_eq_false (ne_of_lt hi)).symm
  · simp [bitCell, initialCell]
  · simp [bitCell, initialCell]

/-! ### Alphabet and control states -/

/-- Tape symbols: original input, or an `Option`-cell of the official
single-tape simulator (`none` is the Cook blank). -/
inductive EncodeSimΓ (σ : Type) (k : ℕ) where
  | orig : σ → EncodeSimΓ σ k
  | cell : Option (SimCell k Bool) → EncodeSimΓ σ k
  deriving DecidableEq, Inhabited, Repr

def EncodeSimΓ.equiv (k : ℕ) :
    EncodeSimΓ σ k ≃ σ ⊕ Option (SimCell k Bool) where
  toFun
    | .orig a => .inl a
    | .cell c => .inr c
  invFun
    | .inl a => .orig a
    | .inr c => .cell c
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; rcases x with _ | _ <;> rfl

instance {k : ℕ} : Fintype (EncodeSimΓ σ k) :=
  Fintype.ofEquiv _ (EncodeSimΓ.equiv (σ := σ) k).symm

/-- Preamble and postamble control states. `first` is true until the first
output bit has been written, so the empty-word right cell can still carry
the input head. -/
inductive PreState (σ : Type) [Fintype σ] where
  | findEnd
  | afterOrigin
  | seekLeft (first : Bool)
  | inspect (first : Bool)
  | toEnd (a : σ) (first : Bool)
  | writeBit (a : σ) (i : Fin (encWordWidth σ)) (first : Bool)
  | toOrigin
  | writeRightSeek (first : Bool)
  | backToOrigin
  | check
  | accept
  | reject
  deriving DecidableEq, Fintype

noncomputable instance {k : ℕ} {S : Type} [DecidableEq S] :
    DecidableEq (SimState k Bool S) :=
  Classical.decEq _

/-- Combined control: preamble/postamble, or a lifted `fromCslibHalt` state. -/
inductive EncodeSimState (σ : Type) [Fintype σ] (k : ℕ) (S : Type) where
  | pre : PreState σ → EncodeSimState σ k S
  | sim : FromQH (SimState k Bool S) → EncodeSimState σ k S

def EncodeSimState.equiv (k : ℕ) (S : Type) :
    EncodeSimState σ k S ≃ PreState σ ⊕ FromQH (SimState k Bool S) where
  toFun
    | .pre q => .inl q
    | .sim q => .inr q
  invFun
    | .inl q => .pre q
    | .inr q => .sim q
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; rcases x with _ | _ <;> rfl

noncomputable instance {k : ℕ} {S : Type} [DecidableEq S] :
    DecidableEq (EncodeSimState σ k S) :=
  Classical.decEq _

instance {k : ℕ} {S : Type} [Fintype S] [DecidableEq S] :
    Fintype (EncodeSimState σ k S) :=
  Fintype.ofEquiv _ (EncodeSimState.equiv (σ := σ) k S).symm

/-! ### Transition and the official machine -/

def isOriginCell {k : ℕ} : EncodeSimΓ σ k → Bool
  | .cell (some c) => c.origin
  | _ => false

def isTrueOutputCell {k : ℕ} : EncodeSimΓ σ k → Bool
  | .cell (some c) => decide (c.output = some true)
  | _ => false

variable [DecidableEq σ]
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- Apply one `fromCslibHalt` step, sending a cslib halt to the output check. -/
noncomputable def stepSim (tm : Turing.MultiTapeTM k Bool S)
    (q : FromQH (SimState k Bool S)) (c : Option (SimCell k Bool)) :
    EncodeSimState σ k S × EncodeSimΓ σ k × Dir :=
  let nxt := fromCslibHaltδ (toSingleTapeTM tm) q c
  match nxt.1 with
  | .accept => (.pre .check, .cell nxt.2.1, nxt.2.2)
  | .reject => (.pre .check, .cell nxt.2.1, nxt.2.2)
  | q' => (.sim q', .cell nxt.2.1, nxt.2.2)

/-- Transition of the three-phase encode / simulate / check machine. -/
noncomputable def encodeSimDelta (tm : Turing.MultiTapeTM k Bool S) :
    EncodeSimState σ k S → EncodeSimΓ σ k →
      EncodeSimState σ k S × EncodeSimΓ σ k × Dir
  | .pre .findEnd, s@(.orig _) => (.pre .findEnd, s, .right)
  | .pre .findEnd, _ =>
      (.pre .afterOrigin, .cell (some (originCell k)), .right)
  | .pre .afterOrigin, s => (.pre (.seekLeft true), s, .left)
  | .pre (.seekLeft first), s@(.orig _) => (.pre (.seekLeft first), s, .left)
  | .pre (.seekLeft first), s =>
      if isOriginCell s then (.pre (.seekLeft first), s, .left)
      else (.pre (.inspect first), s, .right)
  | .pre (.inspect first), .orig a =>
      (.pre (.toEnd a first), .cell none, .right)
  | .pre (.inspect first), s =>
      if isOriginCell s then (.pre (.writeRightSeek first), s, .right)
      else (.pre .reject, s, .right)
  | .pre (.toEnd a first), .cell none =>
      let i0 : Fin (encWordWidth σ) := ⟨0, encWordWidth_pos σ⟩
      let written : EncodeSimΓ σ k :=
        .cell (some (bitCell k (symbolCodeBit a i0) first))
      if h : 1 < encWordWidth σ then
        (.pre (.writeBit a ⟨1, h⟩ false), written, .right)
      else
        (.pre .toOrigin, written, .left)
  | .pre (.toEnd a first), s => (.pre (.toEnd a first), s, .right)
  | .pre (.writeBit a i first), _ =>
      let written : EncodeSimΓ σ k :=
        .cell (some (bitCell k (symbolCodeBit a i) first))
      if h : i.val + 1 < encWordWidth σ then
        (.pre (.writeBit a ⟨i.val + 1, h⟩ false), written, .right)
      else
        (.pre .toOrigin, written, .left)
  | .pre .toOrigin, s =>
      if isOriginCell s then (.pre (.seekLeft false), s, .left)
      else (.pre .toOrigin, s, .left)
  | .pre (.writeRightSeek first), .cell none =>
      (.pre .backToOrigin, .cell (some (rightCell k first)), .right)
  | .pre (.writeRightSeek first), s =>
      (.pre (.writeRightSeek first), s, .right)
  | .pre .backToOrigin, .cell (some c) =>
      if c.origin then
        stepSim (σ := σ) tm (.work (SimState.start (k := k) (Symbol := Bool) tm.q₀))
          (some c)
      else
        (.pre .backToOrigin, .cell (some c), .left)
  | .pre .backToOrigin, s => (.pre .backToOrigin, s, .left)
  | .pre .check, s =>
      if isTrueOutputCell s then (.pre .accept, s, .right)
      else (.pre .reject, s, .right)
  | .pre .accept, s => (.pre .accept, s, .right)
  | .pre .reject, s => (.pre .reject, s, .right)
  | .sim q, .cell c => stepSim (σ := σ) tm q c
  | .sim _, s => (.pre .reject, s, .right)

/-- Official Cook machine over `σ` that encodes, simulates `tm`, and
checks the parked output bit. -/
noncomputable def encodeSimTM (tm : Turing.MultiTapeTM k Bool S) :
    TuringMachine σ where
  Γ := EncodeSimΓ σ k
  Q := EncodeSimState σ k S
  embed :=
    { toFun := EncodeSimΓ.orig
      inj' := by
        intro a b h
        cases h
        rfl }
  blank := .cell none
  blank_not_input := by
    intro s h
    cases h
  q0 := .pre .findEnd
  qaccept := .pre .accept
  qreject := .pre .reject
  accept_ne_reject := by intro h; cases h
  δ := encodeSimDelta tm

@[simp] theorem encodeSimTM_q0 (tm : Turing.MultiTapeTM k Bool S) :
    (encodeSimTM (σ := σ) tm).q0 = .pre .findEnd :=
  rfl

@[simp] theorem encodeSimTM_qaccept (tm : Turing.MultiTapeTM k Bool S) :
    (encodeSimTM (σ := σ) tm).qaccept = .pre .accept :=
  rfl

@[simp] theorem encodeSimTM_qreject (tm : Turing.MultiTapeTM k Bool S) :
    (encodeSimTM (σ := σ) tm).qreject = .pre .reject :=
  rfl

@[simp] theorem encodeSimTM_blank (tm : Turing.MultiTapeTM k Bool S) :
    (encodeSimTM (σ := σ) tm).blank = .cell none :=
  rfl

theorem encodeSimTM_isHalting_iff (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) :
    c.IsHalting ↔ c.state = .pre .accept ∨ c.state = .pre .reject :=
  Iff.rfl

theorem not_isHalting_pre (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) {q : PreState σ}
    (h : c.state = .pre q) (hq : q ≠ .accept ∧ q ≠ .reject) :
    ¬ c.IsHalting := by
  intro H
  rw [encodeSimTM_isHalting_iff, h] at H
  rcases H with h' | h'
  · exact hq.1 (EncodeSimState.pre.inj h')
  · exact hq.2 (EncodeSimState.pre.inj h')

theorem not_isHalting_sim (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) {q : FromQH (SimState k Bool S)}
    (h : c.state = .sim q) : ¬ c.IsHalting := by
  intro H
  rw [encodeSimTM_isHalting_iff, h] at H
  rcases H with h' | h' <;> cases h'

omit [DecidableEq σ] in
theorem encodeSimDelta_findEnd_orig (tm : Turing.MultiTapeTM k Bool S) (a : σ) :
    encodeSimDelta (σ := σ) tm (.pre .findEnd) (.orig a) =
      (.pre .findEnd, .orig a, .right) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_findEnd_blank (tm : Turing.MultiTapeTM k Bool S) :
    encodeSimDelta (σ := σ) tm (.pre .findEnd) (.cell none) =
      (.pre .afterOrigin, .cell (some (originCell k)), .right) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_afterOrigin (tm : Turing.MultiTapeTM k Bool S)
    (s : EncodeSimΓ σ k) :
    encodeSimDelta (σ := σ) tm (.pre .afterOrigin) s =
      (.pre (.seekLeft true), s, .left) :=
  rfl

omit [DecidableEq σ] [Fintype σ] in
theorem isOriginCell_originCell :
    isOriginCell (σ := σ) (.cell (some (originCell k))) = true :=
  rfl

omit [DecidableEq σ] [Fintype σ] in
theorem isOriginCell_orig (a : σ) :
    isOriginCell (σ := σ) (.orig (k := k) a) = false :=
  rfl

omit [DecidableEq σ] [Fintype σ] in
theorem isOriginCell_blank :
    isOriginCell (σ := σ) (.cell (k := k) none) = false :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_seekLeft_orig (tm : Turing.MultiTapeTM k Bool S)
    (first : Bool) (a : σ) :
    encodeSimDelta (σ := σ) tm (.pre (.seekLeft first)) (.orig a) =
      (.pre (.seekLeft first), .orig a, .left) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_seekLeft_origin (tm : Turing.MultiTapeTM k Bool S)
    (first : Bool) :
    encodeSimDelta (σ := σ) tm (.pre (.seekLeft first))
      (.cell (some (originCell k))) =
      (.pre (.seekLeft first), .cell (some (originCell k)), .left) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_seekLeft_blank (tm : Turing.MultiTapeTM k Bool S)
    (first : Bool) :
    encodeSimDelta (σ := σ) tm (.pre (.seekLeft first)) (.cell none) =
      (.pre (.inspect first), .cell none, .right) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_inspect_orig (tm : Turing.MultiTapeTM k Bool S)
    (first : Bool) (a : σ) :
    encodeSimDelta (σ := σ) tm (.pre (.inspect first)) (.orig a) =
      (.pre (.toEnd a first), .cell none, .right) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_inspect_origin (tm : Turing.MultiTapeTM k Bool S)
    (first : Bool) :
    encodeSimDelta (σ := σ) tm (.pre (.inspect first))
      (.cell (some (originCell k))) =
      (.pre (.writeRightSeek first), .cell (some (originCell k)), .right) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_toEnd_blank (tm : Turing.MultiTapeTM k Bool S)
    (a : σ) (first : Bool) :
    encodeSimDelta (σ := σ) tm (.pre (.toEnd a first)) (.cell none) =
      let i0 : Fin (encWordWidth σ) := ⟨0, encWordWidth_pos σ⟩
      let written := EncodeSimΓ.cell (some (bitCell k (symbolCodeBit a i0) first))
      if h : 1 < encWordWidth σ then
        (.pre (.writeBit a ⟨1, h⟩ false), written, .right)
      else
        (.pre .toOrigin, written, .left) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_toEnd_orig (tm : Turing.MultiTapeTM k Bool S)
    (a : σ) (first : Bool) (b : σ) :
    encodeSimDelta (σ := σ) tm (.pre (.toEnd a first)) (.orig b) =
      (.pre (.toEnd a first), .orig b, .right) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_toEnd_cell (tm : Turing.MultiTapeTM k Bool S)
    (a : σ) (first : Bool) (c : Option (SimCell k Bool))
    (hc : c ≠ none) :
    encodeSimDelta (σ := σ) tm (.pre (.toEnd a first)) (.cell c) =
      (.pre (.toEnd a first), .cell c, .right) := by
  cases c with
  | none => exact (hc rfl).elim
  | some _ => rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_writeBit (tm : Turing.MultiTapeTM k Bool S)
    (a : σ) (i : Fin (encWordWidth σ)) (first : Bool)
    (s : EncodeSimΓ σ k) :
    encodeSimDelta (σ := σ) tm (.pre (.writeBit a i first)) s =
      let written : EncodeSimΓ σ k :=
        .cell (some (bitCell k (symbolCodeBit a i) first))
      if h : i.val + 1 < encWordWidth σ then
        (.pre (.writeBit a ⟨i.val + 1, h⟩ false), written, .right)
      else
        (.pre .toOrigin, written, .left) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_toOrigin_origin (tm : Turing.MultiTapeTM k Bool S) :
    encodeSimDelta (σ := σ) tm (.pre .toOrigin)
      (.cell (some (originCell k))) =
      (.pre (.seekLeft false), .cell (some (originCell k)), .left) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_toOrigin_not_origin (tm : Turing.MultiTapeTM k Bool S)
    (s : EncodeSimΓ σ k) (hs : isOriginCell s = false) :
    encodeSimDelta (σ := σ) tm (.pre .toOrigin) s =
      (.pre .toOrigin, s, .left) := by
  cases s with
  | orig _ => rfl
  | cell c =>
      cases c with
      | none => rfl
      | some c =>
          have horig : c.origin = false := by simpa [isOriginCell] using hs
          simp [encodeSimDelta, isOriginCell, horig]

omit [DecidableEq σ] in
theorem encodeSimDelta_writeRightSeek_blank (tm : Turing.MultiTapeTM k Bool S)
    (first : Bool) :
    encodeSimDelta (σ := σ) tm (.pre (.writeRightSeek first)) (.cell none) =
      (.pre .backToOrigin, .cell (some (rightCell k first)), .right) :=
  rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_writeRightSeek_not_blank
    (tm : Turing.MultiTapeTM k Bool S) (first : Bool) (s : EncodeSimΓ σ k)
    (hs : s ≠ .cell none) :
    encodeSimDelta (σ := σ) tm (.pre (.writeRightSeek first)) s =
      (.pre (.writeRightSeek first), s, .right) := by
  cases s with
  | orig _ => rfl
  | cell c =>
      cases c with
      | none => exact (hs rfl).elim
      | some _ => rfl

omit [DecidableEq σ] in
theorem encodeSimDelta_backToOrigin_not_origin
    (tm : Turing.MultiTapeTM k Bool S) (s : EncodeSimΓ σ k)
    (hs : isOriginCell s = false) :
    encodeSimDelta (σ := σ) tm (.pre .backToOrigin) s =
      (.pre .backToOrigin, s, .left) := by
  cases s with
  | orig _ => rfl
  | cell c =>
      cases c with
      | none => rfl
      | some c =>
          have horig : c.origin = false := by simpa [isOriginCell] using hs
          simp [encodeSimDelta, horig]

theorem init_encodeSimTM_nil (tm : Turing.MultiTapeTM k Bool S) :
    init (encodeSimTM (σ := σ) tm) [] =
      { leftRev := []
        state := .pre .findEnd
        right := [.cell none]
        right_ne := by simp } :=
  rfl

theorem init_encodeSimTM_cons (tm : Turing.MultiTapeTM k Bool S) (a : σ)
    (w : List σ) :
    init (encodeSimTM (σ := σ) tm) (a :: w) =
      { leftRev := []
        state := .pre .findEnd
        right := (a :: w).map EncodeSimΓ.orig
        right_ne := mt List.map_eq_nil_iff.mp (List.cons_ne_nil a w) } :=
  rfl

end Env
