/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Computability.TuringMachine.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Millennium.PVersusNP.Millennium
import MillenniumBridge.CslibToTM2Tape

/-!
# FinTM2 simulator of a cslib multi-tape polynomial-time machine

A Mathlib `FinTM2` that, on official ClassEquality encodings
(`fin_encoding_string` on the input word, `encodeBool` on the bit),
transcodes the word to `encList (encFintype _)`, simulates a binary
`MultiTapeTM` via the two-stack tape model of `CslibToTM2Tape`,
extracts the output bit, and cleans up to `haltList`.
-/

namespace CslibToTM2

open Turing Turing.TM2.Stmt Computability
open Turing.MultiTapeTM
open scoped Classical

/-! ### Empty-alphabet special case -/

/-- Two stacks: official input (`src`) and the Boolean output (`out`). -/
inductive ConstStack where
  | src
  | out
deriving DecidableEq, Fintype, Inhabited, Repr

/-- A one-step machine that ignores an empty input and writes a constant bit. -/
def constBoolMachine (alphabet : Type) [Fintype alphabet] (b : Bool) : FinTM2 where
  K := ConstStack
  k₀ := .src
  k₁ := .out
  Γ
    | .src => alphabet
    | .out => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := push ConstStack.out (fun _ => b) halt

/-- `Eq.mpr` along a trivial type equality is the identity. -/
theorem eq_mpr_self {α : Sort*} (h : α = α) (a : α) : h.mpr a = a := by
  cases h
  rfl

def constBoolMachine_outputs (alphabet : Type) [Fintype alphabet] [IsEmpty alphabet]
    (b : Bool) (w : List alphabet) :
    TM2OutputsInTime (constBoolMachine alphabet b) w (some [b]) 1 where
  steps := 1
  evals_in_steps := by
    have hw : w = [] := Subsingleton.elim _ _
    subst hw
    change (constBoolMachine alphabet b).step (initList (constBoolMachine alphabet b) []) =
      some (haltList (constBoolMachine alphabet b) [b])
    simp [FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, initList, haltList,
      constBoolMachine]
    refine congrArg some ?_
    congr 1
    funext stk
    cases stk with
    | src =>
        simp [Function.update]
        exact eq_mpr_self _ _
    | out =>
        simp [Function.update]
        exact (eq_mpr_self _ _).symm
  steps_le_m := le_rfl

/-- When the official alphabet is empty the only input is `[]`, so a constant
FinTM2 already computes `f` in unit time. -/
noncomputable def toTM2ComputableInPolyTime_fin_encoding_string_of_empty
    {alphabet : Type} [Fintype alphabet] [IsEmpty alphabet]
    (f : List alphabet → Bool) :
    TM2ComputableInPolyTime (Millennium.fin_encoding_string alphabet).encode
      encodeBool f where
  tm := constBoolMachine alphabet (f [])
  inputAlphabet := Equiv.refl alphabet
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun w := by
    have hw : w = [] := Subsingleton.elim _ _
    subst hw
    simp only [Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl,
      Millennium.fin_encoding_string_encode, List.length_nil, Polynomial.eval_one]
    exact constBoolMachine_outputs alphabet (f []) []

/-! ### Stacks, labels and internal state of the simulator -/

/-- Stacks of the simulating FinTM2. `src` is the official input (`k₀`);
`out` is the official Boolean output (`k₁`). The remaining stacks hold the
two-stack input and work tapes, the cslib output word, a scratch pad, and a
holding stack used while transcoding. -/
inductive Stack (k : ℕ) where
  | src
  | out
  | hold
  | inLeft
  | inRight
  | outWork
  | scratch
  | workL : Fin k → Stack k
  | workR : Fin k → Stack k
deriving DecidableEq, Repr

instance instFintypeStack (k : ℕ) : Fintype (Stack k) :=
  Fintype.ofEquiv (Fin 7 ⊕ Fin k ⊕ Fin k)
    { toFun := fun
        | .inl ⟨0, _⟩ => .src
        | .inl ⟨1, _⟩ => .out
        | .inl ⟨2, _⟩ => .hold
        | .inl ⟨3, _⟩ => .inLeft
        | .inl ⟨4, _⟩ => .inRight
        | .inl ⟨5, _⟩ => .outWork
        | .inl ⟨6, _⟩ => .scratch
        | .inl ⟨n+7, h⟩ => (Nat.not_lt_of_ge (Nat.le_add_left 7 n) h).elim
        | .inr (.inl i) => .workL i
        | .inr (.inr i) => .workR i
      invFun := fun
        | .src => .inl ⟨0, by omega⟩
        | .out => .inl ⟨1, by omega⟩
        | .hold => .inl ⟨2, by omega⟩
        | .inLeft => .inl ⟨3, by omega⟩
        | .inRight => .inl ⟨4, by omega⟩
        | .outWork => .inl ⟨5, by omega⟩
        | .scratch => .inl ⟨6, by omega⟩
        | .workL i => .inr (.inl i)
        | .workR i => .inr (.inr i)
      left_inv := by
        rintro (i | i | i)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := by
        intro x
        rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl }

/-- Control labels of the simulator. Each label runs a `Stmt` that may contain
many stack operations but counts as one FinTM2 `step`. -/
inductive Lab where
  | rev
  | emit
  | initSim
  | sim
  | extract
  | clean
  | finish
deriving DecidableEq, Fintype, Inhabited, Repr

/-- Internal state of the simulator: the cslib control state, the input-head
bound, a transcoding register, a one-cell scratch, the last input peek, and
the current work-tape heads. -/
structure SimVar (k : ℕ) (State α : Type) where
  q : Option State
  bound : InputBound
  cur : Option α
  bit : Option Bool
  inPeek : Option Bool
  heads : Fin k → Option Bool
deriving DecidableEq, Inhabited

instance instFintypeSimVar (k : ℕ) (State α : Type) [Fintype State] [Fintype α] :
    Fintype (SimVar k State α) :=
  Fintype.ofEquiv
    (Option State × InputBound × Option α × Option Bool × Option Bool ×
      (Fin k → Option Bool))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
      invFun := fun v => (v.q, v.bound, v.cur, v.bit, v.inPeek, v.heads)
      left_inv := by intro p; rcases p with ⟨_, _, _, _, _, _⟩; rfl
      right_inv := by intro v; cases v; rfl }

/-- Alphabet of each simulator stack. -/
abbrev stackΓ (k : ℕ) (alphabet : Type) : Stack k → Type
  | .src => alphabet
  | .out => Bool
  | .hold => alphabet
  | .inLeft | .inRight | .outWork | .scratch | .workL _ | .workR _ => Option Bool

section Simulator

variable {k : ℕ} {State : Type} [Fintype State]
variable {alphabet : Type} [Fintype alphabet] [Nonempty alphabet]

/-- A default alphabet symbol, used only in dead `Stmt` branches that are never
reached on a well-formed run (the `cur` register is `some` whenever we push
onto `hold`). -/
noncomputable def dummySym : alphabet := Classical.arbitrary alphabet

/-- Initial internal state, also the `haltList` state that cleanup restores. -/
def initialVar : SimVar k State alphabet where
  q := none
  bound := .left
  cur := none
  bit := none
  inPeek := none
  heads := fun _ => none

/-- The cslib action determined by the current registers. Dummy if already halted. -/
noncomputable def actionOf (tm : MultiTapeTM k Bool State)
    (v : SimVar k State alphabet) : Action k Bool State :=
  match v.q with
  | some q => tm.tr q v.inPeek v.heads
  | none =>
      { inputTape := 0
        workTapes := fun _ => (none, 0)
        output := none
        state := none }

/-- Statements of the simulator. -/
abbrev SimStmt (k : ℕ) (State alphabet : Type) : Type :=
  Turing.TM2.Stmt (stackΓ k alphabet) Lab (SimVar k State alphabet)

/-! ### Statement combinators -/

/-- Push bits `n-1`, …, `0` of `cur`'s `symbolCode` onto `inRight`, so the first
bit of the symbol ends on top. -/
noncomputable def stmtPushBits : ℕ → SimStmt k State alphabet → SimStmt k State alphabet
  | 0, cont => cont
  | n + 1, cont =>
      if h : n < encWordWidth alphabet then
        push .inRight
          (fun v => some (symbolCodeBit (v.cur.getD dummySym) ⟨n, h⟩))
          (stmtPushBits n cont)
      else
        cont

noncomputable def stmtPushAllBits (cont : SimStmt k State alphabet) : SimStmt k State alphabet :=
  stmtPushBits (encWordWidth alphabet) cont

/-- Pop one element from `stk` and jump back to `next` if the stack is
nonempty; otherwise continue. Used to drain stacks during cleanup and
extraction. -/
def popIf (stk : Stack k) (next : Lab) (cont : SimStmt k State alphabet) :
    SimStmt k State alphabet :=
  peek stk (fun v h => { v with bit := some h.isSome }) <|
    branch (fun v => decide (v.bit = some true))
      (pop stk (fun v _ => v) (goto fun _ => next))
      cont

/-- Drain every work-tape stack, falling through to `cont`. -/
def stmtCleanWorks : ℕ → SimStmt k State alphabet → SimStmt k State alphabet
  | 0, cont => cont
  | n + 1, cont =>
      if h : n < k then
        popIf (.workL ⟨n, h⟩) .clean
          (popIf (.workR ⟨n, h⟩) .clean (stmtCleanWorks n cont))
      else
        cont

def stmtClean : SimStmt k State alphabet :=
  popIf .src .clean <|
    popIf .hold .clean <|
      popIf .inLeft .clean <|
        popIf .inRight .clean <|
          popIf .outWork .clean <|
            popIf .scratch .clean <|
              stmtCleanWorks k (goto fun _ => .finish)

/-- Reverse the cslib output onto `scratch`, then copy its first bit to `out`. -/
def stmtExtract : SimStmt k State alphabet :=
  peek .outWork (fun v h => { v with bit := some h.isSome }) <|
    branch (fun v => decide (v.bit = some true))
      (peek .outWork (fun v h => { v with bit := h.join }) <|
        pop .outWork (fun v _ => v) <|
          push .scratch (fun v => v.bit) (goto fun _ => .extract))
      (peek .scratch (fun v h => { v with bit := h.join }) <|
        push .out (fun v => v.bit.getD false) (goto fun _ => .clean))

/-- Peek the input and every work-tape head into the registers. -/
def stmtPeekWorks : ℕ → SimStmt k State alphabet → SimStmt k State alphabet
  | 0, cont => cont
  | n + 1, cont =>
      if h : n < k then
        peek (.workR ⟨n, h⟩)
          (fun v hd => { v with heads := Function.update v.heads ⟨n, h⟩ hd.join })
          (stmtPeekWorks n cont)
      else
        cont

def stmtPeekHeads (cont : SimStmt k State alphabet) : SimStmt k State alphabet :=
  peek .inRight
    (fun v h =>
      { v with
        inPeek :=
          match v.bound with
          | .mid => h.join
          | .left => none
          | .right => none })
    (stmtPeekWorks k cont)

noncomputable def stmtWriteOutput (tm : MultiTapeTM k Bool State)
    (cont : SimStmt k State alphabet) : SimStmt k State alphabet :=
  branch (fun v => (actionOf tm v).output.isSome)
    (push .outWork (fun v => some ((actionOf tm v).output.getD false)) cont)
    cont

noncomputable def stmtSetState (tm : MultiTapeTM k Bool State)
    (cont : SimStmt k State alphabet) : SimStmt k State alphabet :=
  load (fun v => { v with q := (actionOf tm v).state }) cont

/-- Apply one work-tape write, then move that head. -/
noncomputable def stmtMoveWork (tm : MultiTapeTM k Bool State) (i : Fin k)
    (cont : SimStmt k State alphabet) : SimStmt k State alphabet :=
  branch (fun v => decide (((actionOf tm v).workTapes i).2 = SignType.pos))
    (peek (.workR i) (fun v h => { v with bit := h.join }) <|
      pop (.workR i) (fun v _ => v) <|
        push (.workL i) (fun v => v.bit) cont)
    (branch (fun v => decide (((actionOf tm v).workTapes i).2 = SignType.neg))
      (peek (.workL i) (fun v h => { v with bit := h.join }) <|
        pop (.workL i) (fun v _ => v) <|
          push (.workR i) (fun v => v.bit) cont)
      cont)

noncomputable def stmtApplyWork (tm : MultiTapeTM k Bool State) (i : Fin k)
    (cont : SimStmt k State alphabet) : SimStmt k State alphabet :=
  branch (fun v => ((actionOf tm v).workTapes i).1.isSome)
    (pop (.workR i) (fun v _ => v) <|
      push (.workR i) (fun v => ((actionOf tm v).workTapes i).1.getD none)
        (stmtMoveWork tm i cont))
    (stmtMoveWork tm i cont)

noncomputable def stmtApplyAllWork (tm : MultiTapeTM k Bool State) :
    ℕ → SimStmt k State alphabet → SimStmt k State alphabet
  | 0, cont => cont
  | n + 1, cont =>
      if h : n < k then
        stmtApplyWork tm ⟨n, h⟩ (stmtApplyAllWork tm n cont)
      else
        cont

/-- Realise `moveInputStacks` for the action's input direction. -/
noncomputable def stmtMoveInput (tm : MultiTapeTM k Bool State)
    (cont : SimStmt k State alphabet) : SimStmt k State alphabet :=
  let dir := fun v : SimVar k State alphabet => (actionOf tm v).inputTape
  branch (fun v => decide (v.bound = InputBound.left))
    (branch (fun v => decide (dir v = SignType.pos))
      (peek .inRight (fun v h => { v with bit := some h.isSome }) <|
        branch (fun v => decide (v.bit = some true))
          (load (fun v => { v with bound := .mid }) cont)
          (load (fun v => { v with bound := .right }) cont))
      (load (fun v => { v with bound := .left }) cont))
    (branch (fun v => decide (v.bound = InputBound.right))
      (branch (fun v => decide (dir v = SignType.neg))
        (peek .inLeft (fun v h => { v with bit := some h.isSome }) <|
          branch (fun v => decide (v.bit = some true))
            (peek .inLeft (fun v h => { v with bit := h.join }) <|
              pop .inLeft (fun v _ => v) <|
                push .inRight (fun v => v.bit)
                  (load (fun v => { v with bound := .mid }) cont))
            (load (fun v => { v with bound := .left }) cont))
        (load (fun v => { v with bound := .right }) cont))
      (branch (fun v => decide (dir v = SignType.zero))
        (load (fun v => { v with bound := .mid }) cont)
        (branch (fun v => decide (dir v = SignType.pos))
          (peek .inRight (fun v h => { v with bit := h.join }) <|
            pop .inRight (fun v _ => v) <|
              push .inLeft (fun v => v.bit) <|
                peek .inRight (fun v h => { v with bit := some h.isSome }) <|
                  branch (fun v => decide (v.bit = some true))
                    (load (fun v => { v with bound := .mid }) cont)
                    (load (fun v => { v with bound := .right }) cont))
          (peek .inLeft (fun v h => { v with bit := some h.isSome }) <|
            branch (fun v => decide (v.bit = some true))
              (peek .inLeft (fun v h => { v with bit := h.join }) <|
                pop .inLeft (fun v _ => v) <|
                  push .inRight (fun v => v.bit)
                    (load (fun v => { v with bound := .mid }) cont))
              (load (fun v => { v with bound := .left }) cont)))))

noncomputable def stmtInitSim (tm : MultiTapeTM k Bool State) : SimStmt k State alphabet :=
  peek .inRight
    (fun v h =>
      { v with
        q := some tm.q₀
        bound := if h.isSome then .mid else .right
        cur := none
        bit := none
        inPeek := none
        heads := fun _ => none })
    (goto fun _ => .sim)

noncomputable def stmtSim (tm : MultiTapeTM k Bool State) : SimStmt k State alphabet :=
  stmtPeekHeads <|
    branch (fun v => v.q.isSome)
      (stmtWriteOutput tm <|
        stmtMoveInput tm <|
          stmtApplyAllWork tm k <|
            stmtSetState tm <|
              goto fun v => if v.q.isNone then .extract else .sim)
      (goto fun _ => .extract)

/-- The complete simulator program. -/
noncomputable def program (tm : MultiTapeTM k Bool State) : Lab → SimStmt k State alphabet
  | .rev =>
      peek .src (fun v h => { v with cur := h }) <|
        branch (fun v => v.cur.isSome)
          (pop .src (fun v _ => v) <|
            push .hold (fun v => v.cur.getD dummySym) (goto fun _ => .rev))
          (goto fun _ => .emit)
  | .emit =>
      peek .hold (fun v h => { v with cur := h }) <|
        branch (fun v => v.cur.isSome)
          (pop .hold (fun v _ => v) <|
            stmtPushAllBits (goto fun _ => .emit))
          (goto fun _ => .initSim)
  | .initSim => stmtInitSim tm
  | .sim => stmtSim tm
  | .extract => stmtExtract
  | .clean => stmtClean
  | .finish => load (fun _ => initialVar) halt

/-- The FinTM2 that simulates `tm` on `fin_encoding_string` / `encodeBool`. -/
noncomputable def simMachine (tm : MultiTapeTM k Bool State) : FinTM2 where
  K := Stack k
  k₀ := .src
  k₁ := .out
  Γ := stackΓ k alphabet
  Λ := Lab
  main := .rev
  σ := SimVar k State alphabet
  initialState := initialVar
  m := program tm

end Simulator

end CslibToTM2
