/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import MillenniumBridge.CslibToTM2Machine
import MillenniumBridge.TM2ToCslib

/-!
# Correctness of the cslib → TM2 simulator

This file proves that a cslib `ComputableInPolyTime` Boolean function, on
the ClassEquality encodings `fin_encoding_string` / `encodeBool`, is
`TM2ComputableInPolyTime` for those same encodings, with an explicit
polynomial time bound.
-/

namespace CslibToTM2

open Turing Turing.TM2.Stmt Computability Cslib.Encoding
open Turing.MultiTapeTM
open Cslib
open scoped Classical
open scoped Polynomial

section Simulator
variable {k : ℕ} {State : Type} [Fintype State]
variable {alphabet : Type} [Fintype alphabet] [Nonempty alphabet]
variable (tm : MultiTapeTM k Bool State)

local notation "M" =>
  simMachine (k := k) (State := State) (alphabet := alphabet) tm

/-! ### Stacks of `initList` -/

theorem initList_src (w : List alphabet) :
    (initList M w).stk .src = w := by
  simp [initList, simMachine]
  exact eq_mpr_self _ _

theorem initList_out (w : List alphabet) :
    (initList M w).stk .out = [] := by
  simp [initList, simMachine]

theorem initList_hold (w : List alphabet) :
    (initList M w).stk .hold = [] := by
  simp [initList, simMachine]

theorem initList_inLeft (w : List alphabet) :
    (initList M w).stk .inLeft = [] := by
  simp [initList, simMachine]

theorem initList_inRight (w : List alphabet) :
    (initList M w).stk .inRight = [] := by
  simp [initList, simMachine]

theorem initList_outWork (w : List alphabet) :
    (initList M w).stk .outWork = [] := by
  simp [initList, simMachine]

theorem initList_scratch (w : List alphabet) :
    (initList M w).stk .scratch = [] := by
  simp [initList, simMachine]

theorem initList_workL (w : List alphabet) (i : Fin k) :
    (initList M w).stk (.workL i) = [] := by
  simp [initList, simMachine]

theorem initList_workR (w : List alphabet) (i : Fin k) :
    (initList M w).stk (.workR i) = [] := by
  simp [initList, simMachine]

theorem initList_l (w : List alphabet) :
    (initList M w).l = some Lab.rev := by
  simp [initList, simMachine]

theorem initList_var (w : List alphabet) :
    (initList M w).var = initialVar := by
  simp [initList, simMachine, initialVar]


/-! ### One-step behaviour of the transcode labels -/

theorem step_rev_nil (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (hsrc : S .src = []) :
    (simMachine tm).step ⟨some .rev, v, S⟩ =
      some ⟨some .emit, { v with cur := none }, S⟩ := by
  simp [FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, program, simMachine,
    hsrc]
  rfl

theorem step_rev_cons (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    (a : alphabet) (src : List alphabet) (hsrc : S .src = a :: src) :
    (simMachine tm).step ⟨some .rev, v, S⟩ =
      some ⟨some .rev, { v with cur := some a },
        Function.update (Function.update S .src src) .hold (a :: S .hold)⟩ := by
  simp [FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, program, simMachine,
    hsrc, Function.update]
  rfl

omit [Nonempty alphabet] in
theorem getElem_symbolCode (a : alphabet) (i : ℕ)
    (hi : i < encWordWidth alphabet) :
    (symbolCode alphabet a)[i]'(by rw [length_symbolCode]; exact hi) =
      symbolCodeBit a ⟨i, hi⟩ :=
  rfl

/-- The length-`n` prefix of `symbolCode a`, as a map over `Fin n`. -/
noncomputable def symbolPrefix (a : alphabet) (n : ℕ)
    (hn : n ≤ encWordWidth alphabet) : List Bool :=
  (List.finRange n).map (fun i => symbolCodeBit a ⟨i.val, i.isLt.trans_le hn⟩)

omit [Nonempty alphabet] in
theorem take_symbolCode (a : alphabet) (n : ℕ) (hn : n ≤ encWordWidth alphabet) :
    (symbolCode alphabet a).take n = symbolPrefix a n hn := by
  refine List.ext_getElem ?_ ?_
  · simp [symbolPrefix, length_symbolCode, hn, Nat.min_eq_left, List.length_finRange]
  · intro i hi hlen
    have hi' : i < n := by
      simpa [symbolPrefix, length_symbolCode, hn, Nat.min_eq_left,
        List.length_finRange] using hi
    simp [symbolPrefix, symbolCodeBit, List.getElem_take, List.getElem_finRange,
      length_symbolCode, hi']


theorem symbolPrefix_zero (a : alphabet) :
    symbolPrefix a 0 (Nat.zero_le _) = [] := by
  simp [symbolPrefix]

theorem symbolPrefix_succ (a : alphabet) (n : ℕ)
    (hn : n + 1 ≤ encWordWidth alphabet) :
    symbolPrefix a (n + 1) hn =
      symbolPrefix a n (Nat.le_of_succ_le hn) ++
        [symbolCodeBit a ⟨n, Nat.lt_of_succ_le hn⟩] := by
  simp [symbolPrefix, List.finRange_succ_last, List.map_append]

theorem stepAux_stmtPushBits (n : ℕ) (hn : n ≤ encWordWidth alphabet)
    (cont : SimStmt k State alphabet) (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    Turing.TM2.stepAux (stmtPushBits (alphabet := alphabet) n cont) v S =
      Turing.TM2.stepAux cont v
        (Function.update S .inRight
          ((symbolPrefix (v.cur.getD dummySym) n hn).map some ++ S .inRight)) := by
  induction n generalizing S with
  | zero =>
      simp [stmtPushBits, symbolPrefix, Function.update_eq_self]
  | succ n ih =>
      have hlt : n < encWordWidth alphabet := Nat.lt_of_succ_le hn
      have hn' : n ≤ encWordWidth alphabet := Nat.le_of_succ_le hn
      simp [stmtPushBits, hlt, Turing.TM2.stepAux]
      rw [ih hn']
      simp only [Function.update_self, Function.update_idem]
      simp [symbolPrefix_succ (v.cur.getD dummySym) n hn, List.map_append]


theorem symbolPrefix_width (a : alphabet) :
    symbolPrefix a (encWordWidth alphabet) le_rfl = symbolCode alphabet a := by
  rw [← take_symbolCode a (encWordWidth alphabet) le_rfl]
  exact List.take_of_length_le (by rw [length_symbolCode])

theorem step_emit_nil (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (hhold : S .hold = []) :
    (simMachine tm).step ⟨some .emit, v, S⟩ =
      some ⟨some .initSim, { v with cur := none }, S⟩ := by
  simp [FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, program, simMachine,
    hhold]
  rfl

theorem step_emit_cons (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    (a : alphabet) (hold : List alphabet) (hhold : S .hold = a :: hold) :
    (simMachine tm).step ⟨some .emit, v, S⟩ =
      some ⟨some .emit, { v with cur := some a },
        Function.update (Function.update S .hold hold) .inRight
          ((symbolCode alphabet a).map some ++ S .inRight)⟩ := by
  simp [FinTM2.step, Turing.TM2.step, simMachine, program, stmtPushAllBits,
    hhold, Turing.TM2.stepAux]
  apply congrArg some
  have h :=
    stepAux_stmtPushBits (encWordWidth alphabet) le_rfl
      (goto fun _ => Lab.emit) { v with cur := some a }
      (Function.update S .hold hold)
  erw [h]
  simp [Turing.TM2.stepAux, symbolPrefix_width]
  rfl


/-! ### Multi-step transcode -/

theorem stack_hold_ne_src {k : ℕ} : Stack.hold (k := k) ≠ .src :=
  fun h => (by cases h)

theorem stack_src_ne_hold {k : ℕ} : Stack.src (k := k) ≠ .hold :=
  fun h => (by cases h)

theorem stack_hold_ne_inRight {k : ℕ} : Stack.hold (k := k) ≠ .inRight :=
  fun h => (by cases h)

theorem stack_inRight_ne_hold {k : ℕ} : Stack.inRight (k := k) ≠ .hold :=
  fun h => (by cases h)

theorem stack_src_ne_inRight {k : ℕ} : Stack.src (k := k) ≠ .inRight :=
  fun h => (by cases h)

theorem stack_inRight_ne_src {k : ℕ} : Stack.inRight (k := k) ≠ .src :=
  fun h => (by cases h)

theorem iterate_succ_left {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    f^[n + 1] x = f^[n] (f x) := by
  simpa [Nat.succ_eq_add_one] using Function.iterate_succ_apply f n x

/-- First `n` applications, then one more. -/
theorem iterate_succ_right {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    f^[n + 1] x = f (f^[n] x) := by
  simpa [Nat.succ_eq_add_one] using Function.iterate_succ_apply' f n x

theorem cfg_eta {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (c : Turing.TM2.Cfg (K := K) Γ Λ σ) :
    c = ⟨c.l, c.var, c.stk⟩ :=
  rfl

theorem reaches_rev (src : List alphabet) (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (hsrc : S .src = src) :
    ∃ v', (flip bind (simMachine tm).step)^[src.length] (some ⟨some .rev, v, S⟩) =
      some ⟨some .rev, v',
        Function.update (Function.update S .src []) .hold (src.reverse ++ S .hold)⟩ := by
  let C := Turing.TM2.Cfg (stackΓ k alphabet) Lab (SimVar k State alphabet)
  induction src generalizing v S with
  | nil =>
      have hS : Function.update S .src [] = S := by
        simp [hsrc]
      have hstk :
          Function.update (Function.update S .src []) .hold (S .hold) = S := by
        rw [hS, Function.update_eq_self]
      refine ⟨v, ?_⟩
      change (some (⟨some .rev, v, S⟩ : C) : Option C) =
        some (⟨some .rev, v,
          Function.update (Function.update S .src []) .hold (S .hold)⟩ : C)
      exact congrArg (fun s => some (⟨some .rev, v, s⟩ : C)) hstk.symm
  | cons a src ih =>
      have hstep := step_rev_cons (tm := tm) v S a src hsrc
      have hsrc' :
          (Function.update (Function.update S .src src) .hold (a :: S .hold)) .src = src := by
        simp [Function.update_of_ne stack_hold_ne_src]
      rw [List.length_cons, iterate_succ_left]
      have hbind :
          (flip bind (simMachine tm).step) (some ⟨some .rev, v, S⟩) =
            (simMachine tm).step ⟨some .rev, v, S⟩ :=
        rfl
      rw [hbind, hstep]
      obtain ⟨v', hv'⟩ := ih ({ v with cur := some a }) _ hsrc'
      refine ⟨v', ?_⟩
      erw [hv']
      set T := Function.update S .src src
      have hinner :
          Function.update (Function.update T .hold (a :: S .hold)) .src [] =
            Function.update (Function.update T .src []) .hold (a :: S .hold) :=
        Function.update_comm stack_hold_ne_src _ _ _
      have hstk :
          Function.update
              (Function.update (Function.update T .hold (a :: S .hold)) .src [])
              .hold (src.reverse ++ Function.update T .hold (a :: S .hold) .hold) =
            Function.update (Function.update S .src [])
              .hold ((a :: src).reverse ++ S .hold) := by
        simp only [Function.update_self, List.reverse_cons, List.singleton_append]
        rw [hinner, Function.update_idem]
        change Function.update (Function.update (Function.update S .src src) .src [])
            .hold _ = _
        rw [Function.update_idem]
        simp [List.singleton_append]
      exact congrArg (fun s => some (⟨some .rev, v', s⟩ : C)) hstk


theorem reaches_emit (hold : List alphabet) (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (hhold : S .hold = hold) :
    ∃ v', (flip bind (simMachine tm).step)^[hold.length] (some ⟨some .emit, v, S⟩) =
      some ⟨some .emit, v',
        Function.update (Function.update S .hold []) .inRight
          ((hold.reverse.flatMap (symbolCode alphabet)).map some ++ S .inRight)⟩ := by
  let C := Turing.TM2.Cfg (stackΓ k alphabet) Lab (SimVar k State alphabet)
  induction hold generalizing v S with
  | nil =>
      have hH : Function.update S .hold [] = S := by
        simp [hhold]
      have hstk :
          Function.update (Function.update S .hold []) .inRight (S .inRight) = S := by
        rw [hH, Function.update_eq_self]
      refine ⟨v, ?_⟩
      change (some (⟨some .emit, v, S⟩ : C) : Option C) =
        some (⟨some .emit, v,
          Function.update (Function.update S .hold []) .inRight (S .inRight)⟩ : C)
      exact congrArg (fun s => some (⟨some .emit, v, s⟩ : C)) hstk.symm
  | cons a hold ih =>
      have hstep := step_emit_cons (tm := tm) v S a hold hhold
      have hhold' :
          (Function.update (Function.update S .hold hold) .inRight
            ((symbolCode alphabet a).map some ++ S .inRight)) .hold = hold := by
        simp [Function.update_of_ne stack_hold_ne_inRight]
      rw [List.length_cons, iterate_succ_left]
      have hbind :
          (flip bind (simMachine tm).step) (some ⟨some .emit, v, S⟩) =
            (simMachine tm).step ⟨some .emit, v, S⟩ :=
        rfl
      rw [hbind, hstep]
      obtain ⟨v', hv'⟩ := ih ({ v with cur := some a }) _ hhold'
      refine ⟨v', ?_⟩
      erw [hv']
      set T := Function.update S .hold hold
      have hinner :
          Function.update
              (Function.update T .inRight ((symbolCode alphabet a).map some ++ S .inRight))
              .hold [] =
            Function.update (Function.update T .hold []) .inRight
              ((symbolCode alphabet a).map some ++ S .inRight) :=
        Function.update_comm stack_inRight_ne_hold _ _ _
      have hstk :
          Function.update
              (Function.update
                (Function.update T .inRight
                  ((symbolCode alphabet a).map some ++ S .inRight))
                .hold [])
              .inRight
              ((hold.reverse.flatMap (symbolCode alphabet)).map some ++
                Function.update T .inRight
                  ((symbolCode alphabet a).map some ++ S .inRight) .inRight) =
            Function.update (Function.update S .hold []) .inRight
              (((a :: hold).reverse.flatMap (symbolCode alphabet)).map some ++
                S .inRight) := by
        simp only [Function.update_self, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.map_append, List.append_assoc]
        rw [hinner, Function.update_idem]
        change Function.update
            (Function.update (Function.update S .hold hold) .hold [])
            .inRight _ = _
        rw [Function.update_idem]
        simp
      exact congrArg (fun s => some (⟨some .emit, v', s⟩ : C)) hstk



theorem initList_eq (w : List alphabet) :
    initList (simMachine tm) w =
      ⟨some .rev, initialVar, (initList (simMachine tm) w).stk⟩ := by
  rw [cfg_eta (initList (simMachine tm) w), initList_l, initList_var]
  rfl

/-- After `2 * |w| + 2` steps the simulator sits at `initSim` with empty
`src`/`hold` and `inRight` holding `encList (encFintype alphabet) w`. -/
theorem transcode_reaches_initSim (w : List alphabet) :
    ∃ v',
      (flip bind (simMachine tm).step)^[2 * w.length + 2]
        (some (initList (simMachine tm) w)) =
        some ⟨some .initSim, v',
          Function.update
            (Function.update (Function.update (initList (simMachine tm) w).stk .src [])
              .hold [])
            .inRight ((encList (encFintype alphabet) w).map some)⟩ := by
  set S0 : (s : Stack k) → List (stackΓ k alphabet s) :=
    (initList (simMachine tm) w).stk
  have hinit := initList_eq (tm := tm) w
  obtain ⟨v1, hrev⟩ := reaches_rev (tm := tm) w initialVar S0 (initList_src (tm := tm) w)
  have hrev' :
      (flip bind (simMachine tm).step)^[w.length]
        (some (initList (simMachine tm) w)) =
        some ⟨some .rev, v1,
          Function.update (Function.update S0 .src []) .hold
            (w.reverse ++ S0 .hold)⟩ := by
    rw [hinit]
    exact hrev
  set Srev : (s : Stack k) → List (stackΓ k alphabet s) :=
    Function.update (Function.update S0 .src []) .hold (w.reverse ++ S0 .hold)
  have hsrc_rev : Srev .src = [] := by
    dsimp [Srev]
    erw [Function.update_of_ne (stack_src_ne_hold (k := k)), Function.update_self]
  have hhold_rev : Srev .hold = w.reverse := by
    dsimp [Srev]
    rw [Function.update_self]
    have : S0 .hold = [] := initList_hold (tm := tm) w
    simp [this]
  have hinR_rev : Srev .inRight = [] := by
    dsimp [Srev]
    erw [Function.update_of_ne (stack_inRight_ne_hold (k := k)),
      Function.update_of_ne (stack_inRight_ne_src (k := k))]
    exact initList_inRight (tm := tm) w
  have htoEmit :
      (flip bind (simMachine tm).step)^[w.length + 1]
        (some (initList (simMachine tm) w)) =
        some ⟨some .emit, { v1 with cur := none }, Srev⟩ := by
    rw [iterate_succ_right, hrev']
    exact step_rev_nil (tm := tm) v1 Srev hsrc_rev
  obtain ⟨v2, hemit⟩ :=
    reaches_emit (tm := tm) w.reverse ({ v1 with cur := none }) Srev hhold_rev
  have hemit' := hemit
  have htoEmitDone :
      (flip bind (simMachine tm).step)^[w.length + (w.length + 1)]
        (some (initList (simMachine tm) w)) =
        some ⟨some .emit, v2,
          Function.update (Function.update Srev .hold []) .inRight
            ((w.reverse.reverse.flatMap (symbolCode alphabet)).map some ++
              Srev .inRight)⟩ := by
    rw [Function.iterate_add_apply, htoEmit]
    simpa [List.length_reverse] using hemit'
  set Semit : (s : Stack k) → List (stackΓ k alphabet s) :=
    Function.update (Function.update Srev .hold []) .inRight
      ((w.reverse.reverse.flatMap (symbolCode alphabet)).map some ++ Srev .inRight)
  have hhold_emit : Semit .hold = [] := by
    dsimp [Semit]
    erw [Function.update_of_ne (stack_hold_ne_inRight (k := k)), Function.update_self]
  have hlen : 2 * w.length + 2 = (w.length + (w.length + 1)) + 1 := by omega
  refine ⟨{ v2 with cur := none }, ?_⟩
  rw [hlen, iterate_succ_right, htoEmitDone]
  have hbind' :
      (flip bind (simMachine tm).step)
        (some ⟨some .emit, v2,
          Function.update (Function.update Srev .hold []) .inRight
            ((w.reverse.reverse.flatMap (symbolCode alphabet)).map some ++
              Srev .inRight)⟩) =
        (simMachine tm).step ⟨some .emit, v2, Semit⟩ :=
    rfl
  have hnil := step_emit_nil (tm := tm) v2 Semit hhold_emit
  rw [hbind', hnil]
  have hstk :
      Semit =
        Function.update
          (Function.update (Function.update S0 .src []) .hold [])
          .inRight ((encList (encFintype alphabet) w).map some) := by
    dsimp [Semit]
    rw [hinR_rev, List.append_nil, List.reverse_reverse,
      encList_encFintype_eq_flatMap_symbolCode]
    dsimp [Srev]
    rw [Function.update_idem]
  let C := Turing.TM2.Cfg (stackΓ k alphabet) Lab (SimVar k State alphabet)
  exact congrArg (fun s => some (⟨some .initSim, { v2 with cur := none }, s⟩ : C)) hstk

/-! ### `initSim` matches `Cfg.init` of the encoded input -/

/-- Official stacks after transcode: empty `src`/`hold`, encoded bits on `inRight`. -/
noncomputable def transcodeStk (w : List alphabet) :
    (s : Stack k) → List (stackΓ k alphabet s) :=
  Function.update
    (Function.update (Function.update (initList (simMachine tm) w).stk .src [])
      .hold [])
    .inRight ((encList (encFintype alphabet) w).map some)

theorem transcodeStk_src (w : List alphabet) : transcodeStk (tm := tm) w .src = [] := by
  simp [transcodeStk, Function.update]

theorem transcodeStk_hold (w : List alphabet) : transcodeStk (tm := tm) w .hold = [] := by
  simp [transcodeStk, Function.update]

theorem transcodeStk_inRight (w : List alphabet) :
    transcodeStk (tm := tm) w .inRight =
      (encList (encFintype alphabet) w).map some := by
  simp [transcodeStk, Function.update]

theorem transcodeStk_inLeft (w : List alphabet) :
    transcodeStk (tm := tm) w .inLeft = [] := by
  simp [transcodeStk, Function.update, initList_inLeft]
  rfl

theorem transcodeStk_out (w : List alphabet) :
    transcodeStk (tm := tm) w .out = [] := by
  simp [transcodeStk, Function.update, initList_out]
  rfl

theorem transcodeStk_outWork (w : List alphabet) :
    transcodeStk (tm := tm) w .outWork = [] := by
  simp [transcodeStk, Function.update, initList_outWork]
  rfl

theorem transcodeStk_scratch (w : List alphabet) :
    transcodeStk (tm := tm) w .scratch = [] := by
  simp [transcodeStk, Function.update, initList_scratch]
  rfl

theorem transcodeStk_workL (w : List alphabet) (i : Fin k) :
    transcodeStk (tm := tm) w (.workL i) = [] := by
  simp [transcodeStk, Function.update, initList_workL]
  rfl

theorem transcodeStk_workR (w : List alphabet) (i : Fin k) :
    transcodeStk (tm := tm) w (.workR i) = [] := by
  simp [transcodeStk, Function.update, initList_workR]
  rfl

theorem stackTape_blank (head : ℤ) :
    stackTape [] [] head = fun _ => none := by
  funext p
  simp [stackTape]

/-- Registers after the `initSim` step on the transcoded stacks. -/
noncomputable def initSimVar (w : List alphabet) : SimVar k State alphabet where
  q := some tm.q₀
  bound :=
    if (encList (encFintype alphabet) w).isEmpty then .right else .mid
  cur := none
  bit := none
  inPeek := none
  heads := fun _ => none

theorem encList_encFintype_eq_nil {α : Type} [Fintype α] (w : List α) :
    encList (encFintype α) w = [] ↔ w = [] := by
  constructor
  · intro h
    have : w.length * encWordWidth α = 0 := by
      rw [← length_encList_encFintype, h, List.length_nil]
    have hW : encWordWidth α ≠ 0 := (encWordWidth_pos α).ne'
    rcases Nat.mul_eq_zero.mp this with h | h
    · exact List.eq_nil_of_length_eq_zero h
    · exact (hW h).elim
  · intro h
    simp [h]

theorem transcodeStk_inRight_head_isSome (w : List alphabet) :
    ((transcodeStk (tm := tm) w .inRight).head?.isSome) =
      !(encList (encFintype alphabet) w).isEmpty := by
  rw [transcodeStk_inRight]
  cases h : encList (encFintype alphabet) w <;> simp

theorem initSimVar_bound (w : List alphabet) :
    (initSimVar (tm := tm) w).bound =
      inputBoundOfPos (1 : Fin ((encList (encFintype alphabet) w).length + 2)) := by
  simp only [initSimVar, inputBoundOfPos_init]
  by_cases h : encList (encFintype alphabet) w = []
  · simp [h]
  · simp [h, List.isEmpty_iff]

theorem initSimVar_q (w : List alphabet) :
    (initSimVar (tm := tm) w).q = some tm.q₀ :=
  rfl

theorem step_initSim (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    (simMachine tm).step ⟨some .initSim, v, S⟩ =
      some ⟨some .sim,
        { q := some tm.q₀
          bound := if (S .inRight).head?.isSome then .mid else .right
          cur := none
          bit := none
          inPeek := none
          heads := fun _ => none },
        S⟩ := by
  simp [FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, program, simMachine,
    stmtInitSim]
  rfl

theorem step_initSim_transcode (w : List alphabet)
    (v : SimVar k State alphabet) :
    (simMachine tm).step ⟨some .initSim, v, transcodeStk (tm := tm) w⟩ =
      some ⟨some .sim, initSimVar (tm := tm) w, transcodeStk (tm := tm) w⟩ := by
  rw [step_initSim]
  apply congrArg some
  simp only [initSimVar]
  rw [transcodeStk_inRight_head_isSome]
  cases (encList (encFintype alphabet) w).isEmpty <;> simp
  all_goals
    rfl

/-- After transcode plus the `initSim` step, the simulator is at `sim`
with registers and stacks matching `Cfg.init tm.q₀` of the encoded word. -/
theorem transcode_reaches_sim (w : List alphabet) :
    (flip bind (simMachine tm).step)^[2 * w.length + 3]
      (some (initList (simMachine tm) w)) =
      some ⟨some .sim, initSimVar (tm := tm) w, transcodeStk (tm := tm) w⟩ := by
  have hlen : 2 * w.length + 3 = (2 * w.length + 2) + 1 := by omega
  rw [hlen, iterate_succ_right]
  obtain ⟨v', hv'⟩ := transcode_reaches_initSim (tm := tm) w
  rw [hv']
  have hbind :
      (flip bind (simMachine tm).step)
        (some ⟨some .initSim, v',
          Function.update
            (Function.update
              (Function.update (initList (simMachine tm) w).stk .src [])
              .hold [])
            .inRight ((encList (encFintype alphabet) w).map some)⟩) =
        (simMachine tm).step ⟨some .initSim, v', transcodeStk (tm := tm) w⟩ :=
    rfl
  rw [hbind]
  exact step_initSim_transcode (tm := tm) w v'

theorem transcodeStk_matches_inputLeft (w : List alphabet) :
    transcodeStk (tm := tm) w .inLeft =
      inputLeft (encList (encFintype alphabet) w)
        (1 : Fin ((encList (encFintype alphabet) w).length + 2)) := by
  rw [transcodeStk_inLeft, inputLeft_init]

theorem transcodeStk_matches_inputRight (w : List alphabet) :
    transcodeStk (tm := tm) w .inRight =
      inputRight (encList (encFintype alphabet) w)
        (1 : Fin ((encList (encFintype alphabet) w).length + 2)) := by
  rw [transcodeStk_inRight, inputRight_init]

theorem transcodeStk_matches_work (w : List alphabet) (i : Fin k) :
    stackTape (transcodeStk (tm := tm) w (.workL i))
      (transcodeStk (tm := tm) w (.workR i)) 0 =
      (Cfg.init (k := k) tm.q₀ (encList (encFintype alphabet) w)).workTapes i := by
  rw [transcodeStk_workL, transcodeStk_workR, stackTape_blank]
  rfl

theorem transcodeStk_matches_output (w : List alphabet) :
    transcodeStk (tm := tm) w .outWork =
      (Cfg.init (k := k) tm.q₀ (encList (encFintype alphabet) w)).output.map some := by
  rw [transcodeStk_outWork]
  rfl

/-! ### Simulation invariant and one `sim` step -/

theorem stack_inLeft_ne_inRight {k : ℕ} : Stack.inLeft (k := k) ≠ .inRight :=
  fun h => (by cases h)

theorem stack_inRight_ne_inLeft {k : ℕ} : Stack.inRight (k := k) ≠ .inLeft :=
  fun h => (by cases h)

theorem stack_workL_ne_workR {k : ℕ} {i j : Fin k} :
    Stack.workL i ≠ Stack.workR j :=
  fun h => (by cases h)

theorem stack_workR_ne_workL {k : ℕ} {i j : Fin k} :
    Stack.workR i ≠ Stack.workL j :=
  fun h => (by cases h)

theorem stack_workL_ne_workL_of_ne {k : ℕ} {i j : Fin k} (h : i ≠ j) :
    Stack.workL (k := k) i ≠ .workL j :=
  fun h' => h (by cases h'; rfl)

theorem stack_workR_ne_workR_of_ne {k : ℕ} {i j : Fin k} (h : i ≠ j) :
    Stack.workR (k := k) i ≠ .workR j :=
  fun h' => h (by cases h'; rfl)

theorem stack_inLeft_ne_outWork {k : ℕ} : Stack.inLeft (k := k) ≠ .outWork :=
  fun h => (by cases h)
theorem stack_inRight_ne_outWork {k : ℕ} : Stack.inRight (k := k) ≠ .outWork :=
  fun h => (by cases h)
theorem stack_src_ne_outWork {k : ℕ} : Stack.src (k := k) ≠ .outWork :=
  fun h => (by cases h)
theorem stack_hold_ne_outWork {k : ℕ} : Stack.hold (k := k) ≠ .outWork :=
  fun h => (by cases h)
theorem stack_out_ne_outWork {k : ℕ} : Stack.out (k := k) ≠ .outWork :=
  fun h => (by cases h)
theorem stack_scratch_ne_outWork {k : ℕ} : Stack.scratch (k := k) ≠ .outWork :=
  fun h => (by cases h)
theorem stack_workL_ne_outWork {k : ℕ} {i : Fin k} :
    Stack.workL i ≠ .outWork :=
  fun h => (by cases h)
theorem stack_workR_ne_outWork {k : ℕ} {i : Fin k} :
    Stack.workR i ≠ .outWork :=
  fun h => (by cases h)
theorem stack_src_ne_inLeft {k : ℕ} : Stack.src (k := k) ≠ .inLeft :=
  fun h => (by cases h)
theorem stack_hold_ne_inLeft {k : ℕ} : Stack.hold (k := k) ≠ .inLeft :=
  fun h => (by cases h)
theorem stack_out_ne_inLeft {k : ℕ} : Stack.out (k := k) ≠ .inLeft :=
  fun h => (by cases h)
theorem stack_outWork_ne_inLeft {k : ℕ} : Stack.outWork (k := k) ≠ .inLeft :=
  fun h => (by cases h)
theorem stack_scratch_ne_inLeft {k : ℕ} : Stack.scratch (k := k) ≠ .inLeft :=
  fun h => (by cases h)
theorem stack_workL_ne_inLeft {k : ℕ} {i : Fin k} :
    Stack.workL i ≠ .inLeft :=
  fun h => (by cases h)
theorem stack_workR_ne_inLeft {k : ℕ} {i : Fin k} :
    Stack.workR i ≠ .inLeft :=
  fun h => (by cases h)
theorem stack_out_ne_inRight {k : ℕ} : Stack.out (k := k) ≠ .inRight :=
  fun h => (by cases h)
theorem stack_outWork_ne_inRight {k : ℕ} : Stack.outWork (k := k) ≠ .inRight :=
  fun h => (by cases h)
theorem stack_scratch_ne_inRight {k : ℕ} : Stack.scratch (k := k) ≠ .inRight :=
  fun h => (by cases h)
theorem stack_workL_ne_inRight {k : ℕ} {i : Fin k} :
    Stack.workL i ≠ .inRight :=
  fun h => (by cases h)
theorem stack_workR_ne_inRight {k : ℕ} {i : Fin k} :
    Stack.workR i ≠ .inRight :=
  fun h => (by cases h)

theorem stack_src_ne_workL {k : ℕ} {i : Fin k} : Stack.src (k := k) ≠ .workL i :=
  fun h => (by cases h)
theorem stack_src_ne_workR {k : ℕ} {i : Fin k} : Stack.src (k := k) ≠ .workR i :=
  fun h => (by cases h)
theorem stack_hold_ne_workL {k : ℕ} {i : Fin k} : Stack.hold (k := k) ≠ .workL i :=
  fun h => (by cases h)
theorem stack_hold_ne_workR {k : ℕ} {i : Fin k} : Stack.hold (k := k) ≠ .workR i :=
  fun h => (by cases h)
theorem stack_out_ne_workL {k : ℕ} {i : Fin k} : Stack.out (k := k) ≠ .workL i :=
  fun h => (by cases h)
theorem stack_out_ne_workR {k : ℕ} {i : Fin k} : Stack.out (k := k) ≠ .workR i :=
  fun h => (by cases h)
theorem stack_inLeft_ne_workL {k : ℕ} {i : Fin k} : Stack.inLeft (k := k) ≠ .workL i :=
  fun h => (by cases h)
theorem stack_inLeft_ne_workR {k : ℕ} {i : Fin k} : Stack.inLeft (k := k) ≠ .workR i :=
  fun h => (by cases h)
theorem stack_inRight_ne_workL {k : ℕ} {i : Fin k} : Stack.inRight (k := k) ≠ .workL i :=
  fun h => (by cases h)
theorem stack_inRight_ne_workR {k : ℕ} {i : Fin k} : Stack.inRight (k := k) ≠ .workR i :=
  fun h => (by cases h)
theorem stack_outWork_ne_workL {k : ℕ} {i : Fin k} : Stack.outWork (k := k) ≠ .workL i :=
  fun h => (by cases h)
theorem stack_outWork_ne_workR {k : ℕ} {i : Fin k} : Stack.outWork (k := k) ≠ .workR i :=
  fun h => (by cases h)
theorem stack_scratch_ne_workL {k : ℕ} {i : Fin k} : Stack.scratch (k := k) ≠ .workL i :=
  fun h => (by cases h)
theorem stack_scratch_ne_workR {k : ℕ} {i : Fin k} : Stack.scratch (k := k) ≠ .workR i :=
  fun h => (by cases h)

/-- The simulator stacks and registers represent a cslib configuration of the
encoded input. Work-tape head positions are a ghost component recovered
from `cfg.workTapePos`. -/
structure Simulates (input : List Bool)
    (cfg : Cfg k Bool State input)
    (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) : Prop where
  q : v.q = cfg.state
  bound : v.bound = inputBoundOfPos cfg.inputPos
  inLeft : S .inLeft = inputLeft input cfg.inputPos
  inRight : S .inRight = inputRight input cfg.inputPos
  work : ∀ i, stackTape (S (.workL i)) (S (.workR i)) (cfg.workTapePos i) =
    cfg.workTapes i
  outWork : S .outWork = cfg.output.reverse.map some
  src : S .src = []
  hold : S .hold = []
  out : S .out = []
  scratch : S .scratch = []

theorem simulates_init (w : List alphabet) :
    Simulates (encList (encFintype alphabet) w)
      (Cfg.init (k := k) tm.q₀ (encList (encFintype alphabet) w))
      (initSimVar (tm := tm) w) (transcodeStk (tm := tm) w) where
  q := rfl
  bound := initSimVar_bound (tm := tm) w
  inLeft := transcodeStk_matches_inputLeft (tm := tm) w
  inRight := transcodeStk_matches_inputRight (tm := tm) w
  work := transcodeStk_matches_work (tm := tm) w
  outWork := by
    rw [transcodeStk_outWork]
    rfl
  src := transcodeStk_src (tm := tm) w
  hold := transcodeStk_hold (tm := tm) w
  out := transcodeStk_out (tm := tm) w
  scratch := transcodeStk_scratch (tm := tm) w

theorem stepAux_stmtPeekWorks (n : ℕ) (hn : n ≤ k)
    (cont : SimStmt k State alphabet) (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    Turing.TM2.stepAux (stmtPeekWorks n cont) v S =
      Turing.TM2.stepAux cont
        { v with
          heads := fun i =>
            if i.val < n then (S (.workR i)).head?.join else v.heads i }
        S := by
  induction n generalizing v with
  | zero =>
      have hheads :
          (fun i : Fin k =>
            if i.val < 0 then (S (.workR i)).head?.join else v.heads i) =
            v.heads := by
        funext i
        simp
      simp only [stmtPeekWorks]
      rw [hheads]
  | succ n ih =>
      have hn' : n ≤ k := Nat.le_of_succ_le hn
      have hlt : n < k := Nat.lt_of_succ_le hn
      simp only [stmtPeekWorks, show n < k from hlt, ↓reduceDIte]
      change Turing.TM2.stepAux (stmtPeekWorks n cont)
          { v with
            heads := Function.update v.heads ⟨n, hlt⟩
              (S (.workR ⟨n, hlt⟩)).head?.join } S = _
      rw [ih hn']
      set v1 : SimVar k State alphabet :=
        { v with
          heads := Function.update v.heads ⟨n, hlt⟩
            (S (.workR ⟨n, hlt⟩)).head?.join }
      have hheads :
          (fun i : Fin k =>
            if i.val < n then (S (.workR i)).head?.join else v1.heads i) =
            (fun i =>
              if i.val < n + 1 then (S (.workR i)).head?.join else v.heads i) := by
        funext i
        dsimp only [v1]
        by_cases hi : i.val < n
        · rw [if_pos hi, if_pos (Nat.lt_succ_of_lt hi)]
        · rw [if_neg hi]
          by_cases heq : i.val = n
          · have hi' : i = ⟨n, hlt⟩ := Fin.ext heq
            subst hi'
            rw [Function.update_self, if_pos (Nat.lt_succ_self n)]
          · rw [if_neg (show ¬ i.val < n + 1 by omega), Function.update_of_ne]
            exact fun h => heq (by cases h; rfl)
      simp only [v1] at hheads ⊢
      cases v
      simp [hheads]

theorem stepAux_stmtPeekHeads (cont : SimStmt k State alphabet)
    (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    Turing.TM2.stepAux (stmtPeekHeads cont) v S =
      Turing.TM2.stepAux cont
        { v with
          inPeek := inputPeek v.bound (S .inRight)
          heads := fun i => (S (.workR i)).head?.join }
        S := by
  simp only [stmtPeekHeads, Turing.TM2.stepAux]
  rw [stepAux_stmtPeekWorks k le_rfl]
  have hheads :
      (fun i : Fin k =>
        if i.val < k then (S (.workR i)).head?.join else v.heads i) =
        fun i => (S (.workR i)).head?.join := by
    funext i
    simp [i.isLt]
  dsimp
  simp [hheads, inputPeek]
  rfl

theorem stepAux_stmtWriteOutput (cont : SimStmt k State alphabet)
    (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    Turing.TM2.stepAux (stmtWriteOutput tm cont) v S =
      Turing.TM2.stepAux cont v
        (if (actionOf tm v).output.isSome then
          Function.update S .outWork
            (some ((actionOf tm v).output.getD false) :: S .outWork)
        else S) := by
  simp [stmtWriteOutput, Turing.TM2.stepAux]
  cases h : (actionOf tm v).output.isSome <;> simp [h]

theorem stepAux_stmtSetState (cont : SimStmt k State alphabet)
    (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    Turing.TM2.stepAux (stmtSetState tm cont) v S =
      Turing.TM2.stepAux cont { v with q := (actionOf tm v).state } S := by
  simp [stmtSetState, Turing.TM2.stepAux]

theorem option_join_head?_eq_headD {α : Type*} (l : List (Option α)) :
    l.head?.join = l.headD none := by
  cases l <;> simp

theorem update_inLeft_inRight_eq_self
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    Function.update (Function.update S .inLeft (S .inLeft)) .inRight (S .inRight) = S := by
  rw [Function.update_eq_self, Function.update_eq_self]

theorem update_inRight_of_nil
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (h : S .inRight = []) :
    Function.update S .inRight [] = S := by
  rw [← h, Function.update_eq_self]

theorem update_inLeft_nil_inRight
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (h : S .inLeft = []) :
    Function.update (Function.update S .inLeft []) .inRight (S .inRight) = S := by
  rw [← h, Function.update_eq_self, Function.update_eq_self]

theorem stepAux_stmtMoveInput (cont : SimStmt k State alphabet)
    (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    ∃ bit',
      Turing.TM2.stepAux (stmtMoveInput tm cont) v S =
        Turing.TM2.stepAux cont
          { v with
            bound := (moveInputStacks v.bound (S .inLeft) (S .inRight)
              (actionOf tm v).inputTape).1
            bit := bit' }
          (Function.update
            (Function.update S .inLeft
              (moveInputStacks v.bound (S .inLeft) (S .inRight)
                (actionOf tm v).inputTape).2.1)
            .inRight
            (moveInputStacks v.bound (S .inLeft) (S .inRight)
              (actionOf tm v).inputTape).2.2) := by
  set pr :=
    moveInputStacks v.bound (S .inLeft) (S .inRight) (actionOf tm v).inputTape
  have update_comm_LR (L R : List (Option Bool)) :
      Function.update (Function.update S .inRight R) .inLeft L =
        Function.update (Function.update S .inLeft L) .inRight R :=
    Function.update_comm (stack_inRight_ne_inLeft (k := k)) R L S
  have head_isSome {l : List (Option Bool)} (h : l ≠ []) : l.head?.isSome = true := by
    cases l with
    | nil => exact (h rfl).elim
    | cons _ _ => simp
  -- Prove by computing both sides after rewriting `pr`.
  cases hb : v.bound with
  | left =>
      cases hd : (actionOf tm v).inputTape with
      | pos =>
          by_cases hr : S .inRight = []
          · have hpr : pr = (.right, S .inLeft, S .inRight) := by
              simp [pr, moveInputStacks, hb, hd, hr]
            refine ⟨some false, ?_⟩
            simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hr, hpr]
            rw [update_inRight_of_nil (k := k) (alphabet := alphabet) S hr]
          · have hpr : pr = (.mid, S .inLeft, S .inRight) := by
              simp [pr, moveInputStacks, hb, hd, hr]
            refine ⟨some true, ?_⟩
            simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hr, hpr,
              head_isSome hr, update_inLeft_inRight_eq_self]
            try rfl
      | zero =>
          have hpr : pr = (.left, S .inLeft, S .inRight) := by
            simp [pr, moveInputStacks, hb, hd]
          refine ⟨v.bit, ?_⟩
          simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hpr,
            update_inLeft_inRight_eq_self]
          try rfl
      | neg =>
          have hpr : pr = (.left, S .inLeft, S .inRight) := by
            simp [pr, moveInputStacks, hb, hd]
          refine ⟨v.bit, ?_⟩
          simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hpr,
            update_inLeft_inRight_eq_self]
          try rfl
  | right =>
      cases hd : (actionOf tm v).inputTape with
      | neg =>
          by_cases hl : S .inLeft = []
          · have hpr : pr = (.left, S .inLeft, S .inRight) := by
              simp [pr, moveInputStacks, hb, hd, hl]
            refine ⟨some false, ?_⟩
            simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hl, hpr]
            rw [update_inLeft_nil_inRight (k := k) (alphabet := alphabet) S hl]
          · have hpr : pr =
                (.mid, (S .inLeft).tail, (S .inLeft).headD none :: S .inRight) := by
              simp [pr, moveInputStacks, hb, hd, hl]
            refine ⟨(S .inLeft).head?.join, ?_⟩
            simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hl, hpr,
              option_join_head?_eq_headD, update_comm_LR]
            try rfl
      | zero =>
          have hpr : pr = (.right, S .inLeft, S .inRight) := by
            simp [pr, moveInputStacks, hb, hd]
          refine ⟨v.bit, ?_⟩
          simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hpr,
            update_inLeft_inRight_eq_self]
          try rfl
      | pos =>
          have hpr : pr = (.right, S .inLeft, S .inRight) := by
            simp [pr, moveInputStacks, hb, hd]
          refine ⟨v.bit, ?_⟩
          simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hpr,
            update_inLeft_inRight_eq_self]
          try rfl
  | mid =>
      cases hd : (actionOf tm v).inputTape with
      | zero =>
          have hpr : pr = (.mid, S .inLeft, S .inRight) := by
            simp [pr, moveInputStacks, hb, hd]
          refine ⟨v.bit, ?_⟩
          simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hpr,
            update_inLeft_inRight_eq_self]
          try rfl
      | pos =>
          by_cases ht : (S .inRight).tail = []
          · have hpr : pr =
                (.right, (S .inRight).headD none :: S .inLeft, []) := by
              simp [pr, moveInputStacks, hb, hd, ht]
            refine ⟨some false, ?_⟩
            simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, ht, hpr,
              option_join_head?_eq_headD, update_comm_LR]
            try rfl
          · have hpr : pr =
                (.mid, (S .inRight).headD none :: S .inLeft, (S .inRight).tail) := by
              simp [pr, moveInputStacks, hb, hd, ht]
            refine ⟨some true, ?_⟩
            have hlen : 1 < (S .inRight).length := by
              cases hR : S .inRight with
              | nil =>
                  simp [hR] at ht
              | cons _ xs =>
                  cases hxs : xs with
                  | nil => simp [hR, hxs] at ht
                  | cons _ _ => simp [hR, hxs]
            have his : (S .inRight)[1]?.isSome = true := by
              cases hR : S .inRight with
              | nil =>
                  simp [hR] at ht
              | cons _ xs =>
                  cases hxs : xs with
                  | nil => simp [hR, hxs] at ht
                  | cons _ _ => simp [hR, hxs]
            simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, ht, hpr,
              option_join_head?_eq_headD, update_comm_LR, hlen, his]
            try rfl
      | neg =>
          by_cases hl : S .inLeft = []
          · have hpr : pr = (.left, [], S .inRight) := by
              simp [pr, moveInputStacks, hb, hd, hl]
            refine ⟨some false, ?_⟩
            simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hl, hpr]
            rw [update_inLeft_nil_inRight (k := k) (alphabet := alphabet) S hl]
          · have hpr : pr =
                (.mid, (S .inLeft).tail, (S .inLeft).headD none :: S .inRight) := by
              simp [pr, moveInputStacks, hb, hd, hl]
            refine ⟨(S .inLeft).head?.join, ?_⟩
            simp [stmtMoveInput, Turing.TM2.stepAux, hb, hd, hl, hpr,
              option_join_head?_eq_headD, update_comm_LR]
            try rfl

theorem stepAux_stmtMoveWork (i : Fin k) (cont : SimStmt k State alphabet)
    (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    let pr := applyWork (S (.workL i)) (S (.workR i)) none
      ((actionOf tm v).workTapes i).2
    ∃ bit',
      Turing.TM2.stepAux (stmtMoveWork tm i cont) v S =
        Turing.TM2.stepAux cont { v with bit := bit' }
          (Function.update (Function.update S (.workL i) pr.1) (.workR i) pr.2) := by
  intro pr
  have comm (L R : List (Option Bool)) :
      Function.update (Function.update S (.workR i) R) (.workL i) L =
        Function.update (Function.update S (.workL i) L) (.workR i) R :=
    Function.update_comm (stack_workR_ne_workL (i := i) (j := i)) R L S
  cases hd : ((actionOf tm v).workTapes i).2 with
  | pos =>
      have hpr : pr = ((S (.workR i)).headD none :: S (.workL i), (S (.workR i)).tail) := by
        simp [pr, applyWork, hd]
      refine ⟨(S (.workR i)).head?.join, ?_⟩
      simp [stmtMoveWork, Turing.TM2.stepAux, hd, hpr, option_join_head?_eq_headD,
        comm]
      try rfl
  | neg =>
      have hpr : pr = ((S (.workL i)).tail, (S (.workL i)).headD none :: S (.workR i)) := by
        simp [pr, applyWork, hd]
      refine ⟨(S (.workL i)).head?.join, ?_⟩
      simp [stmtMoveWork, Turing.TM2.stepAux, hd, hpr, option_join_head?_eq_headD,
        comm]
      try rfl
  | zero =>
      have hpr : pr = (S (.workL i), S (.workR i)) := by
        simp [pr, applyWork, hd]
      refine ⟨v.bit, ?_⟩
      simp [stmtMoveWork, Turing.TM2.stepAux, hd, hpr, Function.update_eq_self]

theorem stepAux_stmtApplyWork (i : Fin k) (cont : SimStmt k State alphabet)
    (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    let pr := applyWork (S (.workL i)) (S (.workR i))
      ((actionOf tm v).workTapes i).1 ((actionOf tm v).workTapes i).2
    ∃ bit',
      Turing.TM2.stepAux (stmtApplyWork tm i cont) v S =
        Turing.TM2.stepAux cont { v with bit := bit' }
          (Function.update (Function.update S (.workL i) pr.1) (.workR i) pr.2) := by
  intro pr
  cases hw : ((actionOf tm v).workTapes i).1 with
  | none =>
      have hpr : pr = applyWork (S (.workL i)) (S (.workR i)) none
          ((actionOf tm v).workTapes i).2 := by
        simp [pr, hw]
      obtain ⟨bit', hmove⟩ := stepAux_stmtMoveWork (tm := tm) i cont v S
      refine ⟨bit', ?_⟩
      simp [stmtApplyWork, Turing.TM2.stepAux, hw, hpr]
      exact hmove
  | some s =>
      set S' : (stk : Stack k) → List (stackΓ k alphabet stk) :=
        Function.update S (.workR i) (s :: (S (.workR i)).tail)
      obtain ⟨bit', hmove⟩ := stepAux_stmtMoveWork (tm := tm) i cont v S'
      refine ⟨bit', ?_⟩
      simp [stmtApplyWork, Turing.TM2.stepAux, hw]
      have hpr : pr = applyWork (S' (.workL i)) (S' (.workR i)) none
          ((actionOf tm v).workTapes i).2 := by
        dsimp [S']
        simp [pr, hw, applyWork, Function.update_self]
        try erw [Function.update_of_ne (stack_workL_ne_workR (i := i) (j := i))]
        try rfl
      have hstk :
          Function.update (Function.update S' (.workL i) pr.1) (.workR i) pr.2 =
            Function.update (Function.update S (.workL i) pr.1) (.workR i) pr.2 := by
        dsimp [S']
        rw [Function.update_comm (stack_workR_ne_workL (i := i) (j := i)),
          Function.update_idem]
      rw [← hstk, hpr]
      exact hmove

/-- Apply the work-tape actions of `v` for indices `n-1, …, 0` (the same
order as `stmtApplyAllWork`). -/
noncomputable def applyWorksUpTo (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    ℕ → ((s : Stack k) → List (stackΓ k alphabet s))
  | 0 => S
  | n + 1 =>
      if h : n < k then
        let pr := applyWork (S (.workL ⟨n, h⟩)) (S (.workR ⟨n, h⟩))
          ((actionOf tm v).workTapes ⟨n, h⟩).1
          ((actionOf tm v).workTapes ⟨n, h⟩).2
        applyWorksUpTo v
          (Function.update (Function.update S (.workL ⟨n, h⟩) pr.1)
            (.workR ⟨n, h⟩) pr.2) n
      else
        applyWorksUpTo v S n

theorem actionOf_bit (v : SimVar k State alphabet) (b : Option Bool) :
    actionOf tm { v with bit := b } = actionOf tm v := by
  simp [actionOf]

theorem applyWorksUpTo_bit (v : SimVar k State alphabet) (b : Option Bool)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) :
    applyWorksUpTo (tm := tm) { v with bit := b } S n =
      applyWorksUpTo (tm := tm) v S n := by
  induction n generalizing S with
  | zero =>
      simp [applyWorksUpTo]
  | succ n ih =>
      simp [applyWorksUpTo, actionOf_bit (tm := tm) v b, ih]

theorem stepAux_stmtApplyAllWork (n : ℕ) (hn : n ≤ k)
    (cont : SimStmt k State alphabet) (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    ∃ bit',
      Turing.TM2.stepAux (stmtApplyAllWork tm n cont) v S =
        Turing.TM2.stepAux cont { v with bit := bit' }
          (applyWorksUpTo (tm := tm) v S n) := by
  induction n generalizing v S with
  | zero =>
      refine ⟨v.bit, ?_⟩
      simp [stmtApplyAllWork, applyWorksUpTo]
  | succ n ih =>
      have hn' : n ≤ k := Nat.le_of_succ_le hn
      have hlt : n < k := Nat.lt_of_succ_le hn
      simp [stmtApplyAllWork, show n < k from hlt, ↓reduceDIte]
      obtain ⟨bit0, h0⟩ :=
        stepAux_stmtApplyWork (tm := tm) ⟨n, hlt⟩ (stmtApplyAllWork tm n cont) v S
      rw [h0]
      obtain ⟨bit1, h1⟩ := ih hn' { v with bit := bit0 }
        (Function.update (Function.update S (.workL ⟨n, hlt⟩)
            (applyWork (S (.workL ⟨n, hlt⟩)) (S (.workR ⟨n, hlt⟩))
              ((actionOf tm v).workTapes ⟨n, hlt⟩).1
              ((actionOf tm v).workTapes ⟨n, hlt⟩).2).1)
          (.workR ⟨n, hlt⟩)
          (applyWork (S (.workL ⟨n, hlt⟩)) (S (.workR ⟨n, hlt⟩))
            ((actionOf tm v).workTapes ⟨n, hlt⟩).1
            ((actionOf tm v).workTapes ⟨n, hlt⟩).2).2)
      refine ⟨bit1, ?_⟩
      rw [h1, applyWorksUpTo_bit, applyWorksUpTo]
      simp [hlt]

/-- Registers after `stmtPeekHeads`. -/
def peekedVar (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    SimVar k State alphabet :=
  { v with
    inPeek := inputPeek v.bound (S .inRight)
    heads := fun i => (S (.workR i)).head?.join }

theorem peekedVar_q (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    (peekedVar v S).q = v.q :=
  rfl

theorem peekedVar_bound (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    (peekedVar v S).bound = v.bound :=
  rfl

theorem inputPeek_of_simulates {input : List Bool}
    {cfg : Cfg k Bool State input} {v : SimVar k State alphabet}
    {S : (s : Stack k) → List (stackΓ k alphabet s)}
    (h : Simulates input cfg v S) :
    inputPeek v.bound (S .inRight) = cfg.inputSymbol := by
  rw [h.bound, h.inRight]
  cases cfg
  exact inputPeek_eq_inputSymbol _ _ _ _ _ _

theorem heads_of_simulates {input : List Bool}
    {cfg : Cfg k Bool State input} {v : SimVar k State alphabet}
    {S : (s : Stack k) → List (stackΓ k alphabet s)}
    (h : Simulates input cfg v S) :
    (fun i : Fin k => (S (.workR i)).head?.join) = cfg.workTapeSymbols := by
  funext i
  have hw := h.work i
  have := stackTape_head (S (.workL i)) (S (.workR i)) (cfg.workTapePos i)
  rw [← this, hw]
  rfl

theorem actionOf_of_simulates {input : List Bool}
    {cfg : Cfg k Bool State input} {v : SimVar k State alphabet}
    {S : (s : Stack k) → List (stackΓ k alphabet s)}
    (h : Simulates input cfg v S) {q : State} (hq : v.q = some q) :
    actionOf tm (peekedVar v S) = tm.tr q cfg.inputSymbol cfg.workTapeSymbols := by
  simp [actionOf, peekedVar, hq, inputPeek_of_simulates h, heads_of_simulates h]

/-- Official stacks after writing the optional output symbol. -/
noncomputable def writeOutStk (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    (s : Stack k) → List (stackΓ k alphabet s) :=
  if (actionOf tm v).output.isSome then
    Function.update S .outWork
      (some ((actionOf tm v).output.getD false) :: S .outWork)
  else S

/-- Official stacks after the input-head move of `v`. -/
noncomputable def moveInputStk (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    (s : Stack k) → List (stackΓ k alphabet s) :=
  let pr := moveInputStacks v.bound (S .inLeft) (S .inRight) (actionOf tm v).inputTape
  Function.update (Function.update S .inLeft pr.2.1) .inRight pr.2.2

noncomputable def moveInputBound (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) : InputBound :=
  (moveInputStacks v.bound (S .inLeft) (S .inRight) (actionOf tm v).inputTape).1

/-- Stacks after a full live `sim` step, starting from already-peeked registers. -/
noncomputable def simStepStk (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    (s : Stack k) → List (stackΓ k alphabet s) :=
  applyWorksUpTo (tm := tm) v (moveInputStk (tm := tm) v (writeOutStk (tm := tm) v S)) k

theorem writeOutStk_outWork (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    {output : List Bool}
    (h : S .outWork = output.reverse.map some) :
    writeOutStk (tm := tm) v S .outWork =
      (output ++ (actionOf tm v).output.toList).reverse.map some := by
  dsimp [writeOutStk]
  cases ho : (actionOf tm v).output with
  | none =>
      simp [ho, h]
  | some b =>
      simp [ho, h, Function.update_self, List.reverse_append]

theorem actionOf_congr (v v' : SimVar k State alphabet)
    (hq : v'.q = v.q) (hp : v'.inPeek = v.inPeek) (hh : v'.heads = v.heads) :
    actionOf tm v' = actionOf tm v := by
  simp [actionOf, hq, hp, hh]

theorem applyWorksUpTo_congr (v v' : SimVar k State alphabet)
    (h : actionOf tm v = actionOf tm v')
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) :
    applyWorksUpTo (tm := tm) v S n = applyWorksUpTo (tm := tm) v' S n := by
  induction n generalizing S with
  | zero =>
      simp [applyWorksUpTo]
  | succ n ih =>
      simp [applyWorksUpTo, h, ih]

theorem writeOutStk_inLeft (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    writeOutStk (tm := tm) v S .inLeft = S .inLeft := by
  dsimp [writeOutStk]
  split_ifs
  · erw [Function.update_of_ne (stack_inLeft_ne_outWork (k := k))]
  · rfl

theorem writeOutStk_inRight (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    writeOutStk (tm := tm) v S .inRight = S .inRight := by
  dsimp [writeOutStk]
  split_ifs
  · erw [Function.update_of_ne (stack_inRight_ne_outWork (k := k))]
  · rfl

theorem writeOutStk_src (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    writeOutStk (tm := tm) v S .src = S .src := by
  dsimp [writeOutStk]
  split_ifs
  · erw [Function.update_of_ne (stack_src_ne_outWork (k := k))]
  · rfl

theorem writeOutStk_hold (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    writeOutStk (tm := tm) v S .hold = S .hold := by
  dsimp [writeOutStk]
  split_ifs
  · erw [Function.update_of_ne (stack_hold_ne_outWork (k := k))]
  · rfl

theorem writeOutStk_out (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    writeOutStk (tm := tm) v S .out = S .out := by
  dsimp [writeOutStk]
  split_ifs
  · erw [Function.update_of_ne (stack_out_ne_outWork (k := k))]
  · rfl

theorem writeOutStk_scratch (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    writeOutStk (tm := tm) v S .scratch = S .scratch := by
  dsimp [writeOutStk]
  split_ifs
  · erw [Function.update_of_ne (stack_scratch_ne_outWork (k := k))]
  · rfl

theorem writeOutStk_workL (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (i : Fin k) :
    writeOutStk (tm := tm) v S (.workL i) = S (.workL i) := by
  dsimp [writeOutStk]
  split_ifs
  · erw [Function.update_of_ne (stack_workL_ne_outWork (i := i))]
  · rfl

theorem writeOutStk_workR (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (i : Fin k) :
    writeOutStk (tm := tm) v S (.workR i) = S (.workR i) := by
  dsimp [writeOutStk]
  split_ifs
  · erw [Function.update_of_ne (stack_workR_ne_outWork (i := i))]
  · rfl

theorem moveInputStk_inLeft (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    moveInputStk (tm := tm) v S .inLeft =
      (moveInputStacks v.bound (S .inLeft) (S .inRight)
        (actionOf tm v).inputTape).2.1 := by
  dsimp [moveInputStk]
  erw [Function.update_of_ne (stack_inLeft_ne_inRight (k := k)), Function.update_self]

theorem moveInputStk_inRight (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    moveInputStk (tm := tm) v S .inRight =
      (moveInputStacks v.bound (S .inLeft) (S .inRight)
        (actionOf tm v).inputTape).2.2 := by
  dsimp [moveInputStk]
  erw [Function.update_self]

theorem moveInputStk_src (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    moveInputStk (tm := tm) v S .src = S .src := by
  dsimp [moveInputStk]
  erw [Function.update_of_ne (stack_src_ne_inRight (k := k)),
    Function.update_of_ne (stack_src_ne_inLeft (k := k))]

theorem moveInputStk_hold (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    moveInputStk (tm := tm) v S .hold = S .hold := by
  dsimp [moveInputStk]
  erw [Function.update_of_ne (stack_hold_ne_inRight (k := k)),
    Function.update_of_ne (stack_hold_ne_inLeft (k := k))]

theorem moveInputStk_out (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    moveInputStk (tm := tm) v S .out = S .out := by
  dsimp [moveInputStk]
  erw [Function.update_of_ne (stack_out_ne_inRight (k := k)),
    Function.update_of_ne (stack_out_ne_inLeft (k := k))]

theorem moveInputStk_outWork (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    moveInputStk (tm := tm) v S .outWork = S .outWork := by
  dsimp [moveInputStk]
  erw [Function.update_of_ne (stack_outWork_ne_inRight (k := k)),
    Function.update_of_ne (stack_outWork_ne_inLeft (k := k))]

theorem moveInputStk_scratch (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    moveInputStk (tm := tm) v S .scratch = S .scratch := by
  dsimp [moveInputStk]
  erw [Function.update_of_ne (stack_scratch_ne_inRight (k := k)),
    Function.update_of_ne (stack_scratch_ne_inLeft (k := k))]

theorem moveInputStk_workL (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (i : Fin k) :
    moveInputStk (tm := tm) v S (.workL i) = S (.workL i) := by
  dsimp [moveInputStk]
  erw [Function.update_of_ne (stack_workL_ne_inRight (i := i)),
    Function.update_of_ne (stack_workL_ne_inLeft (i := i))]

theorem moveInputStk_workR (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (i : Fin k) :
    moveInputStk (tm := tm) v S (.workR i) = S (.workR i) := by
  dsimp [moveInputStk]
  erw [Function.update_of_ne (stack_workR_ne_inRight (i := i)),
    Function.update_of_ne (stack_workR_ne_inLeft (i := i))]

theorem applyWorksUpTo_not_work (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ)
    (s : Stack k) (hs : ∀ i : Fin k, s ≠ .workL i ∧ s ≠ .workR i) :
    applyWorksUpTo (tm := tm) v S n s = S s := by
  induction n generalizing S with
  | zero =>
      simp [applyWorksUpTo]
  | succ n ih =>
      simp only [applyWorksUpTo]
      split_ifs with h
      · rw [ih]
        erw [Function.update_of_ne (hs ⟨n, h⟩).2,
          Function.update_of_ne (hs ⟨n, h⟩).1]
      · exact ih _

/-- The `stepAux` behaviour of one `sim` statement. -/
theorem stepAux_stmtSim (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    ∃ bit',
      Turing.TM2.stepAux (stmtSim tm) v S =
        if v.q.isSome then
          ⟨if (actionOf tm (peekedVar v S)).state.isNone then some Lab.extract
              else some Lab.sim,
            { peekedVar v S with
              q := (actionOf tm (peekedVar v S)).state,
              bound := moveInputBound (tm := tm) (peekedVar v S)
                (writeOutStk (tm := tm) (peekedVar v S) S),
              bit := bit' },
            simStepStk (tm := tm) (peekedVar v S) S⟩
        else
          ⟨some Lab.extract, peekedVar v S, S⟩ := by
  unfold stmtSim
  rw [stepAux_stmtPeekHeads]
  cases hq : v.q.isSome with
  | false =>
      refine ⟨v.bit, ?_⟩
      have hq1 : (peekedVar v S).q.isSome = false := by
        simpa [peekedVar] using hq
      simp [hq, hq1, Turing.TM2.stepAux, peekedVar]
  | true =>
      set v1 := peekedVar v S
      have hq1 : v1.q.isSome = true := by
        simpa [v1, peekedVar] using hq
      set contMove :=
        stmtMoveInput tm
          (stmtApplyAllWork tm k (stmtSetState tm
            (goto fun v => if v.q.isNone then Lab.extract else Lab.sim)))
      have hwrite :
          Turing.TM2.stepAux (stmtWriteOutput tm contMove) v1 S =
            Turing.TM2.stepAux contMove v1 (writeOutStk (tm := tm) v1 S) := by
        simpa [writeOutStk] using
          stepAux_stmtWriteOutput (tm := tm) contMove v1 S
      obtain ⟨bMove, hMove⟩ :=
        stepAux_stmtMoveInput (tm := tm)
          (stmtApplyAllWork tm k (stmtSetState tm
            (goto fun v => if v.q.isNone then Lab.extract else Lab.sim)))
          v1 (writeOutStk (tm := tm) v1 S)
      set S1 := writeOutStk (tm := tm) v1 S
      set pr := moveInputStacks v1.bound (S1 .inLeft) (S1 .inRight)
        (actionOf tm v1).inputTape
      set v2 : SimVar k State alphabet :=
        { v1 with bound := pr.1, bit := bMove }
      set S2 := Function.update (Function.update S1 .inLeft pr.2.1) .inRight pr.2.2
      have hS2 : S2 = moveInputStk (tm := tm) v1 S1 := rfl
      have hbound : pr.1 = moveInputBound (tm := tm) v1 S1 := rfl
      have hact : actionOf tm v2 = actionOf tm v1 := by
        simp [actionOf, v2]
      obtain ⟨bWork, hWork⟩ :=
        stepAux_stmtApplyAllWork (tm := tm) k le_rfl
          (stmtSetState tm
            (goto fun v => if v.q.isNone then Lab.extract else Lab.sim))
          v2 S2
      set S3 := applyWorksUpTo (tm := tm) v2 S2 k
      have hset :
          Turing.TM2.stepAux
            (stmtSetState tm
              (goto fun v => if v.q.isNone then Lab.extract else Lab.sim))
            { v2 with bit := bWork } S3 =
            Turing.TM2.stepAux
              (goto fun v => if v.q.isNone then Lab.extract else Lab.sim)
              { v2 with bit := bWork, q := (actionOf tm v2).state } S3 :=
        stepAux_stmtSetState (tm := tm)
          (goto fun v => if v.q.isNone then Lab.extract else Lab.sim)
          { v2 with bit := bWork } S3
      have hgoto :
          Turing.TM2.stepAux
            (goto fun v => if v.q.isNone then Lab.extract else Lab.sim)
            { v2 with bit := bWork, q := (actionOf tm v2).state } S3 =
            ⟨if (actionOf tm v2).state.isNone then some Lab.extract else some Lab.sim,
              { v2 with bit := bWork, q := (actionOf tm v2).state }, S3⟩ := by
        simp only [Turing.TM2.stepAux]
        cases hnone : (actionOf tm v2).state.isNone <;> simp [hnone]
      have hrun :
          Turing.TM2.stepAux
            (branch (fun v => v.q.isSome) (stmtWriteOutput tm contMove)
              (goto fun _ => Lab.extract))
            v1 S =
            ⟨if (actionOf tm v1).state.isNone then some Lab.extract else some Lab.sim,
              { v1 with
                q := (actionOf tm v1).state,
                bound := moveInputBound (tm := tm) v1 S1,
                bit := bWork },
              simStepStk (tm := tm) v1 S⟩ := by
        have hbr :
            Turing.TM2.stepAux
              (branch (fun v => v.q.isSome) (stmtWriteOutput tm contMove)
                (goto fun _ => Lab.extract))
              v1 S =
              Turing.TM2.stepAux (stmtWriteOutput tm contMove) v1 S := by
          simp [Turing.TM2.stepAux, hq1]
        have hWorks :
            applyWorksUpTo (tm := tm) v2 S2 k =
              applyWorksUpTo (tm := tm) v1 S2 k :=
          applyWorksUpTo_congr (tm := tm) v2 v1 hact S2 k
        calc
          Turing.TM2.stepAux
            (branch (fun v => v.q.isSome) (stmtWriteOutput tm contMove)
              (goto fun _ => Lab.extract))
            v1 S =
              Turing.TM2.stepAux (stmtWriteOutput tm contMove) v1 S := hbr
          _ = Turing.TM2.stepAux contMove v1 S1 := hwrite
          _ = Turing.TM2.stepAux
                (stmtApplyAllWork tm k (stmtSetState tm
                  (goto fun v => if v.q.isNone then Lab.extract else Lab.sim)))
                v2 S2 := hMove
          _ = Turing.TM2.stepAux
                (stmtSetState tm
                  (goto fun v => if v.q.isNone then Lab.extract else Lab.sim))
                { v2 with bit := bWork } S3 := hWork
          _ = Turing.TM2.stepAux
                (goto fun v => if v.q.isNone then Lab.extract else Lab.sim)
                { v2 with bit := bWork, q := (actionOf tm v2).state } S3 := hset
          _ = ⟨if (actionOf tm v2).state.isNone then some Lab.extract else some Lab.sim,
                { v2 with bit := bWork, q := (actionOf tm v2).state }, S3⟩ := hgoto
          _ = ⟨if (actionOf tm v1).state.isNone then some Lab.extract else some Lab.sim,
                { v1 with
                  q := (actionOf tm v1).state,
                  bound := moveInputBound (tm := tm) v1 S1,
                  bit := bWork },
                simStepStk (tm := tm) v1 S⟩ := by
            have hS3 : S3 = simStepStk (tm := tm) v1 S := by
              dsimp [S3, simStepStk]
              rw [hWorks, hS2]
            simp only [v2, hbound] at hact
            simp [hact, v2, hbound, hS3]
      refine ⟨bWork, ?_⟩
      simpa [v1, hq, hq1, peekedVar] using hrun

theorem step_sim (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    ∃ bit',
      (simMachine tm).step ⟨some .sim, v, S⟩ =
        some
          (if v.q.isSome then
            (⟨if (actionOf tm (peekedVar v S)).state.isNone then some Lab.extract
                else some Lab.sim,
              { peekedVar v S with
                q := (actionOf tm (peekedVar v S)).state,
                bound := moveInputBound (tm := tm) (peekedVar v S)
                  (writeOutStk (tm := tm) (peekedVar v S) S),
                bit := bit' },
              simStepStk (tm := tm) (peekedVar v S) S⟩ : (simMachine tm).Cfg)
          else
            (⟨some Lab.extract, peekedVar v S, S⟩ : (simMachine tm).Cfg)) := by
  obtain ⟨bit', h⟩ := stepAux_stmtSim (tm := tm) v S
  refine ⟨bit', ?_⟩
  change some (Turing.TM2.stepAux (stmtSim tm) v S : (simMachine tm).Cfg) = _
  exact congrArg some h

theorem applyWorksUpTo_src (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) :
    applyWorksUpTo (tm := tm) v S n .src = S .src :=
  applyWorksUpTo_not_work (tm := tm) v S n .src (fun i =>
    ⟨stack_src_ne_workL (i := i), stack_src_ne_workR (i := i)⟩)

theorem applyWorksUpTo_hold (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) :
    applyWorksUpTo (tm := tm) v S n .hold = S .hold :=
  applyWorksUpTo_not_work (tm := tm) v S n .hold (fun i =>
    ⟨stack_hold_ne_workL (i := i), stack_hold_ne_workR (i := i)⟩)

theorem applyWorksUpTo_out (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) :
    applyWorksUpTo (tm := tm) v S n .out = S .out :=
  applyWorksUpTo_not_work (tm := tm) v S n .out (fun i =>
    ⟨stack_out_ne_workL (i := i), stack_out_ne_workR (i := i)⟩)

theorem applyWorksUpTo_inLeft (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) :
    applyWorksUpTo (tm := tm) v S n .inLeft = S .inLeft :=
  applyWorksUpTo_not_work (tm := tm) v S n .inLeft (fun i =>
    ⟨stack_inLeft_ne_workL (i := i), stack_inLeft_ne_workR (i := i)⟩)

theorem applyWorksUpTo_inRight (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) :
    applyWorksUpTo (tm := tm) v S n .inRight = S .inRight :=
  applyWorksUpTo_not_work (tm := tm) v S n .inRight (fun i =>
    ⟨stack_inRight_ne_workL (i := i), stack_inRight_ne_workR (i := i)⟩)

theorem applyWorksUpTo_outWork (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) :
    applyWorksUpTo (tm := tm) v S n .outWork = S .outWork :=
  applyWorksUpTo_not_work (tm := tm) v S n .outWork (fun i =>
    ⟨stack_outWork_ne_workL (i := i), stack_outWork_ne_workR (i := i)⟩)

theorem applyWorksUpTo_scratch (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) :
    applyWorksUpTo (tm := tm) v S n .scratch = S .scratch :=
  applyWorksUpTo_not_work (tm := tm) v S n .scratch (fun i =>
    ⟨stack_scratch_ne_workL (i := i), stack_scratch_ne_workR (i := i)⟩)

/-- `applyWorksUpTo n` does not touch work tape `i` when `n ≤ i`. -/
theorem applyWorksUpTo_preserves_ge (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    ∀ n, ∀ (i : Fin k), n ≤ i.val →
      applyWorksUpTo (tm := tm) v S n (.workL i) = S (.workL i) ∧
        applyWorksUpTo (tm := tm) v S n (.workR i) = S (.workR i) := by
  intro n
  induction n generalizing S with
  | zero =>
      intro i hi
      simp [applyWorksUpTo]
  | succ n ih =>
      intro i hi
      -- n + 1 ≤ i.val, so n < k is not required if n ≥ k, but if n ≥ k the
      -- `if n < k` branch is skipped.
      simp only [applyWorksUpTo]
      split_ifs with hlt
      · have hne : i.val ≠ n := Ne.symm (Nat.ne_of_lt (Nat.lt_of_succ_le hi))
        set S' := Function.update (Function.update S (.workL ⟨n, hlt⟩)
            (applyWork (S (.workL ⟨n, hlt⟩)) (S (.workR ⟨n, hlt⟩))
              ((actionOf tm v).workTapes ⟨n, hlt⟩).1
              ((actionOf tm v).workTapes ⟨n, hlt⟩).2).1)
          (.workR ⟨n, hlt⟩)
          (applyWork (S (.workL ⟨n, hlt⟩)) (S (.workR ⟨n, hlt⟩))
            ((actionOf tm v).workTapes ⟨n, hlt⟩).1
            ((actionOf tm v).workTapes ⟨n, hlt⟩).2).2
        have hSL : S' (.workL i) = S (.workL i) := by
          dsimp [S']
          erw [Function.update_of_ne (stack_workL_ne_workR (i := i) (j := ⟨n, hlt⟩)),
            Function.update_of_ne (stack_workL_ne_workL_of_ne (fun h => hne (by cases h; rfl)))]
        have hSR : S' (.workR i) = S (.workR i) := by
          dsimp [S']
          erw [Function.update_of_ne (stack_workR_ne_workR_of_ne (fun h => hne (by cases h; rfl))),
            Function.update_of_ne (stack_workR_ne_workL (i := i) (j := ⟨n, hlt⟩))]
        have ih' := ih (S := S') i (Nat.le_of_succ_le hi)
        constructor
        · rw [ih'.1, hSL]
        · rw [ih'.2, hSR]
      · exact ih (S := S) i (Nat.le_of_succ_le hi)

/-- After applying tapes `n-1,…,0`, tape `i` (with `i.val < n`) holds the
`applyWork` result of the original stacks, and is not touched again. -/
theorem applyWorksUpTo_work_lt (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    : ∀ n, n ≤ k → ∀ (i : Fin k), i.val < n →
      applyWorksUpTo (tm := tm) v S n (.workL i) =
          (applyWork (S (.workL i)) (S (.workR i))
            ((actionOf tm v).workTapes i).1 ((actionOf tm v).workTapes i).2).1 ∧
        applyWorksUpTo (tm := tm) v S n (.workR i) =
          (applyWork (S (.workL i)) (S (.workR i))
            ((actionOf tm v).workTapes i).1 ((actionOf tm v).workTapes i).2).2 := by
  intro n hn
  induction n generalizing S with
  | zero =>
      intro i hi
      exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
      intro i hi
      have hlt : n < k := Nat.lt_of_succ_le hn
      have hn' : n ≤ k := Nat.le_of_succ_le hn
      simp only [applyWorksUpTo, hlt, ↓reduceDIte]
      set S' := Function.update (Function.update S (.workL ⟨n, hlt⟩)
          (applyWork (S (.workL ⟨n, hlt⟩)) (S (.workR ⟨n, hlt⟩))
            ((actionOf tm v).workTapes ⟨n, hlt⟩).1
            ((actionOf tm v).workTapes ⟨n, hlt⟩).2).1)
        (.workR ⟨n, hlt⟩)
        (applyWork (S (.workL ⟨n, hlt⟩)) (S (.workR ⟨n, hlt⟩))
          ((actionOf tm v).workTapes ⟨n, hlt⟩).1
          ((actionOf tm v).workTapes ⟨n, hlt⟩).2).2
      by_cases heq : i.val = n
      · have hi' : i = ⟨n, hlt⟩ := Fin.ext heq
        subst hi'
        have hkeep :=
          applyWorksUpTo_preserves_ge (tm := tm) v S' n ⟨n, hlt⟩ le_rfl
        constructor
        · rw [hkeep.1]
          dsimp [S']
          erw [Function.update_of_ne (stack_workL_ne_workR (i := ⟨n, hlt⟩) (j := ⟨n, hlt⟩)),
            Function.update_self]
        · rw [hkeep.2]
          dsimp [S']
          erw [Function.update_self]
      · have hi' : i.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq
        have hSL : S' (.workL i) = S (.workL i) := by
          dsimp [S']
          erw [Function.update_of_ne (stack_workL_ne_workR (i := i) (j := ⟨n, hlt⟩)),
            Function.update_of_ne (stack_workL_ne_workL_of_ne (fun h => heq (by cases h; rfl)))]
        have hSR : S' (.workR i) = S (.workR i) := by
          dsimp [S']
          erw [Function.update_of_ne (stack_workR_ne_workR_of_ne (fun h => heq (by cases h; rfl))),
            Function.update_of_ne (stack_workR_ne_workL (i := i) (j := ⟨n, hlt⟩))]
        have ih' := ih hn' (S := S') i hi'
        constructor
        · rw [ih'.1, hSL, hSR]
        · rw [ih'.2, hSL, hSR]

theorem applyWorksUpTo_work (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (i : Fin k) :
    applyWorksUpTo (tm := tm) v S k (.workL i) =
        (applyWork (S (.workL i)) (S (.workR i))
          ((actionOf tm v).workTapes i).1 ((actionOf tm v).workTapes i).2).1 ∧
      applyWorksUpTo (tm := tm) v S k (.workR i) =
        (applyWork (S (.workL i)) (S (.workR i))
          ((actionOf tm v).workTapes i).1 ((actionOf tm v).workTapes i).2).2 :=
  applyWorksUpTo_work_lt (tm := tm) v S k le_rfl i i.isLt

/-- One `sim` step of the FinTM2 is one `tm.step` of the cslib machine and
preserves `Simulates`. A halted configuration branches to `extract`. -/
theorem simulates_step {input : List Bool}
    {cfg : Cfg k Bool State input} {v : SimVar k State alphabet}
    {S : (s : Stack k) → List (stackΓ k alphabet s)}
    (h : Simulates input cfg v S) :
    if cfg.state.isSome then
      ∃ bit',
        let v' : SimVar k State alphabet :=
          { peekedVar v S with
            q := (tm.step cfg).state,
            bound := moveInputBound (tm := tm) (peekedVar v S)
              (writeOutStk (tm := tm) (peekedVar v S) S),
            bit := bit' }
        let S' := simStepStk (tm := tm) (peekedVar v S) S
        (simMachine tm).step ⟨some .sim, v, S⟩ =
            some (⟨if (tm.step cfg).state.isNone then some Lab.extract
                else some Lab.sim, v', S'⟩ : (simMachine tm).Cfg) ∧
          Simulates input (tm.step cfg) v' S'
    else
      (simMachine tm).step ⟨some .sim, v, S⟩ =
        some (⟨some Lab.extract, peekedVar v S, S⟩ : (simMachine tm).Cfg) := by
  obtain ⟨bit', hstep⟩ := step_sim (tm := tm) v S
  cases hst : cfg.state.isSome with
  | false =>
      have hq : v.q.isSome = false := by
        simpa [h.q] using hst
      simp [hq] at hstep ⊢
      exact hstep
  | true =>
      simp
      have hq : v.q.isSome = true := by
        simpa [h.q] using hst
      obtain ⟨q, hqcfg⟩ := Option.isSome_iff_exists.mp (by simpa using hst)
      have hqv : v.q = some q := by
        simpa [h.q] using hqcfg
      have hact : actionOf tm (peekedVar v S) =
          tm.tr q cfg.inputSymbol cfg.workTapeSymbols :=
        actionOf_of_simulates (tm := tm) h hqv
      have htm : tm.step cfg =
          (actionOf tm (peekedVar v S)).apply cfg := by
        rw [step_of_state (tm := tm) hqcfg, hact]
      simp [hq] at hstep
      refine ⟨bit', ?_⟩
      constructor
      · -- step equality: successor state of `actionOf` is `(tm.step cfg).state`
        have hst_eq : (actionOf tm (peekedVar v S)).state = (tm.step cfg).state := by
          rw [htm]; rfl
        rw [hstep, hst_eq]
      · -- invariant
        set v1 := peekedVar v S
        set S1 := writeOutStk (tm := tm) v1 S
        set S2 := moveInputStk (tm := tm) v1 S1
        set S' := simStepStk (tm := tm) v1 S
        set v' : SimVar k State alphabet :=
          { v1 with
            q := (tm.step cfg).state,
            bound := moveInputBound (tm := tm) v1 S1,
            bit := bit' }
        have hinL : S1 .inLeft = inputLeft input cfg.inputPos := by
          dsimp [S1]
          rw [writeOutStk_inLeft, h.inLeft]
        have hinR : S1 .inRight = inputRight input cfg.inputPos := by
          dsimp [S1]
          rw [writeOutStk_inRight, h.inRight]
        have hbd : v1.bound = inputBoundOfPos cfg.inputPos := by
          simpa [v1, peekedVar] using h.bound
        have hmove :=
          moveInputStacks_correct input cfg.inputPos (actionOf tm v1).inputTape
        have hmove' :
            moveInputStacks v1.bound (S1 .inLeft) (S1 .inRight)
              (actionOf tm v1).inputTape =
              (inputBoundOfPos (moveInputPos cfg.inputPos (actionOf tm v1).inputTape),
                inputLeft input (moveInputPos cfg.inputPos (actionOf tm v1).inputTape),
                inputRight input (moveInputPos cfg.inputPos (actionOf tm v1).inputTape)) := by
          rw [hbd, hinL, hinR, hmove]
        have hpos : (tm.step cfg).inputPos =
            moveInputPos cfg.inputPos (actionOf tm v1).inputTape := by
          rw [htm]; rfl
        constructor
        · -- q
          simp [v']
        · -- bound
          dsimp [v', moveInputBound]
          rw [hmove', hpos]
        · -- inLeft
          dsimp [S']
          unfold simStepStk
          rw [applyWorksUpTo_inLeft, moveInputStk_inLeft]
          -- reduce writeOut stacks to S1
          change (moveInputStacks v1.bound (S1 .inLeft) (S1 .inRight)
              (actionOf tm v1).inputTape).2.1 =
            inputLeft input (tm.step cfg).inputPos
          rw [hmove', hpos]
        · -- inRight
          dsimp [S']
          unfold simStepStk
          rw [applyWorksUpTo_inRight, moveInputStk_inRight]
          change (moveInputStacks v1.bound (S1 .inLeft) (S1 .inRight)
              (actionOf tm v1).inputTape).2.2 =
            inputRight input (tm.step cfg).inputPos
          rw [hmove', hpos]
        · -- work
          intro i
          have hwS2L : S2 (.workL i) = S (.workL i) := by
            dsimp [S2, S1]
            rw [moveInputStk_workL, writeOutStk_workL]
          have hwS2R : S2 (.workR i) = S (.workR i) := by
            dsimp [S2, S1]
            rw [moveInputStk_workR, writeOutStk_workR]
          have hW := applyWorksUpTo_work (tm := tm) v1 S2 i
          have hSL : S' (.workL i) =
              (applyWork (S (.workL i)) (S (.workR i))
                ((actionOf tm v1).workTapes i).1
                ((actionOf tm v1).workTapes i).2).1 := by
            dsimp [S']
            unfold simStepStk
            -- simStepStk v1 S = applyWorksUpTo v1 (moveInputStk v1 S1) k
            change applyWorksUpTo (tm := tm) v1 S2 k (.workL i) = _
            rw [hW.1, hwS2L, hwS2R]
          have hSR : S' (.workR i) =
              (applyWork (S (.workL i)) (S (.workR i))
                ((actionOf tm v1).workTapes i).1
                ((actionOf tm v1).workTapes i).2).2 := by
            dsimp [S']
            unfold simStepStk
            change applyWorksUpTo (tm := tm) v1 S2 k (.workR i) = _
            rw [hW.2, hwS2L, hwS2R]
          have hposW : (tm.step cfg).workTapePos i =
              cfg.workTapePos i + (((actionOf tm v1).workTapes i).2.cast : ℤ) := by
            rw [htm]; rfl
          have hstack :=
            stackTape_applyWork (S (.workL i)) (S (.workR i)) (cfg.workTapePos i)
              ((actionOf tm v1).workTapes i).1 ((actionOf tm v1).workTapes i).2
          have hnew :
              stackTape (S' (.workL i)) (S' (.workR i))
                ((tm.step cfg).workTapePos i) =
              (match ((actionOf tm v1).workTapes i).1 with
                | none => stackTape (S (.workL i)) (S (.workR i)) (cfg.workTapePos i)
                | some s =>
                    Function.update
                      (stackTape (S (.workL i)) (S (.workR i)) (cfg.workTapePos i))
                      (cfg.workTapePos i) s) := by
            rw [hSL, hSR, hposW]
            exact hstack
          -- A first-class function, so later equalities do not pick up a
          -- dependent `match` motive.
          let updated : Option (Option Bool) → (ℤ → Option Bool) :=
            fun wr =>
              match wr with
              | none => cfg.workTapes i
              | some s => Function.update (cfg.workTapes i) (cfg.workTapePos i) s
          have hstack' :
              stackTape (S' (.workL i)) (S' (.workR i))
                ((tm.step cfg).workTapePos i) =
                updated ((actionOf tm (peekedVar v S)).workTapes i).1 := by
            dsimp [updated, v1]
            rw [hnew, h.work i]
          have hstepW :
              (tm.step cfg).workTapes i =
                updated ((actionOf tm (peekedVar v S)).workTapes i).1 := by
            dsimp [updated]
            rw [step_workTapes_of_state (tm := tm) hqcfg, hact]
            funext x
            cases ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1 with
            | none => rfl
            | some s =>
                by_cases hx : x = cfg.workTapePos i <;> simp [Function.update, hx]
          exact hstack'.trans hstepW.symm
        · -- outWork
          have hout :
              S' .outWork =
                (cfg.output ++ (actionOf tm v1).output.toList).reverse.map some := by
            dsimp [S']
            unfold simStepStk
            rw [applyWorksUpTo_outWork, moveInputStk_outWork]
            exact writeOutStk_outWork (tm := tm) v1 S h.outWork
          have hout' : (tm.step cfg).output =
              cfg.output ++ (actionOf tm v1).output.toList := by
            rw [htm]; rfl
          rw [hout, hout']
        · -- src
          dsimp [S']
          unfold simStepStk
          rw [applyWorksUpTo_src, moveInputStk_src, writeOutStk_src, h.src]
        · -- hold
          dsimp [S']
          unfold simStepStk
          rw [applyWorksUpTo_hold, moveInputStk_hold, writeOutStk_hold, h.hold]
        · -- out
          dsimp [S']
          unfold simStepStk
          rw [applyWorksUpTo_out, moveInputStk_out, writeOutStk_out, h.out]
        · -- scratch
          dsimp [S']
          unfold simStepStk
          rw [applyWorksUpTo_scratch, moveInputStk_scratch, writeOutStk_scratch,
            h.scratch]

theorem stack_out_ne_scratch {k : ℕ} : Stack.out (k := k) ≠ .scratch :=
  fun h => (by cases h)
theorem stack_outWork_ne_scratch {k : ℕ} : Stack.outWork (k := k) ≠ .scratch :=
  fun h => (by cases h)

/-! ### Extract, clean, and halt -/

theorem step_extract_cons (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    (x : Option Bool) (xs : List (Option Bool)) (hout : S .outWork = x :: xs) :
    (simMachine tm).step ⟨some .extract, v, S⟩ =
      some ⟨some .extract, { v with bit := x },
        Function.update (Function.update S .outWork xs)
          .scratch (x :: S .scratch)⟩ := by
  simp [FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, program, simMachine,
    stmtExtract, hout, Function.update]
  rfl

theorem step_extract_nil (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (hout : S .outWork = []) :
    (simMachine tm).step ⟨some .extract, v, S⟩ =
      some ⟨some .clean, { v with bit := (S .scratch).head?.join },
        Function.update S .out
          ((S .scratch).head?.join.getD false :: S .out)⟩ := by
  simp [FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, program, simMachine,
    stmtExtract, hout, Function.update]
  rfl

theorem reaches_extract (ys : List (Option Bool)) (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (hout : S .outWork = ys) :
    ∃ v', (flip bind (simMachine tm).step)^[ys.length]
        (some ⟨some .extract, v, S⟩) =
      some ⟨some .extract, v',
        Function.update (Function.update S .outWork [])
          .scratch (ys.reverse ++ S .scratch)⟩ := by
  let C := Turing.TM2.Cfg (stackΓ k alphabet) Lab (SimVar k State alphabet)
  induction ys generalizing v S with
  | nil =>
      have houtW : Function.update S .outWork [] = S := by
        simp [hout]
      have hstk :
          Function.update (Function.update S .outWork []) .scratch (S .scratch) = S := by
        rw [houtW, Function.update_eq_self]
      refine ⟨v, ?_⟩
      change (some (⟨some .extract, v, S⟩ : C) : Option C) =
        some (⟨some .extract, v,
          Function.update (Function.update S .outWork [])
            .scratch ([] ++ S .scratch)⟩ : C)
      simp only [List.nil_append]
      exact congrArg (fun s => some (⟨some .extract, v, s⟩ : C)) hstk.symm
  | cons x xs ih =>
      have hstep := step_extract_cons (tm := tm) v S x xs hout
      have hbind :
          (flip bind (simMachine tm).step) (some ⟨some .extract, v, S⟩) =
            (simMachine tm).step ⟨some .extract, v, S⟩ :=
        rfl
      set T := Function.update S .outWork xs
      set S' := Function.update T .scratch (x :: S .scratch)
      have hout' : S' .outWork = xs := by
        dsimp [S', T]
        erw [Function.update_of_ne (stack_outWork_ne_scratch (k := k)),
          Function.update_self]
      rw [List.length_cons, iterate_succ_left, hbind, hstep]
      obtain ⟨v', hv'⟩ := ih ({ v with bit := x }) S' hout'
      refine ⟨v', ?_⟩
      erw [hv']
      have hscr : S' .scratch = x :: S .scratch := by
        dsimp [S']
        erw [Function.update_self]
      have hstk :
          Function.update (Function.update S' .outWork [])
              .scratch (xs.reverse ++ S' .scratch) =
            Function.update (Function.update S .outWork [])
              .scratch ((x :: xs).reverse ++ S .scratch) := by
        rw [hscr]
        have hcomm :
            Function.update (Function.update T .scratch (x :: S .scratch))
                .outWork [] =
              Function.update (Function.update T .outWork [])
                .scratch (x :: S .scratch) :=
          Function.update_comm (stack_scratch_ne_outWork (k := k)) _ _ _
        dsimp [S']
        rw [hcomm, Function.update_idem]
        change Function.update
            (Function.update (Function.update S .outWork xs) .outWork [])
            .scratch _ = _
        rw [Function.update_idem]
        simp [List.reverse_cons]
      exact congrArg (fun s => some (⟨some .extract, v', s⟩ : C)) hstk

/-- After reversing `outWork` onto `scratch` and writing the first bit to `out`,
the simulator is at `clean`. -/
theorem extract_reaches_clean (output : List Bool) (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    (houtW : S .outWork = output.reverse.map some)
    (hscr : S .scratch = []) (hout : S .out = []) :
    ∃ v',
      (flip bind (simMachine tm).step)^[output.length + 1]
        (some ⟨some .extract, v, S⟩) =
        some ⟨some .clean, v',
          Function.update
            (Function.update (Function.update S .outWork [])
              .scratch (output.map some))
            .out [output.head?.getD false]⟩ := by
  let C := Turing.TM2.Cfg (stackΓ k alphabet) Lab (SimVar k State alphabet)
  obtain ⟨v1, hrev⟩ := reaches_extract (tm := tm) (output.reverse.map some) v S houtW
  have hlen : (output.reverse.map some).length + 1 = output.length + 1 := by
    simp [List.length_reverse, List.length_map]
  rw [← hlen, iterate_succ_right, hrev]
  set S1 := Function.update (Function.update S .outWork [])
    .scratch ((output.reverse.map some).reverse ++ S .scratch)
  have hS1w : S1 .outWork = [] := by
    dsimp [S1]
    erw [Function.update_of_ne (stack_outWork_ne_scratch (k := k)),
      Function.update_self]
  have hS1s : S1 .scratch = output.map some := by
    dsimp [S1]
    erw [Function.update_self]
    simp [hscr, List.map_reverse]
  have hS1o : S1 .out = [] := by
    dsimp [S1]
    erw [Function.update_of_ne (stack_out_ne_scratch (k := k)),
      Function.update_of_ne (stack_out_ne_outWork (k := k))]
    exact hout
  have hscrArg : (output.reverse.map some).reverse ++ S .scratch = output.map some := by
    simp [hscr, List.map_reverse]
  have hS1eq : S1 =
      Function.update (Function.update S .outWork [])
        .scratch (output.map some) := by
    dsimp [S1]
    rw [hscrArg]
  have hstep := step_extract_nil (tm := tm) v1 S1 hS1w
  have hbit : (output.map some).head?.join.getD false = output.head?.getD false := by
    cases output <;> simp
  refine ⟨{ v1 with bit := (S1 .scratch).head?.join }, ?_⟩
  change (simMachine tm).step ⟨some .extract, v1, S1⟩ = _
  rw [hstep, hS1s, hS1o, hbit, hS1eq]
  rfl

theorem stepAux_popIf (stk : Stack k) (next : Lab)
    (cont : SimStmt k State alphabet) (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    Turing.TM2.stepAux (popIf stk next cont) v S =
      match S stk with
      | [] => Turing.TM2.stepAux cont { v with bit := some false } S
      | _ :: xs =>
          ⟨some next, { v with bit := some true }, Function.update S stk xs⟩ := by
  simp only [popIf, Turing.TM2.stepAux]
  cases hS : S stk with
  | nil =>
      simp [hS]
  | cons x xs =>
      simp [hS, Function.update]

/-- Work-tape stacks drained by `stmtCleanWorks n`, high index first. -/
def drainWork (n : ℕ) : List (Stack k) :=
  (List.range n).reverse.flatMap (fun i =>
    if h : i < k then [.workL ⟨i, h⟩, .workR ⟨i, h⟩] else [])

def drainFixed : List (Stack k) :=
  [.src, .hold, .inLeft, .inRight, .outWork, .scratch]

def drainList : List (Stack k) :=
  drainFixed (k := k) ++ drainWork (k := k) k

/-- Whether a drain stack is nonempty, as a `Bool` predicate for `List.find?`. -/
def drainNonempty (S : (s : Stack k) → List (stackΓ k alphabet s))
    (s : Stack k) : Bool :=
  !(S s).isEmpty


theorem drainWork_zero : drainWork (k := k) 0 = [] := by
  simp [drainWork]

theorem drainWork_succ (n : ℕ) :
    drainWork (k := k) (n + 1) =
      (if h : n < k then [.workL ⟨n, h⟩, .workR ⟨n, h⟩] else []) ++
        drainWork (k := k) n := by
  simp [drainWork, List.range_succ, List.reverse_cons, List.flatMap_append]

theorem mem_drainWork {n : ℕ} {s : Stack k} :
    s ∈ drainWork (k := k) n ↔
      ∃ (i : Fin k), i.val < n ∧ (s = .workL i ∨ s = .workR i) := by
  induction n with
  | zero =>
      simp [drainWork]
  | succ n ih =>
      rw [drainWork_succ, List.mem_append]
      constructor
      · intro h
        rcases h with h | h
        · split_ifs at h with hlt
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h
            · exact ⟨⟨n, hlt⟩, Nat.lt_succ_self n, Or.inl h⟩
            · exact ⟨⟨n, hlt⟩, Nat.lt_succ_self n, Or.inr h⟩
          · simp at h
        · obtain ⟨i, hi, hs⟩ := ih.mp h
          exact ⟨i, Nat.lt_succ_of_lt hi, hs⟩
      · rintro ⟨i, hi, hs⟩
        cases Nat.lt_succ_iff_lt_or_eq.mp hi with
        | inl hlt =>
            exact Or.inr (ih.mpr ⟨i, hlt, hs⟩)
        | inr heq =>
            have hlt : n < k := by
              cases heq
              exact i.isLt
            refine Or.inl ?_
            simp [hlt]
            cases heq
            rcases hs with hs | hs
            · exact Or.inl hs
            · exact Or.inr hs

theorem drainWork_succ_of_lt (n : ℕ) (hlt : n < k) :
    drainWork (k := k) (n + 1) =
      .workL ⟨n, hlt⟩ :: .workR ⟨n, hlt⟩ :: drainWork (k := k) n := by
  rw [drainWork_succ]
  simp [hlt]

theorem drainWork_succ_of_ge (n : ℕ) (hge : ¬ n < k) :
    drainWork (k := k) (n + 1) = drainWork (k := k) n := by
  rw [drainWork_succ]
  simp [hge]

theorem drainWork_nodup (n : ℕ) : (drainWork (k := k) n).Nodup := by
  induction n with
  | zero =>
      simp [drainWork]
  | succ n ih =>
      rw [drainWork_succ]
      split_ifs with hlt
      · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons]
        refine ⟨?_, ?_, ih⟩
        · intro h
          rcases h with h | h
          · exact stack_workL_ne_workR h
          · obtain ⟨i, hi, h'⟩ := mem_drainWork.mp h
            rcases h' with h' | h'
            · have : i.val = n := by cases h'; rfl
              omega
            · cases h'
        · intro hmem
          obtain ⟨i, hi, h⟩ := mem_drainWork.mp hmem
          rcases h with h | h
          · cases h
          · have : i.val = n := by cases h; rfl
            omega
      · exact ih

theorem drainFixed_nodup {k : ℕ} : (drainFixed (k := k)).Nodup := by
  unfold drainFixed
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
           fun h => (by cases h), fun h => (by cases h)⟩
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
           fun h => (by cases h)⟩
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact fun h => (by cases h)

theorem not_mem_drainWork_of_fixed {n : ℕ} {s : Stack k}
    (hs : s ∈ drainFixed (k := k)) : s ∉ drainWork (k := k) n := by
  intro h
  obtain ⟨i, _, hwr⟩ := mem_drainWork.mp h
  unfold drainFixed at hs
  simp at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hwr with hwr | hwr <;> cases hwr
  · rcases hwr with hwr | hwr <;> cases hwr
  · rcases hwr with hwr | hwr <;> cases hwr
  · rcases hwr with hwr | hwr <;> cases hwr
  · rcases hwr with hwr | hwr <;> cases hwr
  · rcases hwr with hwr | hwr <;> cases hwr

theorem drainList_nodup : (drainList (k := k)).Nodup := by
  unfold drainList
  exact List.Nodup.append drainFixed_nodup (drainWork_nodup (k := k) k)
    fun s hs => not_mem_drainWork_of_fixed (k := k) hs

theorem stepAux_stmtCleanWorks (n : ℕ) (hn : n ≤ k)
    (cont : SimStmt k State alphabet) (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    Turing.TM2.stepAux (stmtCleanWorks n cont) v S =
      match (drainWork (k := k) n).find? (drainNonempty (k := k) S) with
      | some s =>
          ⟨some Lab.clean, { v with bit := some true },
            Function.update S s (S s).tail⟩
      | none =>
          Turing.TM2.stepAux cont
            (if n = 0 then v else { v with bit := some false }) S := by
  induction n generalizing v S with
  | zero =>
      simp [stmtCleanWorks, drainWork]
  | succ n ih =>
      have hn' : n ≤ k := Nat.le_of_succ_le hn
      have hlt : n < k := Nat.lt_of_succ_le hn
      simp only [stmtCleanWorks, hlt, ↓reduceDIte]
      have hdw := drainWork_succ_of_lt (k := k) n hlt
      rw [stepAux_popIf]
      cases hL : S (.workL ⟨n, hlt⟩) with
      | cons x xs =>
          have hfind :
              (drainWork (k := k) (n + 1)).find?
                (drainNonempty (k := k) S) = some (.workL ⟨n, hlt⟩) := by
            simp [hdw, hL, drainNonempty]
          rw [hfind]
          simp [hL, List.tail_cons]
      | nil =>
          rw [stepAux_popIf]
          cases hR : S (.workR ⟨n, hlt⟩) with
          | cons y ys =>
              have hfind :
                  (drainWork (k := k) (n + 1)).find?
                    (drainNonempty (k := k) S) = some (.workR ⟨n, hlt⟩) := by
                simp [hdw, hL, hR, drainNonempty]
              rw [hfind]
              simp [hR, List.tail_cons]
          | nil =>
              have ih' := ih hn' { v with bit := some false } S
              have hfind :
                  (drainWork (k := k) (n + 1)).find?
                    (drainNonempty (k := k) S) =
                    (drainWork (k := k) n).find?
                      (drainNonempty (k := k) S) := by
                simp [hdw, hL, hR, drainNonempty]
              rw [ih', ← hfind]
              cases (drainWork (k := k) (n + 1)).find?
                  (drainNonempty (k := k) S) with
              | some s =>
                  simp
              | none =>
                  simp

theorem stepAux_stmtClean (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    Turing.TM2.stepAux stmtClean v S =
      match (drainList (k := k)).find? (drainNonempty (k := k) S) with
      | some s =>
          ⟨some Lab.clean, { v with bit := some true },
            Function.update S s (S s).tail⟩
      | none =>
          ⟨some Lab.finish, { v with bit := some false }, S⟩ := by
  unfold stmtClean drainList
  rw [stepAux_popIf]
  cases h0 : S .src with
  | cons x xs =>
      simp [drainFixed, h0, List.tail_cons, drainNonempty]
  | nil =>
      rw [stepAux_popIf]
      cases h1 : S .hold with
      | cons x xs =>
          simp [drainFixed, h0, h1, List.tail_cons, drainNonempty]
      | nil =>
          rw [stepAux_popIf]
          cases h2 : S .inLeft with
          | cons x xs =>
              simp [drainFixed, h0, h1, h2, List.tail_cons, drainNonempty]
          | nil =>
              rw [stepAux_popIf]
              cases h3 : S .inRight with
              | cons x xs =>
                  simp [drainFixed, h0, h1, h2, h3, List.tail_cons, drainNonempty]
              | nil =>
                  rw [stepAux_popIf]
                  cases h4 : S .outWork with
                  | cons x xs =>
                      simp [drainFixed, h0, h1, h2, h3, h4, List.tail_cons, drainNonempty]
                  | nil =>
                      rw [stepAux_popIf]
                      cases h5 : S .scratch with
                      | cons x xs =>
                          simp [drainFixed, h0, h1, h2, h3, h4, h5, List.tail_cons, drainNonempty]
                      | nil =>
                          have hw :=
                            stepAux_stmtCleanWorks (k := k) k le_rfl
                              (goto fun _ => Lab.finish)
                              { v with bit := some false } S
                          have hfind :
                              (drainFixed (k := k) ++ drainWork (k := k) k).find?
                                (drainNonempty (k := k) S) =
                                (drainWork (k := k) k).find?
                                  (drainNonempty (k := k) S) := by
                            simp [drainFixed, h0, h1, h2, h3, h4, h5, drainNonempty]
                          rw [hw, hfind]
                          cases (drainWork (k := k) k).find?
                              (drainNonempty (k := k) S) with
                          | some s =>
                              simp
                          | none =>
                              simp [Turing.TM2.stepAux]

theorem step_clean (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    (simMachine tm).step ⟨some .clean, v, S⟩ =
      some
        (match (drainList (k := k)).find? (drainNonempty (k := k) S) with
          | some s =>
              (⟨some Lab.clean, { v with bit := some true },
                Function.update S s (S s).tail⟩ : (simMachine tm).Cfg)
          | none =>
              (⟨some Lab.finish, { v with bit := some false }, S⟩ :
                (simMachine tm).Cfg)) := by
  have h := stepAux_stmtClean (k := k) v S
  simp only [FinTM2.step, Turing.TM2.step, program, simMachine]
  refine congrArg some ?_
  exact h

theorem step_finish (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    (simMachine tm).step ⟨some .finish, v, S⟩ =
      some (⟨none, initialVar, S⟩ : (simMachine tm).Cfg) := by
  simp [FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, program, simMachine]
  rfl

theorem not_mem_drain_out {k : ℕ} : Stack.out (k := k) ∉ drainList (k := k) := by
  intro h
  rw [drainList, List.mem_append] at h
  rcases h with h | h
  · unfold drainFixed at h
    simp at h
  · obtain ⟨i, _, hwr⟩ := mem_drainWork (k := k) (n := k) (s := .out) |>.mp h
    rcases hwr with hwr | hwr <;> cases hwr

theorem mem_drainList_of_ne_out {s : Stack k} (hs : s ≠ .out) :
    s ∈ drainList (k := k) := by
  cases s with
  | out =>
      exact (hs rfl).elim
  | src =>
      simp [drainList, drainFixed]
  | hold =>
      simp [drainList, drainFixed]
  | inLeft =>
      simp [drainList, drainFixed]
  | inRight =>
      simp [drainList, drainFixed]
  | outWork =>
      simp [drainList, drainFixed]
  | scratch =>
      simp [drainList, drainFixed]
  | workL i =>
      exact List.mem_append.mpr
        (Or.inr (mem_drainWork.mpr ⟨i, i.isLt, Or.inl rfl⟩))
  | workR i =>
      exact List.mem_append.mpr
        (Or.inr (mem_drainWork.mpr ⟨i, i.isLt, Or.inr rfl⟩))

/-- Combined length of every stack drained by `stmtClean`. -/
def drainLength (S : (s : Stack k) → List (stackΓ k alphabet s)) : ℕ :=
  ((drainList (k := k)).map (fun s => (S s).length)).sum

theorem drainLength_update_tail
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    {s : Stack k} (hs : s ∈ drainList (k := k))
    (hne : (S s).isEmpty = false) :
    drainLength (k := k) (Function.update S s (S s).tail) + 1 =
      drainLength (k := k) S := by
  set ls := (S s).length
  set lt := (S s).tail.length
  have htl : lt + 1 = ls := by
    cases hS : S s with
    | nil =>
        simp [hS] at hne
    | cons _ _ =>
        simp [lt, ls, hS]
  have hfun :
      (fun t : Stack k => (Function.update S s (S s).tail t).length) =
        fun t => if t = s then lt else (S t).length := by
    funext t
    by_cases ht : t = s
    · subst ht
      simp [Function.update, lt]
    · simp [Function.update, ht]
  have hsum :
      ∀ (l : List (Stack k)), s ∈ l → l.Nodup →
        (l.map (fun t => if t = s then lt else (S t).length)).sum + 1 =
          (l.map (fun t => (S t).length)).sum := by
    intro l hmem hdup
    induction l with
    | nil =>
        cases hmem
    | cons t ts ih =>
        simp at hmem
        rcases hmem with h | h
        · subst h
          simp only [List.map_cons, List.sum_cons, ite_true]
          have : s ∉ ts := (List.nodup_cons.mp hdup).1
          have hts :
              ts.map (fun u => if u = s then lt else (S u).length) =
                ts.map (fun u => (S u).length) := by
            apply List.map_congr_left
            intro u hu
            have : u ≠ s := fun hu' => this (hu' ▸ hu)
            simp [this]
          rw [hts]
          have htl' : lt + 1 = (S s).length := htl
          omega
        · have hne_t : t ≠ s := by
            intro ht
            subst ht
            exact (List.nodup_cons.mp hdup).1 h
          simp only [List.map_cons, List.sum_cons, hne_t, ite_false]
          have := ih h (List.nodup_cons.mp hdup).2
          omega
  simp only [drainLength, hfun]
  exact hsum (drainList (k := k)) hs drainList_nodup

theorem natList_sum_eq_zero_iff (l : List ℕ) : l.sum = 0 ↔ ∀ n ∈ l, n = 0 := by
  induction l with
  | nil =>
      simp
  | cons a l ih =>
      simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro h
        have ha : a = 0 := by omega
        have hl : l.sum = 0 := by omega
        exact ⟨ha, ih.mp hl⟩
      · intro h
        have hl : l.sum = 0 := ih.mpr h.2
        omega

theorem find?_drain_eq_none_iff
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    (drainList (k := k)).find? (drainNonempty (k := k) S) = none ↔
      drainLength (k := k) S = 0 := by
  constructor
  · intro hfind
    simp only [drainLength]
    apply (natList_sum_eq_zero_iff _).mpr
    intro n hn
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
    have hne : drainNonempty (k := k) S s = false := by
      have := List.find?_eq_none.mp hfind s hs
      simpa [Bool.not_eq_true] using this
    simp only [drainNonempty] at hne
    cases hS : S s with
    | nil =>
        simp
    | cons _ _ =>
        simp [hS] at hne
  · intro h0
    have hsum : ((drainList (k := k)).map (fun t => (S t).length)).sum = 0 := by
      simpa [drainLength] using h0
    have hall := (natList_sum_eq_zero_iff _).mp hsum
    apply List.find?_eq_none.mpr
    intro s hs
    have hlen0 : (S s).length = 0 :=
      hall _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
    cases hS : S s with
    | nil =>
        simp [drainNonempty, hS]
    | cons _ _ =>
        simp [hS] at hlen0

/-- After `drainLength S` clean steps, every drain stack is empty and `out` is unchanged. -/
theorem reaches_clean (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    ∃ v' S',
      (flip bind (simMachine tm).step)^[drainLength (k := k) S]
          (some ⟨some .clean, v, S⟩) =
        some ⟨some .clean, v', S'⟩ ∧
        (drainList (k := k)).find? (drainNonempty (k := k) S') = none ∧
        S' .out = S .out := by
  have hrec :
      ∀ n,
        ∀ (v : SimVar k State alphabet)
          (S : (s : Stack k) → List (stackΓ k alphabet s)),
          drainLength (k := k) S = n →
            ∃ v' S',
              (flip bind (simMachine tm).step)^[n]
                  (some ⟨some .clean, v, S⟩) =
                some ⟨some .clean, v', S'⟩ ∧
                (drainList (k := k)).find? (drainNonempty (k := k) S') = none ∧
                S' .out = S .out := by
    intro n
    refine Nat.strong_induction_on (motive := fun n =>
        ∀ (v : SimVar k State alphabet)
          (S : (s : Stack k) → List (stackΓ k alphabet s)),
          drainLength (k := k) S = n →
            ∃ v' S',
              (flip bind (simMachine tm).step)^[n]
                  (some ⟨some .clean, v, S⟩) =
                some ⟨some .clean, v', S'⟩ ∧
                (drainList (k := k)).find? (drainNonempty (k := k) S') = none ∧
                S' .out = S .out) n ?_
    intro n ih v S hn
    subst hn
    cases hfound : (drainList (k := k)).find? (drainNonempty (k := k) S) with
    | none =>
        have h0 : drainLength (k := k) S = 0 :=
          (find?_drain_eq_none_iff (k := k) S).mp hfound
        refine ⟨v, S, ?_, hfound, rfl⟩
        simp [h0]
    | some s =>
        have hmem : s ∈ drainList (k := k) :=
          List.mem_of_find?_eq_some hfound
        have hne : (S s).isEmpty = false := by
          have := List.find?_some hfound
          simp only [drainNonempty] at this
          simpa using this
        have hlen := drainLength_update_tail (k := k) S hmem hne
        have hstep :
            (simMachine tm).step ⟨some .clean, v, S⟩ =
              some (⟨some .clean, { v with bit := some true },
                Function.update S s (S s).tail⟩ : (simMachine tm).Cfg) := by
          rw [step_clean (tm := tm) v S, hfound]
          rfl
        have hbind :
            (flip bind (simMachine tm).step) (some ⟨some .clean, v, S⟩) =
              (simMachine tm).step ⟨some .clean, v, S⟩ :=
          rfl
        have hpos : drainLength (k := k) (Function.update S s (S s).tail) <
            drainLength (k := k) S := by
          omega
        obtain ⟨v', S', hv', hempty, hout⟩ :=
          ih _ hpos { v with bit := some true }
            (Function.update S s (S s).tail) rfl
        refine ⟨v', S', ?_, hempty, ?_⟩
        · have hsucc : drainLength (k := k) S =
              drainLength (k := k) (Function.update S s (S s).tail) + 1 := by
            omega
          erw [hsucc, iterate_succ_left, hbind, hstep, hv']
        · have hne_out : s ≠ .out := fun hs => not_mem_drain_out (hs ▸ hmem)
          rw [hout]
          erw [Function.update_of_ne hne_out.symm]
  exact hrec _ v S rfl

theorem step_clean_done (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    (hempty : (drainList (k := k)).find? (drainNonempty (k := k) S) = none) :
    (simMachine tm).step ⟨some .clean, v, S⟩ =
      some (⟨some .finish, { v with bit := some false }, S⟩ : (simMachine tm).Cfg) := by
  rw [step_clean (tm := tm) v S, hempty]
  rfl

theorem haltList_l (b : Bool) :
    (haltList M [b]).l = none := by
  simp [haltList, simMachine]

theorem haltList_var (b : Bool) :
    (haltList M [b]).var = initialVar := by
  simp [haltList, simMachine, initialVar]

theorem haltList_out (b : Bool) :
    (haltList M [b]).stk .out = [b] := by
  simp [haltList, simMachine]
  exact eq_mpr_self _ _

theorem haltList_of_ne_out (b : Bool) (s : Stack k) (hs : s ≠ .out) :
    (haltList M [b]).stk s = [] := by
  simp [haltList, simMachine, hs]

theorem haltList_eq (b : Bool)
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    (hout : S .out = [b])
    (hempty : ∀ s, s ≠ .out → S s = []) :
    (⟨none, initialVar, S⟩ : (simMachine tm).Cfg) = haltList M [b] := by
  rw [cfg_eta (haltList M [b]), haltList_l, haltList_var]
  refine congrArg (fun stk => (⟨none, initialVar, stk⟩ : (simMachine tm).Cfg)) ?_
  funext s
  by_cases hs : s = .out
  · subst hs
    rw [hout, haltList_out]
  · rw [hempty s hs]
    simp [haltList, simMachine, hs]

/-- From extract with the cslib output on `outWork`, the simulator drains every
non-output stack and halts at `haltList` of the first output bit (or `false`). -/
theorem extract_clean_reaches_haltList (output : List Bool)
    (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s))
    (houtW : S .outWork = output.reverse.map some)
    (hscr : S .scratch = []) (hout : S .out = []) :
    ∃ steps,
      steps = output.length + 1 +
          drainLength (k := k)
            (Function.update
              (Function.update (Function.update S .outWork [])
                .scratch (output.map some))
              .out [output.head?.getD false]) + 2 ∧
      (flip bind (simMachine tm).step)^[steps]
          (some ⟨some .extract, v, S⟩) =
        some (haltList M [output.head?.getD false]) := by
  obtain ⟨v1, hex⟩ :=
    extract_reaches_clean (tm := tm) output v S houtW hscr hout
  set S1 := Function.update
    (Function.update (Function.update S .outWork [])
      .scratch (output.map some))
    .out [output.head?.getD false]
  obtain ⟨v2, S2, hclean, hempty, hout2⟩ := reaches_clean (tm := tm) v1 S1
  have hfin := step_clean_done (tm := tm) v2 S2 hempty
  have hhalt := step_finish (tm := tm) { v2 with bit := some false } S2
  have hout2' : S2 .out = [output.head?.getD false] := by
    rw [hout2]
    change S1 .out = [output.head?.getD false]
    simp [S1, Function.update]
  have hempty2 : ∀ s, s ≠ .out → S2 s = [] := by
    intro s hs
    have hd := mem_drainList_of_ne_out (k := k) hs
    have hp : drainNonempty (k := k) S2 s = false := by
      have := List.find?_eq_none.mp hempty s hd
      simpa [Bool.not_eq_true] using this
    cases hS : S2 s with
    | nil =>
        rfl
    | cons _ _ =>
        have htrue : drainNonempty (k := k) S2 s = true := by
          simp [drainNonempty, hS, List.isEmpty]
        simp [htrue] at hp
  refine ⟨_, rfl, ?_⟩
  have hlen : output.length + 1 + drainLength (k := k) S1 + 2 =
      1 + (1 + (drainLength (k := k) S1 + (output.length + 1))) := by
    omega
  have hex' :
      (flip bind (simMachine tm).step)^[output.length + 1]
          (some (⟨some .extract, v, S⟩ : (simMachine tm).Cfg)) =
        some (⟨some .clean, v1, S1⟩ : (simMachine tm).Cfg) :=
    hex
  have hclean' :
      (flip bind (simMachine tm).step)^[drainLength (k := k) S1]
          (some (⟨some .clean, v1, S1⟩ : (simMachine tm).Cfg)) =
        some (⟨some .clean, v2, S2⟩ : (simMachine tm).Cfg) :=
    hclean
  set start := some (⟨some .extract, v, S⟩ : (simMachine tm).Cfg)
  have hsucc1 :
      (flip bind (simMachine tm).step)^[1 + (1 + (drainLength (k := k) S1 +
          (output.length + 1)))] start =
        (flip bind (simMachine tm).step)
          ((flip bind (simMachine tm).step)^[1 + (drainLength (k := k) S1 +
            (output.length + 1))] start) :=
    by
      rw [Nat.add_comm 1]
      exact iterate_succ_right _ _ _
  have hsucc2 :
      (flip bind (simMachine tm).step)^[1 + (drainLength (k := k) S1 +
          (output.length + 1))] start =
        (flip bind (simMachine tm).step)
          ((flip bind (simMachine tm).step)^[drainLength (k := k) S1 +
            (output.length + 1)] start) := by
      rw [Nat.add_comm 1]
      exact iterate_succ_right _ _ _
  have hadd :
      (flip bind (simMachine tm).step)^[drainLength (k := k) S1 +
          (output.length + 1)] start =
        (flip bind (simMachine tm).step)^[drainLength (k := k) S1]
          ((flip bind (simMachine tm).step)^[output.length + 1] start) :=
    Function.iterate_add_apply _ _ _ _
  have hstart : start = some (⟨some .extract, v, S⟩ : (simMachine tm).Cfg) := rfl
  erw [hlen, hsucc1, hsucc2, hadd, hex', hclean']
  have hbind1 :
      (flip bind (simMachine tm).step)
        (some (⟨some .clean, v2, S2⟩ : (simMachine tm).Cfg)) =
        (simMachine tm).step ⟨some .clean, v2, S2⟩ :=
    rfl
  erw [hbind1, hfin]
  have hbind2 :
      (flip bind (simMachine tm).step)
        (some (⟨some .finish, { v2 with bit := some false }, S2⟩ :
          (simMachine tm).Cfg)) =
        (simMachine tm).step ⟨some .finish, { v2 with bit := some false }, S2⟩ :=
    rfl
  erw [hbind2, hhalt]
  exact congrArg some
    (haltList_eq (tm := tm) (output.head?.getD false) S2 hout2' hempty2)


/-! ### Iterated simulation, first halt, and drain bounds -/

theorem runFrom_zero {input : List Bool} (cfg : Cfg k Bool State input) :
    tm.runFrom cfg 0 = cfg :=
  rfl

theorem runFrom_succ {input : List Bool} (cfg : Cfg k Bool State input) (t : ℕ) :
    tm.runFrom cfg (t + 1) = tm.step (tm.runFrom cfg t) := by
  simp [runFrom, Function.iterate_succ_apply']

theorem halted_of_runsInTime {input : List Bool} {t : ℕ}
    (h : tm.RunsInTime input t) :
    (tm.runFrom (tm.initCfg input) t).Halted :=
  h (MultiTapeNTM.ComputationPath.ofDeterministic tm input t) le_rfl

theorem simulates_peekedVar {input : List Bool}
    {cfg : Cfg k Bool State input} {v : SimVar k State alphabet}
    {S : (s : Stack k) → List (stackΓ k alphabet s)}
    (h : Simulates input cfg v S) :
    Simulates input cfg (peekedVar v S) S where
  q := by simpa [peekedVar_q] using h.q
  bound := by simpa [peekedVar_bound] using h.bound
  inLeft := h.inLeft
  inRight := h.inRight
  work := h.work
  outWork := h.outWork
  src := h.src
  hold := h.hold
  out := h.out
  scratch := h.scratch

theorem exists_first_halt {input : List Bool} {t : ℕ}
    (h : (tm.runFrom (Cfg.init tm.q₀ input) t).state = none) :
    ∃ τ ≤ t,
      (tm.runFrom (Cfg.init tm.q₀ input) τ).state = none ∧
        ∀ i < τ, (tm.runFrom (Cfg.init tm.q₀ input) i).state.isSome := by
  let P : ℕ → Prop :=
    fun i => (tm.runFrom (Cfg.init tm.q₀ input) i).state = none
  have hex : ∃ n, P n := ⟨t, h⟩
  let τ := Nat.find hex
  have hP : P τ := Nat.find_spec hex
  have hle : τ ≤ t := Nat.find_min' hex h
  refine ⟨τ, hle, hP, ?_⟩
  intro i hi
  have hnot : ¬ P i := Nat.find_min hex hi
  cases hs : (tm.runFrom (Cfg.init tm.q₀ input) i).state with
  | none =>
      exact (hnot hs).elim
  | some _ =>
      simp [hs]

theorem length_inputLeft_add_inputRight (input : List Bool)
    (pos : Fin (input.length + 2)) :
    (inputLeft input pos).length + (inputRight input pos).length =
      input.length := by
  unfold inputLeft inputRight
  by_cases h0 : pos.val = 0
  · simp [h0]
  · by_cases h1 : pos.val = input.length + 1
    · have hpos : pos.val - 1 = input.length := by omega
      simp [h0, h1, hpos]
    · have htake : (input.take (pos.val - 1)).length = pos.val - 1 :=
        List.length_take_of_le (by omega)
      simp [h0, h1, htake, List.length_drop]
      omega

theorem length_applyWork (left right : List (Option Bool))
    (wr : Option (Option Bool)) (dir : SignType) :
    (applyWork left right wr dir).1.length +
        (applyWork left right wr dir).2.length ≤
      left.length + right.length + 2 := by
  cases wr with
  | none =>
      cases dir with
      | zero =>
          simp [applyWork]
      | pos =>
          cases right <;> (simp [applyWork]; try omega)
      | neg =>
          cases left <;> (simp [applyWork]; try omega)
  | some _ =>
      cases dir with
      | zero =>
          cases right <;> (simp [applyWork]; try omega)
      | pos =>
          cases right <;> (simp [applyWork]; try omega)
      | neg =>
          cases left <;> cases right <;> (simp [applyWork]; try omega)

/-- Total length of the work-tape drain stacks. -/
def workDrain (S : (s : Stack k) → List (stackΓ k alphabet s)) : ℕ :=
  ((drainWork (k := k) k).map (fun s => (S s).length)).sum

theorem workDrain_eq_of_work (S S' : (s : Stack k) → List (stackΓ k alphabet s))
    (h : ∀ i : Fin k, S' (.workL i) = S (.workL i) ∧ S' (.workR i) = S (.workR i)) :
    workDrain (k := k) S' = workDrain (k := k) S := by
  unfold workDrain
  refine congrArg List.sum (List.map_congr_left ?_)
  intro s hs
  obtain ⟨i, -, h'⟩ := mem_drainWork.mp hs
  rcases h' with h' | h'
  · subst h'
    exact congrArg List.length (h i).1
  · subst h'
    exact congrArg List.length (h i).2

theorem workDrain_writeOutStk (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    workDrain (k := k) (writeOutStk (tm := tm) v S) =
      workDrain (k := k) S :=
  workDrain_eq_of_work _ _ fun i =>
    ⟨writeOutStk_workL (tm := tm) v S i, writeOutStk_workR (tm := tm) v S i⟩

theorem workDrain_moveInputStk (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    workDrain (k := k) (moveInputStk (tm := tm) v S) =
      workDrain (k := k) S :=
  workDrain_eq_of_work _ _ fun i =>
    ⟨moveInputStk_workL (tm := tm) v S i, moveInputStk_workR (tm := tm) v S i⟩

theorem workDrain_applyWorksUpTo_le (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) (n : ℕ) (hn : n ≤ k) :
    ((drainWork (k := k) n).map
        (fun s => (applyWorksUpTo (tm := tm) v S k s).length)).sum ≤
      ((drainWork (k := k) n).map (fun s => (S s).length)).sum + 2 * n := by
  induction n with
  | zero =>
      simp [drainWork]
  | succ n ih =>
      have hlt : n < k := Nat.lt_of_succ_le hn
      have hn' : n ≤ k := Nat.le_of_succ_le hn
      rw [drainWork_succ_of_lt (k := k) n hlt]
      simp only [List.map_cons, List.sum_cons]
      have hpair := applyWorksUpTo_work (tm := tm) v S ⟨n, hlt⟩
      have hlen := length_applyWork (S (.workL ⟨n, hlt⟩)) (S (.workR ⟨n, hlt⟩))
        ((actionOf tm v).workTapes ⟨n, hlt⟩).1
        ((actionOf tm v).workTapes ⟨n, hlt⟩).2
      have ih' := ih hn'
      rw [hpair.1, hpair.2]
      omega

theorem workDrain_applyWorksUpTo (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    workDrain (k := k) (applyWorksUpTo (tm := tm) v S k) ≤
      workDrain (k := k) S + 2 * k :=
  workDrain_applyWorksUpTo_le (tm := tm) v S k le_rfl

theorem workDrain_simStepStk (v : SimVar k State alphabet)
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    workDrain (k := k) (simStepStk (tm := tm) v S) ≤
      workDrain (k := k) S + 2 * k := by
  unfold simStepStk
  have h := workDrain_applyWorksUpTo (tm := tm) v
    (moveInputStk (tm := tm) v (writeOutStk (tm := tm) v S))
  rw [workDrain_moveInputStk, workDrain_writeOutStk] at h
  exact h

theorem workDrain_transcodeStk (w : List alphabet) :
    workDrain (k := k) (transcodeStk (tm := tm) w) = 0 := by
  unfold workDrain
  refine List.sum_eq_zero ?_
  intro n hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
  obtain ⟨i, -, h'⟩ := mem_drainWork.mp hs
  rcases h' with h' | h'
  · subst h'
    simp [transcodeStk_workL (tm := tm)]
  · subst h'
    simp [transcodeStk_workR (tm := tm)]

theorem length_sum_drainFixed
    (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    ((drainFixed (k := k)).map (fun s => (S s).length)).sum =
      (S .src).length + (S .hold).length + (S .inLeft).length +
        (S .inRight).length + (S .outWork).length + (S .scratch).length := by
  simp [drainFixed]
  ac_rfl

theorem drainLength_eq (S : (s : Stack k) → List (stackΓ k alphabet s)) :
    drainLength (k := k) S =
      (S .src).length + (S .hold).length + (S .inLeft).length +
        (S .inRight).length + (S .outWork).length + (S .scratch).length +
          workDrain (k := k) S := by
  unfold drainLength drainList workDrain
  simp [List.map_append, List.sum_append, length_sum_drainFixed]

theorem drainLength_after_extract {input : List Bool}
    {cfg : Cfg k Bool State input} {v : SimVar k State alphabet}
    {S : (s : Stack k) → List (stackΓ k alphabet s)}
    (h : Simulates input cfg v S) (output : List Bool)
    (houtW : S .outWork = output.reverse.map some) :
    drainLength (k := k)
        (Function.update
          (Function.update (Function.update S .outWork [])
            .scratch (output.map some))
          .out [output.head?.getD false]) =
      input.length + output.length + workDrain (k := k) S := by
  set S1 := Function.update
    (Function.update (Function.update S .outWork [])
      .scratch (output.map some))
    .out [output.head?.getD false]
  have hsrc : S1 .src = S .src := by
    simp [S1, Function.update, show Stack.src ≠ .out from
      fun h => (by cases h), show Stack.src ≠ .scratch from fun h => (by cases h),
      show Stack.src ≠ .outWork from fun h => (by cases h)]
  have hhold : S1 .hold = S .hold := by
    simp [S1, Function.update, show Stack.hold ≠ .out from fun h => (by cases h),
      show Stack.hold ≠ .scratch from fun h => (by cases h),
      show Stack.hold ≠ .outWork from fun h => (by cases h)]
  have hinL : S1 .inLeft = S .inLeft := by
    simp [S1, Function.update, show Stack.inLeft ≠ .out from fun h => (by cases h),
      show Stack.inLeft ≠ .scratch from fun h => (by cases h),
      show Stack.inLeft ≠ .outWork from fun h => (by cases h)]
  have hinR : S1 .inRight = S .inRight := by
    simp [S1, Function.update, show Stack.inRight ≠ .out from fun h => (by cases h),
      show Stack.inRight ≠ .scratch from fun h => (by cases h),
      show Stack.inRight ≠ .outWork from fun h => (by cases h)]
  have houtW1 : S1 .outWork = [] := by
    simp [S1, Function.update, show Stack.outWork ≠ .out from fun h => (by cases h),
      show Stack.outWork ≠ .scratch from fun h => (by cases h)]
  have hscr1 : S1 .scratch = output.map some := by
    simp [S1, Function.update, show Stack.scratch ≠ .out from fun h => (by cases h)]
  have hwork : workDrain (k := k) S1 = workDrain (k := k) S := by
    refine workDrain_eq_of_work _ _ fun i => ?_
    constructor <;>
      simp [S1, Function.update, show Stack.workL i ≠ .out from fun h => (by cases h),
        show Stack.workL i ≠ .scratch from fun h => (by cases h),
        show Stack.workL i ≠ .outWork from fun h => (by cases h),
        show Stack.workR i ≠ .out from fun h => (by cases h),
        show Stack.workR i ≠ .scratch from fun h => (by cases h),
        show Stack.workR i ≠ .outWork from fun h => (by cases h)]
  rw [drainLength_eq]
  rw [hsrc, hhold, hinL, hinR, houtW1, hscr1, hwork, h.src, h.hold]
  have hin : (S .inLeft).length + (S .inRight).length = input.length := by
    rw [h.inLeft, h.inRight, length_inputLeft_add_inputRight]
  simp [hin]

/-! ### Reaching extract after the first halt -/

theorem simulates_runFrom (w : List alphabet) (t : ℕ)
    (hlive : ∀ i < t,
      (tm.runFrom (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) i).state.isSome) :
    ∃ v S,
      (flip bind (simMachine tm).step)^[2 * w.length + 3 + t]
          (some (initList (simMachine tm) w)) =
        some (⟨if t = 0 then some Lab.sim
            else if (tm.runFrom
                (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) t).state.isNone
              then some Lab.extract
              else some Lab.sim, v, S⟩ : (simMachine tm).Cfg) ∧
        Simulates (encList (encFintype alphabet) w)
          (tm.runFrom (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) t) v S ∧
        workDrain (k := k) S ≤ 2 * k * t := by
  induction t with
  | zero =>
      refine ⟨initSimVar (tm := tm) w, transcodeStk (tm := tm) w, ?_,
        simulates_init (tm := tm) w, ?_⟩
      · have hif : (if (0 : ℕ) = 0 then some Lab.sim
            else if (tm.runFrom (Cfg.init tm.q₀
                (encList (encFintype alphabet) w)) 0).state.isNone
              then some Lab.extract else some Lab.sim) = some Lab.sim := rfl
        have hsteps : 2 * w.length + 3 + 0 = 2 * w.length + 3 := rfl
        erw [hsteps, hif]
        exact transcode_reaches_sim (tm := tm) w
      · simp [workDrain_transcodeStk (tm := tm)]
  | succ t ih =>
      have hlive' : ∀ i < t,
          (tm.runFrom (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) i).state.isSome :=
        fun i hi => hlive i (Nat.lt_trans hi (Nat.lt_succ_self _))
      have hlive_t :
          (tm.runFrom (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) t).state.isSome :=
        hlive t (Nat.lt_succ_self _)
      obtain ⟨v, S, hreach, hsim, hwork⟩ := ih hlive'
      have hlen : 2 * w.length + 3 + (t + 1) = (2 * w.length + 3 + t) + 1 := by
        omega
      have hnn :
          (tm.runFrom (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) t).state.isNone =
            false := by
        generalize hr : tm.runFrom
            (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) t = cfg0
        have hsome : cfg0.state.isSome = true := by
          simpa [hr.symm] using hlive_t
        cases hst : cfg0.state with
        | none =>
            simp [hst] at hsome
        | some _ =>
            simp [hst]
      have hlab :
          (if t = 0 then some Lab.sim
            else if (tm.runFrom
                (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) t).state.isNone
              then some Lab.extract
              else some Lab.sim) = some Lab.sim := by
        rw [hnn]
        by_cases h0 : t = 0 <;> simp [h0]
      have hstep := simulates_step (tm := tm) hsim
      rw [if_pos hlive_t] at hstep
      obtain ⟨bit', hst, hsim'⟩ := hstep
      let v' : SimVar k State alphabet :=
        { peekedVar v S with
          q := (tm.step (tm.runFrom (Cfg.init tm.q₀
              (encList (encFintype alphabet) w)) t)).state
          bound := moveInputBound (tm := tm) (peekedVar v S)
            (writeOutStk (tm := tm) (peekedVar v S) S)
          bit := bit' }
      refine ⟨v', simStepStk (tm := tm) (peekedVar v S) S, ?_, ?_, ?_⟩
      · rw [hlen]
        have hsucc :
            (flip bind (simMachine tm).step)^[(2 * w.length + 3 + t) + 1]
                (some (initList (simMachine tm) w)) =
              (flip bind (simMachine tm).step)
                ((flip bind (simMachine tm).step)^[2 * w.length + 3 + t]
                  (some (initList (simMachine tm) w))) :=
          iterate_succ_right _ _ _
        erw [hsucc, hreach, hlab]
        have hbind :
            (flip bind (simMachine tm).step)
              (some (⟨some Lab.sim, v, S⟩ : (simMachine tm).Cfg)) =
              (simMachine tm).step ⟨some Lab.sim, v, S⟩ :=
          rfl
        erw [hbind, hst]
        have hrw : tm.runFrom (Cfg.init tm.q₀
            (encList (encFintype alphabet) w)) (t + 1) =
            tm.step (tm.runFrom (Cfg.init tm.q₀
              (encList (encFintype alphabet) w)) t) :=
          runFrom_succ (tm := tm) _ _
        have hnz : t + 1 ≠ 0 := Nat.succ_ne_zero t
        erw [hrw]
        rfl
      · have : v' =
            { peekedVar v S with
              q := (tm.step (tm.runFrom (Cfg.init tm.q₀
                  (encList (encFintype alphabet) w)) t)).state
              bound := moveInputBound (tm := tm) (peekedVar v S)
                (writeOutStk (tm := tm) (peekedVar v S) S)
              bit := bit' } := rfl
        simpa [this, runFrom_succ] using hsim'
      · have hw' := workDrain_simStepStk (tm := tm) (peekedVar v S) S
        have h1 : workDrain (k := k)
            (simStepStk (tm := tm) (peekedVar v S) S) ≤
              2 * k * t + 2 * k :=
          hw'.trans (Nat.add_le_add_right hwork (2 * k))
        have h2 : 2 * k * t + 2 * k = 2 * k * (t + 1) := by
          simp [Nat.left_distrib]
        exact h2 ▸ h1

theorem reaches_extract_of_first_halt (w : List alphabet) (τ : ℕ)
    (hhalt : (tm.runFrom (Cfg.init tm.q₀
        (encList (encFintype alphabet) w)) τ).state = none)
    (hlive : ∀ i < τ,
      (tm.runFrom (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) i).state.isSome) :
    ∃ v S,
      (flip bind (simMachine tm).step)^[2 * w.length + 3 + τ + if τ = 0 then 1 else 0]
          (some (initList (simMachine tm) w)) =
        some (⟨some Lab.extract, v, S⟩ : (simMachine tm).Cfg) ∧
        Simulates (encList (encFintype alphabet) w)
          (tm.runFrom (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) τ) v S ∧
        workDrain (k := k) S ≤ 2 * k * τ := by
  obtain ⟨v, S, hreach, hsim, hwork⟩ := simulates_runFrom (tm := tm) w τ hlive
  by_cases hτ : τ = 0
  · subst hτ
    refine ⟨peekedVar v S, S, ?_, simulates_peekedVar hsim, by simpa using hwork⟩
    have hif : (if (0 : ℕ) = 0 then 1 else 0) = 1 := rfl
    rw [hif]
    have hlen : 2 * w.length + 3 + 0 + 1 = (2 * w.length + 3 + 0) + 1 := rfl
    rw [hlen]
    have hsucc :
        (flip bind (simMachine tm).step)^[(2 * w.length + 3 + 0) + 1]
            (some (initList (simMachine tm) w)) =
          (flip bind (simMachine tm).step)
            ((flip bind (simMachine tm).step)^[2 * w.length + 3 + 0]
              (some (initList (simMachine tm) w))) :=
      iterate_succ_right _ _ _
    have hstep := simulates_step (tm := tm) hsim
    have hnone : (tm.runFrom (Cfg.init tm.q₀
        (encList (encFintype alphabet) w)) 0).state.isSome = false := by
      generalize hr : tm.runFrom (Cfg.init tm.q₀
          (encList (encFintype alphabet) w)) 0 = cfg0
      have hn : cfg0.state = none := by
        rw [← hr]
        exact hhalt
      cases hs : cfg0.state with
      | none =>
          simp [hs]
      | some _ =>
          simp [hn] at hs
    simp only [hnone] at hstep
    have hlab0 :
        (if (0 : ℕ) = 0 then some Lab.sim
          else if (tm.runFrom (Cfg.init tm.q₀
              (encList (encFintype alphabet) w)) 0).state.isNone
            then some Lab.extract else some Lab.sim) = some Lab.sim :=
      rfl
    erw [hsucc, hreach, hlab0]
    have hbind :
        (flip bind (simMachine tm).step)
          (some (⟨some Lab.sim, v, S⟩ : (simMachine tm).Cfg)) =
          (simMachine tm).step ⟨some Lab.sim, v, S⟩ :=
      rfl
    erw [hbind, hstep]
  · have hpos : τ ≠ 0 := hτ
    simp only [hτ]
    have hnone_τ :
        (tm.runFrom (Cfg.init tm.q₀
            (encList (encFintype alphabet) w)) τ).state.isNone = true :=
      Option.isNone_iff_eq_none.mpr hhalt
    have hlab :
        (if τ = 0 then some Lab.sim
          else if (tm.runFrom (Cfg.init tm.q₀
              (encList (encFintype alphabet) w)) τ).state.isNone
            then some Lab.extract else some Lab.sim) = some Lab.extract := by
      simp only [hτ, hnone_τ, ↓reduceIte]
    refine ⟨v, S, ?_, hsim, hwork⟩
    erw [hreach, hlab]
    rfl

theorem extract_steps_le (w : List alphabet) (τ : ℕ)
    {v : SimVar k State alphabet}
    {S : (s : Stack k) → List (stackΓ k alphabet s)}
    {cfg : Cfg k Bool State (encList (encFintype alphabet) w)}
    (hsim : Simulates (encList (encFintype alphabet) w) cfg v S)
    (hwork : workDrain (k := k) S ≤ 2 * k * τ) :
    ∃ steps,
      (flip bind (simMachine tm).step)^[steps]
          (some (⟨some Lab.extract, v, S⟩ : (simMachine tm).Cfg)) =
        some (haltList (simMachine tm) [cfg.output.head?.getD false]) ∧
        steps ≤ (encList (encFintype alphabet) w).length + 2 * k * τ +
          2 * cfg.output.length + 3 := by
  obtain ⟨steps, hsteps, hreach⟩ :=
    extract_clean_reaches_haltList (tm := tm) cfg.output v S hsim.outWork
      hsim.scratch hsim.out
  refine ⟨steps, ?_, ?_⟩
  · convert hreach
  · have hd := drainLength_after_extract hsim cfg.output hsim.outWork
    rw [hsteps, hd]
    omega

theorem simMachine_reaches_haltList (w : List alphabet) (τ : ℕ)
    (hhalt : (tm.runFrom (Cfg.init tm.q₀
        (encList (encFintype alphabet) w)) τ).state = none)
    (hlive : ∀ i < τ,
      (tm.runFrom (Cfg.init tm.q₀ (encList (encFintype alphabet) w)) i).state.isSome) :
    ∃ steps,
      (flip bind (simMachine tm).step)^[steps]
          (some (initList (simMachine tm) w)) =
        some (haltList (simMachine tm)
          [(tm.runFrom (Cfg.init tm.q₀
              (encList (encFintype alphabet) w)) τ).output.head?.getD false]) ∧
        steps ≤ 2 * w.length + 4 + τ +
          (encList (encFintype alphabet) w).length + 2 * k * τ +
          2 * (tm.runFrom (Cfg.init tm.q₀
            (encList (encFintype alphabet) w)) τ).output.length + 3 := by
  obtain ⟨v, S, hto, hsim, hwork⟩ :=
    reaches_extract_of_first_halt (tm := tm) w τ hhalt hlive
  obtain ⟨steps, hreach, hle⟩ := extract_steps_le (tm := tm) w τ hsim hwork
  refine ⟨steps + (2 * w.length + 3 + τ + if τ = 0 then 1 else 0), ?_, ?_⟩
  · have hadd := Function.iterate_add_apply (flip bind (simMachine tm).step)
      steps (2 * w.length + 3 + τ + if τ = 0 then 1 else 0)
      (some (initList (simMachine tm) w))
    erw [hadd, hto, hreach]
  · have : (if τ = 0 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    omega


/-! ### Polynomial time bound and the main reverse-simulation theorem -/

/-- An explicit polynomial majorant for the simulator's step count, in the
official input length `n`: `9 + 2n + W n + (2k+3) t(W n)`, with `t`
replaced by its `polyBound_poly` majorant. -/
noncomputable def cslibToTM2TimePoly (W k : ℕ) {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) : Polynomial ℕ :=
  Polynomial.C 9 + Polynomial.C 2 * Polynomial.X +
    Polynomial.C W * Polynomial.X +
    Polynomial.C (2 * k + 3) *
      (polyBound_poly ht).comp (Polynomial.C W * Polynomial.X)

theorem cslibToTM2TimePoly_eval (W k : ℕ) {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (n : ℕ) :
    (cslibToTM2TimePoly W k ht).eval n =
      9 + 2 * n + W * n +
        (2 * k + 3) * (polyBound_poly ht).eval (W * n) := by
  simp [cslibToTM2TimePoly, Polynomial.eval_comp, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul]

theorem cslibToTM2TimePoly_majorize (W k : ℕ) {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (n : ℕ) :
    9 + 2 * n + W * n + (2 * k + 3) * t (W * n) ≤
      (cslibToTM2TimePoly W k ht).eval n := by
  rw [cslibToTM2TimePoly_eval]
  have hle : t (W * n) ≤ (polyBound_poly ht).eval (W * n) := by
    rw [polyBound_poly_eval]
    exact polyBound_le ht (W * n)
  simpa [Nat.add_comm] using
    (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * k + 3) hle)
      (9 + 2 * n + W * n))



theorem cslibToTM2_step_count_id (n W τ k : ℕ) :
    2 * n + 4 + τ + n * W + 2 * k * τ + 2 + 3 =
      9 + 2 * n + n * W + (2 * k * τ + τ) := by
  omega

theorem simMachine_evals (f : List alphabet → Bool) (tbound sbound : ℕ → ℕ)
    (ht : PolynomiallyBounded tbound)
    (htm : ∀ w, tm.ComputesInTimeAndSpace
        (encList (encFintype alphabet) w) (encBool (f w))
        (tbound (encList (encFintype alphabet) w).length)
        (sbound (encList (encFintype alphabet) w).length))
    (w : List alphabet) :
    ∃ steps,
      (flip bind (simMachine tm).step)^[steps]
          (some (initList (simMachine tm) w)) =
        some (haltList (simMachine tm) [f w]) ∧
        steps ≤ (cslibToTM2TimePoly (encWordWidth alphabet) k ht).eval w.length := by
  let input := encList (encFintype alphabet) w
  let n := w.length
  let W := encWordWidth alphabet
  have hN : input.length = n * W := length_encList_encFintype w
  have hcomp := htm w
  obtain ⟨u, hu, hout⟩ := hcomp.1
  have hhalt_t : (tm.runFrom (tm.initCfg input) (tbound input.length)).Halted :=
    halted_of_runsInTime (tm := tm) hcomp.2.1
  have hhalt' :
      (tm.runFrom (Cfg.init tm.q₀ input) (tbound input.length)).state = none := by
    simpa [Turing.MultiTapeNTM.initCfg, Cfg.Halted] using hhalt_t
  obtain ⟨τ, hτle, hhaltτ, hlive⟩ := exists_first_halt (tm := tm) hhalt'
  have houtτ :
      (tm.runFrom (Cfg.init tm.q₀ input) τ).output = encBool (f w) := by
    have hu' : (tm.runFrom (Cfg.init tm.q₀ input) u).state = none := by
      simpa [Turing.MultiTapeNTM.initCfg, Cfg.Halted] using hu
    have hτu : τ ≤ u := by
      by_contra hlt
      have hlt' : u < τ := Nat.lt_of_not_ge hlt
      generalize hr0 : tm.runFrom (Cfg.init tm.q₀ input) u = cfg0
      have hsome : cfg0.state.isSome = true := by
        rw [← hr0]
        exact hlive u hlt'
      have hn : cfg0.state = none := by
        rw [← hr0]
        exact hu'
      simp [hn] at hsome
    have hr := runFrom_eq_of_halt tm (Cfg.init tm.q₀ input) hτu
      (by simpa using hhaltτ)
    have hinit : tm.runFrom (Cfg.init tm.q₀ input) u =
        tm.runFrom (tm.initCfg input) u := by
      simp [Turing.MultiTapeNTM.initCfg]
    rw [← hr, hinit]
    exact hout
  obtain ⟨steps, hreach, hle⟩ :=
    simMachine_reaches_haltList (tm := tm) w τ hhaltτ hlive
  have hout_eq : (tm.runFrom (Cfg.init tm.q₀ input) τ).output = [f w] := by
    rw [houtτ]
    rfl
  have houtb :
      (tm.runFrom (Cfg.init tm.q₀ input) τ).output.head?.getD false = f w := by
    rw [hout_eq]
    rfl
  have houtlen :
      (tm.runFrom (Cfg.init tm.q₀ input) τ).output.length = 1 := by
    rw [hout_eq]
    rfl
  refine ⟨steps, ?_, ?_⟩
  · erw [houtb] at hreach
    exact hreach
  · have hle1 : steps ≤
        2 * n + 4 + τ + n * W + 2 * k * τ + 2 + 3 := by
      have hle' := hle
      rw [hN, houtlen] at hle'
      exact hle'
    have hτt : τ ≤ tbound (W * n) := by
      simpa [hN, Nat.mul_comm n W] using hτle
    have hsum : 2 * n + 4 + τ + n * W + 2 * k * τ + 2 + 3 ≤
        9 + 2 * n + W * n + (2 * k + 3) * tbound (W * n) := by
      have hconst : 2 * n + 4 + τ + n * W + 2 * k * τ + 2 + 3 =
          9 + 2 * n + n * W + (2 * k * τ + τ) :=
        cslibToTM2_step_count_id n W τ k
      have hmul : 2 * k * τ + τ ≤ (2 * k + 3) * tbound (W * n) := by
        have heq : 2 * k * τ + τ = (2 * k + 1) * τ := by
          rw [Nat.add_mul, Nat.one_mul]
        have hleτ : (2 * k + 1) * τ ≤ (2 * k + 3) * τ :=
          Nat.mul_le_mul_right τ (Nat.add_le_add_left (by decide : 1 ≤ 3) _)
        exact heq.le.trans (hleτ.trans (Nat.mul_le_mul_left (2 * k + 3) hτt))
      have hcomm : n * W = W * n := Nat.mul_comm _ _
      rw [hconst, hcomm]
      exact Nat.add_le_add_left hmul (9 + 2 * n + W * n)
    exact (hle1.trans hsum).trans (cslibToTM2TimePoly_majorize W k ht n)


end Simulator


/-- A cslib polynomial-time Boolean function, on the ClassEquality encodings
`fin_encoding_string` / `encodeBool`, is `TM2ComputableInPolyTime` for those
same encodings. -/
noncomputable def ComputableInPolyTime.toTM2ComputableInPolyTime_fin_encoding_string
    {alphabet : Type} [Fintype alphabet]
    {f : List alphabet → Bool}
    (h : ComputableInPolyTime f (encList (encFintype alphabet)) encBool) :
    TM2ComputableInPolyTime (Millennium.fin_encoding_string alphabet).encode
      encodeBool f :=
  if hα : Fintype.card alphabet = 0 then
    haveI : IsEmpty alphabet := Fintype.card_eq_zero_iff.mp hα
    toTM2ComputableInPolyTime_fin_encoding_string_of_empty f
  else
    have hpos : 0 < Fintype.card alphabet := Nat.pos_of_ne_zero hα
    haveI : Nonempty alphabet := Fintype.card_pos_iff.mp hpos
    let tbound := h.exists_bounds.choose
    let hb1 := h.exists_bounds.choose_spec
    let sbound := hb1.choose
    let hb2 := hb1.choose_spec
    have ht : PolynomiallyBounded tbound := hb2.1
    have _hs : PolynomiallyBounded sbound := hb2.2.1
    let hcs : ComputableInTimeAndSpace f
        (encList (encFintype alphabet)) encBool
        (fun a => tbound (encList (encFintype alphabet) a).length)
        (fun a => sbound (encList (encFintype alphabet) a).length) :=
      hb2.2.2
    let hcsEx :
        ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
          tm.ComputesFunInTimeAndSpace (encList (encFintype alphabet)) encBool f
            (fun a => tbound (encList (encFintype alphabet) a).length)
            (fun a => sbound (encList (encFintype alphabet) a).length) :=
      hcs
    let k := hcsEx.choose
    let hb3 := hcsEx.choose_spec
    let State := hb3.choose
    let hb4 := hb3.choose_spec
    let hfin := hb4.choose
    let hb5 := hb4.choose_spec
    let tm := hb5.choose
    let htm := hb5.choose_spec
    haveI : Finite State := hfin
    letI : Fintype State := Fintype.ofFinite State
    { tm := simMachine (k := k) (State := State) (alphabet := alphabet) tm
      inputAlphabet := Equiv.refl alphabet
      outputAlphabet := Equiv.refl Bool
      time := cslibToTM2TimePoly (encWordWidth alphabet) k ht
      outputsFun := fun w =>
        let hex := simMachine_evals (tm := tm) f tbound sbound ht htm w
        { steps := hex.choose
          evals_in_steps := by
            convert hex.choose_spec.1
            · simp [Millennium.fin_encoding_string_encode, Equiv.invFun_as_coe,
                Equiv.coe_refl]
              exact congrArg (initList (simMachine tm)) (List.map_id (l := w))
            · simp [encodeBool, Equiv.invFun_as_coe, Equiv.coe_refl]
              exact congrArg (haltList (simMachine tm)) (List.map_id (l := [f w]))
          steps_le_m := by
            simp only [Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl,
              Millennium.fin_encoding_string_encode]
            exact hex.choose_spec.2 } }

#print axioms ComputableInPolyTime.toTM2ComputableInPolyTime_fin_encoding_string


end CslibToTM2
