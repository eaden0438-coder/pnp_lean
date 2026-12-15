/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Bits
import Mathlib.Logic.Equiv.Nat
import PCNPStep2.EncodingsPrimrec
import PCNPStep2.MachineCodes
import PCNPStep2.SatPrimrec

/-!
# Primitive-recursive simulation of multi-tape descriptions

Tape operations, a single `step`, and `simulate`/`universal` are shown
primitive recursive, yielding a primitive recursive characteristic function
of `acceptsWithin`. The predicates `inputLen` and `polyBound` are included
here as they are the arithmetic clock of `σ_SAT`.
-/

open Encodable
open Turing.MultiTapeTM
open Turing.MultiTapeTM.Universal

namespace PCNPStep2

/-! ### `inputLen` and `polyBound` -/

def inputLenCheck (x : ℕ) : ℕ :=
  Option.casesOn (decode (α := List Bool) x) 0 List.length

lemma inputLenCheck_eq (x : ℕ) : inputLenCheck x = inputLen x := by
  cases h : decode (α := List Bool) x <;> simp [inputLenCheck, inputLen, h]

lemma primrec_inputLen : Primrec inputLen :=
  (Primrec.option_casesOn (Primrec.decode (α := List Bool)) (Primrec.const 0)
    (show Primrec₂ (fun _ : ℕ => List.length) from
      Primrec.list_length.comp Primrec.snd)).of_eq fun x => by
    cases h : decode (α := List Bool) x <;> simp [inputLen, h]

lemma primrec_polyBound : Primrec₂ polyBound := by
  have hpow : Primrec (fun p : ℕ × ℕ => inputLen p.1 ^ p.2) :=
    Primrec₂.comp primrec_pow (primrec_inputLen.comp Primrec.fst) Primrec.snd
  exact (Primrec₂.comp Primrec.nat_add hpow Primrec.snd).of_eq fun p => by
    simp [polyBound]

/-! ### Structure projections via the encoding equivalences -/

lemma primrec_tape_head : Primrec (fun t : Tape => t.head) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := tapeEquiv))).of_eq fun t => rfl

lemma primrec_tape_left : Primrec (fun t : Tape => t.left) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := tapeEquiv)))).of_eq
    fun t => rfl

lemma primrec_tape_right : Primrec (fun t : Tape => t.right) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := tapeEquiv)))).of_eq
    fun t => rfl

lemma primrec_tape_mk :
    Primrec (fun p : ℤ × List (Option ℕ) × List (Option ℕ) =>
      (⟨p.1, p.2.1, p.2.2⟩ : Tape)) :=
  (Primrec.of_equiv_symm (e := tapeEquiv)).of_eq fun p => rfl

lemma primrec_scfg_state : Primrec (fun c : SCfg => c.state) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := scfgEquiv))).of_eq fun c => rfl

lemma primrec_scfg_inputPos : Primrec (fun c : SCfg => c.inputPos) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := scfgEquiv)))).of_eq
    fun c => rfl

lemma primrec_scfg_workTapes : Primrec (fun c : SCfg => c.workTapes) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := scfgEquiv)))).of_eq
    fun c => rfl

lemma primrec_scfg_mk :
    Primrec (fun p : Option ℕ × ℕ × List Tape => (⟨p.1, p.2.1, p.2.2⟩ : SCfg)) :=
  (Primrec.of_equiv_symm (e := scfgEquiv)).of_eq fun p => rfl

lemma primrec_desc_tapes : Primrec (fun d : Desc => d.tapes) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := descEquiv))).of_eq fun d => rfl

lemma primrec_desc_q₀ : Primrec (fun d : Desc => d.q₀) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := descEquiv)))).of_eq
    fun d => rfl

lemma primrec_desc_table : Primrec (fun d : Desc => d.table) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := descEquiv)))).of_eq
    fun d => rfl

lemma primrec_key_state : Primrec (fun k : Key => k.state) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := keyEquiv))).of_eq fun k => rfl

lemma primrec_key_input : Primrec (fun k : Key => k.input) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := keyEquiv)))).of_eq
    fun k => rfl

lemma primrec_key_work : Primrec (fun k : Key => k.work) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := keyEquiv)))).of_eq
    fun k => rfl

lemma primrec_key_mk :
    Primrec (fun p : ℕ × Option ℕ × List (Option ℕ) => (⟨p.1, p.2.1, p.2.2⟩ : Key)) :=
  (Primrec.of_equiv_symm (e := keyEquiv)).of_eq fun p => rfl

lemma primrec_act_inputTape : Primrec (fun a : Act => a.inputTape) :=
  (Primrec.fst.comp (Primrec.of_equiv (e := actEquiv))).of_eq fun a => rfl

lemma primrec_act_workTapes : Primrec (fun a : Act => a.workTapes) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := actEquiv)))).of_eq
    fun a => rfl

lemma primrec_act_output : Primrec (fun a : Act => a.output) :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := actEquiv))))).of_eq fun a => rfl

lemma primrec_act_state : Primrec (fun a : Act => a.state) :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := actEquiv))))).of_eq fun a => rfl

/-! ### Integer successor and predecessor (used by `Tape.move`) -/

/-- Encoding of `ℤ` through `intEquivNat`: nonneg `n` ↦ `2n`, `-(n+1)` ↦ `2n+1`. -/
lemma encode_int (z : ℤ) : encode z = Equiv.intEquivNat z := rfl

lemma intEquivNat_ofNat (n : ℕ) : Equiv.intEquivNat (Int.ofNat n) = 2 * n := rfl

lemma intEquivNat_negSucc (n : ℕ) : Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1 := rfl

def intSuccCode (n : ℕ) : ℕ :=
  bif n == 1 then 0 else bif n % 2 == 0 then n + 2 else n - 2

lemma intSuccCode_encode (z : ℤ) : intSuccCode (encode z) = encode (z + 1) := by
  rw [encode_int, encode_int]
  cases z with
  | ofNat n =>
    rw [intEquivNat_ofNat]
    simp only [intSuccCode, Bool.beq_eq_decide_eq, Bool.cond_decide]
    split_ifs with h1 h2
    · have : 2 * n ≠ 1 := by omega
      exact absurd h1 this
    · rw [show Int.ofNat n + 1 = Int.ofNat (n + 1) by simp [Int.ofNat_eq_natCast],
        intEquivNat_ofNat]
      omega
    · simp [Nat.mul_mod_right] at h2
  | negSucc n =>
    rw [intEquivNat_negSucc]
    simp only [intSuccCode, Bool.beq_eq_decide_eq, Bool.cond_decide]
    split_ifs with h1 h2
    · have hn : n = 0 := by omega
      subst hn
      exact (intEquivNat_ofNat 0).symm
    · simp [Nat.add_mod, Nat.mul_mod_right] at h2
    · cases n with
      | zero => simp at h1
      | succ n =>
        rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by simp [Int.negSucc_eq],
          intEquivNat_negSucc]
        omega

lemma primrec_intSuccCode : Primrec intSuccCode :=
  (Primrec.cond (Primrec.beq.comp Primrec.id (Primrec.const 1))
    (Primrec.const 0)
    (Primrec.cond
      (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 2)))).of_eq
    fun n => by simp [intSuccCode, Bool.beq_eq_decide_eq]

lemma primrec_int_succ : Primrec (fun z : ℤ => z + 1) :=
  (Primrec.option_getD.comp
    (Primrec.decode.comp (primrec_intSuccCode.comp Primrec.encode))
    (Primrec.const (0 : ℤ))).of_eq fun z => by
    rw [intSuccCode_encode, Encodable.encodek, Option.getD_some]

def intPredCode (n : ℕ) : ℕ :=
  bif n == 0 then 1 else bif n % 2 == 0 then n - 2 else n + 2

lemma intPredCode_encode (z : ℤ) : intPredCode (encode z) = encode (z - 1) := by
  rw [encode_int, encode_int]
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change intPredCode (Equiv.intEquivNat (Int.ofNat 0)) =
        Equiv.intEquivNat (Int.ofNat 0 - 1)
      rw [intEquivNat_ofNat]
      simp [intPredCode]
      exact (intEquivNat_negSucc 0).symm
    | succ n =>
      change intPredCode (Equiv.intEquivNat (Int.ofNat (n + 1))) =
        Equiv.intEquivNat (Int.ofNat (n + 1) - 1)
      rw [intEquivNat_ofNat]
      dsimp [intPredCode]
      rw [Bool.beq_eq_decide_eq, Bool.beq_eq_decide_eq, Bool.cond_decide, Bool.cond_decide]
      rw [if_neg (by omega), if_pos (by simp [Nat.mul_mod_right])]
      rw [show (n + 1 : ℤ) - 1 = Int.ofNat n by simp [Int.ofNat_eq_natCast],
        intEquivNat_ofNat]
      omega
  | negSucc n =>
    change intPredCode (Equiv.intEquivNat (Int.negSucc n)) =
      Equiv.intEquivNat (Int.negSucc n - 1)
    rw [intEquivNat_negSucc]
    dsimp [intPredCode]
    rw [Bool.beq_eq_decide_eq, Bool.beq_eq_decide_eq, Bool.cond_decide, Bool.cond_decide]
    rw [if_neg (by simp), if_neg (by simp [Nat.add_mod, Nat.mul_mod_right])]
    rw [intEquivNat_negSucc]
    omega

lemma primrec_intPredCode : Primrec intPredCode :=
  (Primrec.cond (Primrec.beq.comp Primrec.id (Primrec.const 0))
    (Primrec.const 1)
    (Primrec.cond
      (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0))
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 2))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))).of_eq
    fun n => by simp [intPredCode, Bool.beq_eq_decide_eq]

lemma primrec_int_pred : Primrec (fun z : ℤ => z - 1) :=
  (Primrec.option_getD.comp
    (Primrec.decode.comp (primrec_intPredCode.comp Primrec.encode))
    (Primrec.const (0 : ℤ))).of_eq fun z => by
    rw [intPredCode_encode, Encodable.encodek, Option.getD_some]

/-! ### Tape operations -/

lemma primrec_tape_read : Primrec Tape.read :=
  (Primrec₂.comp Primrec.option_getD (Primrec.list_head?.comp primrec_tape_right)
    (Primrec.const (none : Option ℕ))).of_eq
    fun t => by simp [Tape.read, List.headD_eq_head?_getD]

lemma primrec_tape_write : Primrec₂ Tape.write := by
  have hright : Primrec (fun p : Tape × Option ℕ => p.2 :: p.1.right.tail) :=
    Primrec₂.comp Primrec.list_cons Primrec.snd
      (Primrec.list_tail.comp (primrec_tape_right.comp Primrec.fst))
  exact (Primrec.comp primrec_tape_mk
    (Primrec.pair (primrec_tape_head.comp Primrec.fst)
      (Primrec.pair (primrec_tape_left.comp Primrec.fst) hright))).of_eq
    fun p => by
      cases p
      simp [Tape.write]

lemma primrec_sign_eq_zero : PrimrecPred (fun s : SignType => s = .zero) :=
  Primrec.eq.comp Primrec.id (Primrec.const SignType.zero)

lemma primrec_sign_eq_pos : PrimrecPred (fun s : SignType => s = .pos) :=
  Primrec.eq.comp Primrec.id (Primrec.const SignType.pos)

/-- `Tape.move` by a sign: stay, step right, or step left. -/
def tapeMove (t : Tape) (s : SignType) : Tape :=
  bif decide (s = .zero) then t
  else bif decide (s = .pos) then
    ⟨t.head + 1, t.read :: t.left, t.right.tail⟩
  else
    ⟨t.head - 1, t.left.tail, t.left.head?.getD none :: t.right⟩

lemma tapeMove_eq (t : Tape) (s : SignType) : tapeMove t s = t.move s := by
  cases s <;> simp [tapeMove, Tape.move, List.headD_eq_head?_getD]

lemma primrec_tapeMove : Primrec₂ tapeMove := by
  have hpos : Primrec (fun p : Tape × SignType =>
      (⟨p.1.head + 1, p.1.read :: p.1.left, p.1.right.tail⟩ : Tape)) :=
    Primrec.comp primrec_tape_mk
      (Primrec.pair (primrec_int_succ.comp (primrec_tape_head.comp Primrec.fst))
        (Primrec.pair
          (Primrec₂.comp Primrec.list_cons
            (primrec_tape_read.comp Primrec.fst)
            (primrec_tape_left.comp Primrec.fst))
          (Primrec.list_tail.comp (primrec_tape_right.comp Primrec.fst))))
  have hneg : Primrec (fun p : Tape × SignType =>
      (⟨p.1.head - 1, p.1.left.tail, p.1.left.head?.getD none :: p.1.right⟩ : Tape)) :=
    Primrec.comp primrec_tape_mk
      (Primrec.pair (primrec_int_pred.comp (primrec_tape_head.comp Primrec.fst))
        (Primrec.pair
          (Primrec.list_tail.comp (primrec_tape_left.comp Primrec.fst))
          (Primrec₂.comp Primrec.list_cons
            (Primrec₂.comp Primrec.option_getD
              (Primrec.list_head?.comp (primrec_tape_left.comp Primrec.fst))
              (Primrec.const (none : Option ℕ)))
            (primrec_tape_right.comp Primrec.fst))))
  exact (Primrec.ite (primrec_sign_eq_zero.comp Primrec.snd) Primrec.fst
    (Primrec.ite (primrec_sign_eq_pos.comp Primrec.snd) hpos hneg)).of_eq
    fun p => by
      cases p
      simp [tapeMove, Bool.cond_decide]

lemma primrec_tape_move : Primrec₂ Tape.move :=
  primrec_tapeMove.of_eq fun t s => tapeMove_eq t s

lemma primrec_tape_apply : Primrec₂ Tape.apply := by
  have hwrite : Primrec (fun p : Tape × Option (Option ℕ) × SignType =>
      (p.2.1.elim p.1 p.1.write)) :=
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) Primrec.fst
      (show Primrec₂ (fun (p : Tape × Option (Option ℕ) × SignType) (o : Option ℕ) =>
          p.1.write o) from
        Primrec.comp primrec_tape_write
          (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))).of_eq
      fun p => by cases p.2.1 <;> rfl
  exact (Primrec₂.comp primrec_tape_move hwrite (Primrec.snd.comp Primrec.snd)).of_eq
    fun p => by
      cases p
      simp [Tape.apply]


/-! ### Input head, tape lists, and the initial configuration -/

lemma primrec_sign_eq_neg : PrimrecPred (fun s : SignType => s = .neg) :=
  Primrec.eq.comp Primrec.id (Primrec.const SignType.neg)

/-- Official `inputSymbol`, as an `ite` on `p = 0` and a `drop`/`head?`. -/
def inputSymbolPR (x : List ℕ) (p : ℕ) : Option ℕ :=
  bif decide (p = 0) then none else (x.drop (p - 1)).head?

lemma inputSymbolPR_eq (x : List ℕ) (p : ℕ) : inputSymbolPR x p = inputSymbol x p := by
  simp [inputSymbolPR, inputSymbol, Bool.cond_decide]

lemma primrec_inputSymbolPR : Primrec₂ inputSymbolPR :=
  (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const none)
    (Primrec.list_head?.comp
      (Primrec₂.comp Primrec.list_drop
        (Primrec₂.comp Primrec.nat_sub Primrec.snd (Primrec.const 1)) Primrec.fst))).of_eq
    fun p => by
      cases p
      simp [inputSymbolPR, Bool.cond_decide]

lemma primrec_inputSymbol : Primrec₂ inputSymbol :=
  primrec_inputSymbolPR.of_eq fun x p => inputSymbolPR_eq x p

/-- Official `moveInput`, with the sign cases written as `ite`. -/
def moveInputPR (q : ℕ × Option ℕ × SignType) : ℕ :=
  let p := q.1
  let a := q.2.1
  let s := q.2.2
  bif decide (s = .zero) then p
  else bif decide (s = .neg) then p - 1
  else bif decide (p = 0) || a.isSome then p + 1 else p

lemma moveInputPR_eq (p : ℕ) (a : Option ℕ) (s : SignType) :
    moveInputPR (p, a, s) = moveInput p a s := by
  cases s <;> simp [moveInputPR, moveInput, Bool.cond_decide]

lemma primrec_moveInputPR : Primrec moveInputPR :=
  (Primrec.ite (primrec_sign_eq_zero.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst
    (Primrec.ite (primrec_sign_eq_neg.comp (Primrec.snd.comp Primrec.snd))
      (Primrec₂.comp Primrec.nat_sub Primrec.fst (Primrec.const 1))
      (Primrec.cond
        (Primrec₂.comp Primrec.or
          (PrimrecPred.decide (Primrec.eq.comp Primrec.fst (Primrec.const 0)))
          (Primrec.option_isSome.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.succ.comp Primrec.fst) Primrec.fst))).of_eq
    fun q => by
      rcases q with ⟨p, a, s⟩
      simp [moveInputPR, Bool.cond_decide]

lemma primrec_moveInput :
    Primrec (fun q : ℕ × Option ℕ × SignType => moveInput q.1 q.2.1 q.2.2) :=
  primrec_moveInputPR.of_eq fun q => by
    rcases q with ⟨p, a, s⟩
    exact moveInputPR_eq p a s

/-- One step of the zipper that applies a work-tape action. -/
def applyTapesStep (s : (List Tape × List Tape) × (Option (Option ℕ) × SignType)) :
    List Tape × List Tape :=
  List.casesOn s.1.2 s.1 fun t ts => (s.1.1 ++ [t.apply s.2], ts)

lemma primrec_applyTapesStep : Primrec applyTapesStep :=
  (Primrec.list_casesOn (Primrec.snd.comp Primrec.fst) Primrec.fst
    (show Primrec₂ (fun (s : (List Tape × List Tape) × (Option (Option ℕ) × SignType))
        (q : Tape × List Tape) => (s.1.1 ++ [q.1.apply s.2], q.2)) from
      Primrec.pair
        (Primrec₂.comp Primrec.list_append (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec₂.comp Primrec.list_cons
            (Primrec.comp primrec_tape_apply
              (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
            (Primrec.const [])))
        (Primrec.snd.comp Primrec.snd))).of_eq
    fun _ => rfl

lemma applyTapes_foldl (done rest : List Tape)
    (as : List (Option (Option ℕ) × SignType)) :
    (List.foldl (fun acc a => applyTapesStep (acc, a)) (done, rest) as).1 ++
      (List.foldl (fun acc a => applyTapesStep (acc, a)) (done, rest) as).2 =
      done ++ applyTapes rest as := by
  induction as generalizing done rest with
  | nil =>
    cases rest <;> simp [applyTapes]
  | cons a as ih =>
    cases rest with
    | nil =>
      have stay : ∀ (done : List Tape) (as : List (Option (Option ℕ) × SignType)),
          List.foldl (fun acc a => applyTapesStep (acc, a)) (done, []) as = (done, []) := by
        intro done as
        induction as generalizing done with
        | nil => rfl
        | cons _ as ih =>
          simpa [applyTapesStep] using ih done
      simp only [List.foldl_cons]
      have hstep : applyTapesStep ((done, []), a) = (done, []) := by
        simp [applyTapesStep]
      rw [hstep, stay]
      simp [applyTapes]
    | cons t ts =>
      simp only [List.foldl_cons]
      have hstep : applyTapesStep ((done, t :: ts), a) = (done ++ [t.apply a], ts) := by
        simp [applyTapesStep]
      rw [hstep, applyTapes]
      simpa [List.append_assoc, List.singleton_append] using
        ih (done ++ [t.apply a]) ts

/-- Official `applyTapes`, as a left fold that writes applied tapes and keeps the rest. -/
def applyTapesPR (ts : List Tape) (as : List (Option (Option ℕ) × SignType)) : List Tape :=
  let p := as.foldl (fun acc a => applyTapesStep (acc, a)) ([], ts)
  p.1 ++ p.2

lemma applyTapesPR_eq (ts : List Tape) (as : List (Option (Option ℕ) × SignType)) :
    applyTapesPR ts as = applyTapes ts as := by
  simpa [applyTapesPR] using applyTapes_foldl [] ts as

lemma primrec_applyTapesPR : Primrec₂ applyTapesPR := by
  have hfold : Primrec (fun p : List Tape × List (Option (Option ℕ) × SignType) =>
      p.2.foldl (fun acc a => applyTapesStep (acc, a)) ([], p.1)) :=
    Primrec.list_foldl (f := fun p : List Tape × List (Option (Option ℕ) × SignType) => p.2)
      (g := fun p => (([] : List Tape), p.1))
      (h := fun _ sa => applyTapesStep sa)
      Primrec.snd
      (Primrec.pair (Primrec.const []) Primrec.fst)
      (primrec_applyTapesStep.comp Primrec.snd)
  exact (Primrec₂.comp Primrec.list_append (Primrec.fst.comp hfold) (Primrec.snd.comp hfold)).of_eq
    fun p => by
      cases p
      simp [applyTapesPR]

lemma primrec_applyTapes : Primrec₂ applyTapes :=
  primrec_applyTapesPR.of_eq fun ts as => applyTapesPR_eq ts as

lemma primrec_replicate {α} [Primcodable α] : Primrec₂ (@List.replicate α) :=
  (Primrec.nat_rec' (f := fun p : ℕ × α => p.1) (g := fun _ : ℕ × α => ([] : List α))
    (h := fun p ih => p.2 :: ih.2) Primrec.fst (Primrec.const [])
    (Primrec₂.comp Primrec.list_cons (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))).of_eq
    fun p => by
      change (p.1).rec [] (fun _ IH => p.2 :: IH) = List.replicate p.1 p.2
      induction p.1 with
      | zero => simp [List.replicate]
      | succ n ih => simp [List.replicate_succ, ih]

lemma primrec_init : Primrec init :=
  (primrec_scfg_mk.comp
    (Primrec.pair (Primrec.option_some.comp primrec_desc_q₀)
      (Primrec.pair (Primrec.const 1)
        (Primrec₂.comp primrec_replicate primrec_desc_tapes
          (Primrec.const (⟨(0 : ℤ), [], []⟩ : Tape)))))).of_eq
    fun d => by simp [init]

/-! ### Transition lookup and a single step -/

def tableFind (table : List (Key × Act)) (k : Key) : Option (Key × Act) :=
  (table.filter (fun e => decide (e.1 = k))).head?

lemma tableFind_eq_find? (table : List (Key × Act)) (k : Key) :
    tableFind table k = table.find? (fun e => e.1 = k) := by
  induction table with
  | nil => simp [tableFind]
  | cons e es ih =>
    by_cases h : e.1 = k
    · simp [tableFind, List.filter, List.find?_cons, h]
    · simp [tableFind, List.filter, List.find?_cons, h, ih]

lemma primrec_eq_key : PrimrecRel (fun (e : Key × Act) (k : Key) => e.1 = k) :=
  Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

lemma primrec_tableFind : Primrec₂ tableFind :=
  (Primrec.list_head?.comp (PrimrecRel.listFilter primrec_eq_key)).of_eq
    fun p => by
      cases p
      simp [tableFind]

lemma primrec_map_tape_read : Primrec (fun ts : List Tape => ts.map Tape.read) :=
  Primrec.list_map Primrec.id (primrec_tape_read.comp Primrec.snd)

/-- The key used by `stepWith`. -/
def stepKey (c : SCfg) (a : Option ℕ) (q : ℕ) : Key :=
  ⟨q, a, c.workTapes.map Tape.read⟩

lemma primrec_stepKey : Primrec (fun p : SCfg × Option ℕ × ℕ => stepKey p.1 p.2.1 p.2.2) :=
  primrec_key_mk.comp
    (Primrec.pair (Primrec.snd.comp Primrec.snd)
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (primrec_map_tape_read.comp (primrec_scfg_workTapes.comp Primrec.fst))))

/-- `SCfg` with its state cleared. -/
def haltCfg (c : SCfg) : SCfg := ⟨none, c.inputPos, c.workTapes⟩

lemma primrec_haltCfg : Primrec haltCfg :=
  (primrec_scfg_mk.comp
    (Primrec.pair (Primrec.const (none : Option ℕ))
      (Primrec.pair primrec_scfg_inputPos primrec_scfg_workTapes))).of_eq
    fun c => rfl

/-- Official `stepWith`, with `find?` replaced by `tableFind`. -/
def stepWithPR (d : Desc) (c : SCfg) (a : Option ℕ) : SCfg × Option ℕ :=
  Option.casesOn c.state (c, none) fun q =>
    Option.casesOn (tableFind d.table (stepKey c a q)) (haltCfg c, none) fun e =>
      (⟨e.2.state, moveInput c.inputPos a e.2.inputTape,
        applyTapes c.workTapes e.2.workTapes⟩, e.2.output)

lemma stepWithPR_eq (d : Desc) (c : SCfg) (a : Option ℕ) :
    stepWithPR d c a = stepWith d c a := by
  cases hst : c.state with
  | none => simp [stepWithPR, stepWith, hst]
  | some q =>
    simp [stepWithPR, stepWith, hst, stepKey, tableFind_eq_find?, haltCfg]
    cases d.table.find? (fun e => e.1 = ⟨q, a, c.workTapes.map Tape.read⟩) <;> rfl

lemma primrec_applyFound :
    Primrec (fun p : SCfg × Option ℕ × (Key × Act) =>
      ((⟨p.2.2.2.state, moveInput p.1.inputPos p.2.1 p.2.2.2.inputTape,
          applyTapes p.1.workTapes p.2.2.2.workTapes⟩ : SCfg), p.2.2.2.output)) := by
  have hstate : Primrec (fun p : SCfg × Option ℕ × (Key × Act) => p.2.2.2.state) :=
    primrec_act_state.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hpos : Primrec (fun p : SCfg × Option ℕ × (Key × Act) =>
      moveInput p.1.inputPos p.2.1 p.2.2.2.inputTape) :=
    primrec_moveInput.comp
      (Primrec.pair (primrec_scfg_inputPos.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (primrec_act_inputTape.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hwork : Primrec (fun p : SCfg × Option ℕ × (Key × Act) =>
      applyTapes p.1.workTapes p.2.2.2.workTapes) :=
    Primrec₂.comp primrec_applyTapes (primrec_scfg_workTapes.comp Primrec.fst)
      (primrec_act_workTapes.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hout : Primrec (fun p : SCfg × Option ℕ × (Key × Act) => p.2.2.2.output) :=
    primrec_act_output.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.pair
    (primrec_scfg_mk.comp (Primrec.pair hstate (Primrec.pair hpos hwork))) hout

set_option maxHeartbeats 800000

def stepWithFromState (r : (Desc × SCfg × Option ℕ) × ℕ) : SCfg × Option ℕ :=
  Option.casesOn (tableFind r.1.1.table (stepKey r.1.2.1 r.1.2.2 r.2))
    (haltCfg r.1.2.1, (none : Option ℕ))
    fun e =>
      ((⟨e.2.state, moveInput r.1.2.1.inputPos r.1.2.2 e.2.inputTape,
          applyTapes r.1.2.1.workTapes e.2.workTapes⟩ : SCfg), e.2.output)

lemma primrec_stepWithFromState : Primrec stepWithFromState := by
  have hlook : Primrec (fun r : (Desc × SCfg × Option ℕ) × ℕ =>
      tableFind r.1.1.table (stepKey r.1.2.1 r.1.2.2 r.2)) :=
    Primrec₂.comp primrec_tableFind
      (primrec_desc_table.comp (Primrec.fst.comp Primrec.fst))
      (primrec_stepKey.comp
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
  have hnone : Primrec (fun r : (Desc × SCfg × Option ℕ) × ℕ =>
      (haltCfg r.1.2.1, (none : Option ℕ))) :=
    Primrec.pair (primrec_haltCfg.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const none)
  have hpack : Primrec (fun r : ((Desc × SCfg × Option ℕ) × ℕ) × (Key × Act) =>
      (r.1.1.2.1, r.1.1.2.2, r.2)) :=
    Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd)
  have hsome : Primrec₂ (fun (r : (Desc × SCfg × Option ℕ) × ℕ) (e : Key × Act) =>
      ((⟨e.2.state, moveInput r.1.2.1.inputPos r.1.2.2 e.2.inputTape,
          applyTapes r.1.2.1.workTapes e.2.workTapes⟩ : SCfg), e.2.output)) :=
    primrec_applyFound.comp hpack
  exact (Primrec.option_casesOn hlook hnone hsome).of_eq fun r => rfl

lemma primrec_stepWithPR :
    Primrec (fun p : Desc × SCfg × Option ℕ => stepWithPR p.1 p.2.1 p.2.2) :=
  (Primrec.option_casesOn (primrec_scfg_state.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const none))
    (show Primrec₂ (fun (p : Desc × SCfg × Option ℕ) (q : ℕ) =>
        stepWithFromState (p, q)) from
      primrec_stepWithFromState)).of_eq
    fun _ => rfl

lemma primrec_stepWith :
    Primrec (fun p : Desc × SCfg × Option ℕ => stepWith p.1 p.2.1 p.2.2) :=
  primrec_stepWithPR.of_eq fun p => by
    rcases p with ⟨d, c, a⟩
    exact stepWithPR_eq d c a

lemma primrec_step :
    Primrec (fun p : Desc × List ℕ × SCfg => step p.1 p.2.1 p.2.2) :=
  (primrec_stepWith.comp
    (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (Primrec₂.comp primrec_inputSymbol (Primrec.fst.comp Primrec.snd)
          (primrec_scfg_inputPos.comp (Primrec.snd.comp Primrec.snd)))))).of_eq
    fun p => by
      rcases p with ⟨d, x, c⟩
      exact (step_eq_stepWith d x c).trans rfl

/-! ### `stepOut`, `simulate`, `universal`, and `acceptsWithin` -/

lemma primrec_stepOut :
    Primrec (fun p : Desc × List ℕ × (SCfg × List ℕ) => stepOut p.1 p.2.1 p.2.2) := by
  have hstep : Primrec (fun p : Desc × List ℕ × (SCfg × List ℕ) => step p.1 p.2.1 p.2.2.1) :=
    primrec_step.comp
      (Primrec.pair Primrec.fst
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  exact (Primrec.pair (Primrec.fst.comp hstep)
    (Primrec₂.comp Primrec.list_append
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.optionToList.comp (Primrec.snd.comp hstep)))).of_eq
    fun p => by
      rcases p with ⟨d, x, c⟩
      simp [stepOut]

def simulatePR (d : Desc) (x : List ℕ) (t : ℕ) : List ℕ × Bool :=
  let c := (fun s => stepOut d x s)^[t] (init d, [])
  (c.2, c.1.state.isNone)

lemma simulatePR_eq (d : Desc) (x : List ℕ) (t : ℕ) : simulatePR d x t = simulate d x t := by
  simp [simulatePR, simulate]

lemma primrec_simulatePR :
    Primrec (fun p : Desc × List ℕ × ℕ => simulatePR p.1 p.2.1 p.2.2) := by
  have hiter : Primrec (fun p : Desc × List ℕ × ℕ =>
      (fun s => stepOut p.1 p.2.1 s)^[p.2.2] (init p.1, ([] : List ℕ))) :=
    Primrec.nat_iterate (f := fun p : Desc × List ℕ × ℕ => p.2.2)
      (g := fun p => (init p.1, ([] : List ℕ)))
      (h := fun p s => stepOut p.1 p.2.1 s)
      (Primrec.snd.comp Primrec.snd)
      (Primrec.pair (primrec_init.comp Primrec.fst) (Primrec.const []))
      (primrec_stepOut.comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
  exact (Primrec.pair (Primrec.snd.comp hiter)
    (Primrec.not.comp (Primrec.option_isSome.comp
      (primrec_scfg_state.comp (Primrec.fst.comp hiter))))).of_eq
    fun p => by
      cases p
      simp [simulatePR, Option.isNone_iff_eq_none, Bool.not_eq_true', Option.isSome]

lemma primrec_simulate :
    Primrec (fun p : Desc × List ℕ × ℕ => simulate p.1 p.2.1 p.2.2) :=
  primrec_simulatePR.of_eq fun p => by
    rcases p with ⟨d, x, t⟩
    exact simulatePR_eq d x t

lemma primrec_universal : Primrec universal :=
  primrec_simulate.of_eq fun p => by
    rcases p with ⟨d, x, t⟩
    rfl

lemma primrec_eBit : Primrec (fun b : Bool => (eBit : Bool ↪ ℕ) b) :=
  (Primrec.cond Primrec.id (Primrec.const (1 : ℕ)) (Primrec.const 0)).of_eq
    fun b => by
      change (bif b then (1 : ℕ) else 0) = eBit b
      cases b <;> rfl

lemma primrec_map_eBit : Primrec (fun w : List Bool => w.map (fun b => (eBit : Bool ↪ ℕ) b)) :=
  Primrec.list_map Primrec.id (primrec_eBit.comp Primrec.snd)

/-- Characteristic function of `acceptsWithin`. -/
def acceptsWithinCheck (e x t : ℕ) : Bool :=
  Option.casesOn (decode (α := Desc) e) false fun d =>
    Option.casesOn (decode (α := List Bool) x) false fun w =>
      decide (universal (d, w.map (fun b => (eBit : Bool ↪ ℕ) b), t) = ([(eBit : Bool ↪ ℕ) true], true))

lemma acceptsWithinCheck_eq_true_iff (e x t : ℕ) :
    acceptsWithinCheck e x t = true ↔ acceptsWithin e x t := by
  cases he : decode (α := Desc) e with
  | none => simp [acceptsWithinCheck, acceptsWithin, he]
  | some d =>
    cases hx : decode (α := List Bool) x with
    | none => simp [acceptsWithinCheck, acceptsWithin, he, hx]
    | some w =>
      simp [acceptsWithinCheck, acceptsWithin, he, hx]

def acceptsOnDesc (q : (ℕ × ℕ × ℕ) × Desc) : Bool :=
  Option.casesOn (decode (α := List Bool) q.1.2.1) false fun w =>
    decide (universal (q.2, w.map (fun b => (eBit : Bool ↪ ℕ) b), q.1.2.2) =
      ([(eBit : Bool ↪ ℕ) true], true))

lemma primrec_acceptsOnDesc : Primrec acceptsOnDesc := by
  have hdec : Primrec (fun q : (ℕ × ℕ × ℕ) × Desc => decode (α := List Bool) q.1.2.1) :=
    Primrec.decode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hsome : Primrec₂ (fun (q : (ℕ × ℕ × ℕ) × Desc) (w : List Bool) =>
      decide (universal (q.2, w.map (fun b => (eBit : Bool ↪ ℕ) b), q.1.2.2) =
        ([(eBit : Bool ↪ ℕ) true], true))) :=
    Primrec.beq.comp
      (primrec_universal.comp
        (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.pair (primrec_map_eBit.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))
      (Primrec.const ([(eBit : Bool ↪ ℕ) true], true))
  exact (Primrec.option_casesOn hdec (Primrec.const false) hsome).of_eq fun _ => rfl

lemma primrec_acceptsWithinCheck :
    Primrec (fun p : ℕ × ℕ × ℕ => acceptsWithinCheck p.1 p.2.1 p.2.2) :=
  (Primrec.option_casesOn (Primrec.decode (α := Desc).comp Primrec.fst)
    (Primrec.const false)
    (show Primrec₂ (fun (p : ℕ × ℕ × ℕ) (d : Desc) => acceptsOnDesc (p, d)) from
      primrec_acceptsOnDesc)).of_eq
    fun _ => rfl

lemma primrec_acceptsWithin : PrimrecPred (fun p : ℕ × ℕ × ℕ => acceptsWithin p.1 p.2.1 p.2.2) :=
  primrec_acceptsWithinCheck.primrecPred.of_eq fun p =>
    acceptsWithinCheck_eq_true_iff p.1 p.2.1 p.2.2

end PCNPStep2
