/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Basic.Sign.Defs
import Cslib.Computability.Machines.Turing.MultiTape.Configuration
import MillenniumBridge.Encodings

/-!
# Two-stack representations of cslib multi-tape tapes

Work tapes (`ℤ → Option Bool`) and the read-only input tape are represented
as a pair of stacks, so a Mathlib `FinTM2` can simulate one `MultiTapeTM`
step by a constant-size `Stmt`. These lemmas are independent of the TM2
program itself.
-/

namespace CslibToTM2

open Turing

/-! ### Integer helpers -/

theorem toNat_add_one {z : ℤ} (h : 0 ≤ z) : (z + 1).toNat = z.toNat + 1 := by
  lift z to ℕ using h
  simp

theorem toNat_pos_of_pos {z : ℤ} (h : 0 < z) : 0 < z.toNat := by
  lift z to ℕ using le_of_lt h
  exact_mod_cast h

theorem getElem?_cons_tail {α : Type*} (s : α) (xs : List α) {i : ℕ} (hi : 0 < i) :
    (s :: xs.tail)[i]? = xs[i]? := by
  cases i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ i =>
      cases xs with
      | nil => simp
      | cons x xs => simp

theorem getElem?_tail {α : Type*} (xs : List α) (i : ℕ) : xs.tail[i]? = xs[i + 1]? := by
  cases xs <;> simp

/-! ### Work tapes -/

/-- The two-stack unfolding of a work tape whose head is at `head`.
`right[0]` is the current cell; `left[0]` is the cell immediately to its left.
Missing entries are blank (`none`). -/
def stackTape (left right : List (Option Bool)) (head : ℤ) (p : ℤ) : Option Bool :=
  if head ≤ p then
    (right[(p - head).toNat]?).join
  else
    (left[(head - p - 1).toNat]?).join

theorem stackTape_head (left right : List (Option Bool)) (head : ℤ) :
    stackTape left right head head = right.head?.join := by
  simp [stackTape, List.head?_eq_getElem?]

theorem stackTape_write (left right : List (Option Bool)) (head : ℤ) (s : Option Bool) :
    stackTape left (s :: right.tail) head =
      Function.update (stackTape left right head) head s := by
  funext p
  by_cases hp : p = head
  · subst hp
    simp [stackTape, Function.update_self]
  · rw [Function.update_of_ne hp]
    unfold stackTape
    by_cases hle : head ≤ p
    · have hi : 0 < (p - head).toNat :=
        toNat_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hp)))
      simp [hle, getElem?_cons_tail s right hi]
    · simp [hle]

theorem stackTape_move_right (left right : List (Option Bool)) (head : ℤ) :
    stackTape (right.headD none :: left) right.tail (head + 1) =
      stackTape left right head := by
  funext p
  unfold stackTape
  by_cases hle : head + 1 ≤ p
  · have hle' : head ≤ p := by omega
    have hid : (p - (head + 1)).toNat + 1 = (p - head).toNat := by
      have : p - head = p - (head + 1) + 1 := by ring
      have h1 : 0 ≤ p - (head + 1) := sub_nonneg.mpr hle
      rw [this, toNat_add_one h1]
    simp only [hle, hle', ↓reduceIte]
    rw [getElem?_tail, hid]
  · have hid : (head + 1 - p - 1).toNat = (head - p).toNat := by
      congr 1
      ring
    simp only [hle, ↓reduceIte, hid]
    by_cases hp : p = head
    · subst hp
      simp
      cases right <;> simp
    · have hlt : p < head := by omega
      have hpos : (head - p).toNat = (head - p - 1).toNat + 1 := by
        have h1 : 0 ≤ head - p - 1 := by omega
        rw [← toNat_add_one h1]
        congr 1
        ring
      have : (right.headD none :: left)[(head - p).toNat]? =
          left[(head - p - 1).toNat]? := by
        rw [hpos]
        simp
      rw [this]
      simp [show ¬ head ≤ p by omega]

theorem stackTape_move_left (left right : List (Option Bool)) (head : ℤ) :
    stackTape left.tail (left.headD none :: right) (head - 1) =
      stackTape left right head := by
  funext p
  unfold stackTape
  by_cases hle : head ≤ p
  · have hle' : head - 1 ≤ p := by omega
    have hid : (p - (head - 1)).toNat = (p - head).toNat + 1 := by
      have : p - (head - 1) = p - head + 1 := by ring
      have h1 : 0 ≤ p - head := sub_nonneg.mpr hle
      rw [this, toNat_add_one h1]
    simp only [hle, hle', ↓reduceIte]
    rw [hid]
    simp
  · by_cases hp : p = head - 1
    · subst hp
      simp
      cases left <;> simp
    · have hnle : ¬ head - 1 ≤ p := by omega
      have hid : (head - 1 - p - 1).toNat + 1 = (head - p - 1).toNat := by
        have : head - p - 1 = (head - 1 - p - 1) + 1 := by ring
        have h1 : 0 ≤ head - 1 - p - 1 := by omega
        rw [this, toNat_add_one h1]
      simp only [hle, hnle, ↓reduceIte]
      rw [getElem?_tail, hid]

/-- Write an optional new symbol at the head, then move the head by `dir`. -/
def applyWork (left right : List (Option Bool)) (wr : Option (Option Bool))
    (dir : SignType) : List (Option Bool) × List (Option Bool) :=
  let right' :=
    match wr with
    | none => right
    | some s => s :: right.tail
  match dir with
  | .zero => (left, right')
  | .pos => (right'.headD none :: left, right'.tail)
  | .neg => (left.tail, left.headD none :: right')

theorem stackTape_applyWork (left right : List (Option Bool)) (head : ℤ)
    (wr : Option (Option Bool)) (dir : SignType) :
    let pr := applyWork left right wr dir
    stackTape pr.1 pr.2 (head + (dir.cast : ℤ)) =
      (match wr with
        | none => stackTape left right head
        | some s => Function.update (stackTape left right head) head s) := by
  have hwrite :
      stackTape left (match wr with
        | none => right
        | some s => s :: right.tail) head =
        (match wr with
          | none => stackTape left right head
          | some s => Function.update (stackTape left right head) head s) := by
    cases wr with
    | none => rfl
    | some s => exact stackTape_write left right head s
  cases dir with
  | zero =>
      simpa [applyWork, SignType.cast] using hwrite
  | pos =>
      change stackTape
        ((match wr with
          | none => right
          | some s => s :: right.tail).headD none :: left)
        (match wr with
          | none => right
          | some s => s :: right.tail).tail
        (head + 1) = _
      rw [stackTape_move_right]
      exact hwrite
  | neg =>
      simp only [applyWork, SignType.cast, SignType.neg_eq_neg_one]
      have : head + (-1) = head - 1 := by omega
      rw [this, stackTape_move_left]
      exact hwrite

/-! ### Read-only input tape -/

/-- Position of the input head relative to the word and its two blank sentinels. -/
inductive InputBound where
  | left
  | mid
  | right
deriving DecidableEq, Fintype, Inhabited, Repr

/-- Symbols strictly left of the input head, top nearest the head. -/
def inputLeft (input : List Bool) (pos : Fin (input.length + 2)) : List (Option Bool) :=
  if pos.val = 0 then []
  else (input.take (pos.val - 1)).reverse.map some

/-- The current input cell (if any) and everything to its right, top = current. -/
def inputRight (input : List Bool) (pos : Fin (input.length + 2)) : List (Option Bool) :=
  if pos.val = 0 then input.map some
  else if pos.val = input.length + 1 then []
  else (input.drop (pos.val - 1)).map some

/-- Which sentinel, if any, the head sits on. -/
def inputBoundOfPos {input : List Bool} (pos : Fin (input.length + 2)) : InputBound :=
  if pos.val = 0 then .left
  else if pos.val = input.length + 1 then .right
  else .mid

theorem inputBoundOfPos_zero {input : List Bool} {pos : Fin (input.length + 2)}
    (h : pos.val = 0) : inputBoundOfPos pos = .left := by
  simp [inputBoundOfPos, h]

theorem inputBoundOfPos_last {input : List Bool} {pos : Fin (input.length + 2)}
    (h : pos.val = input.length + 1) : inputBoundOfPos pos = .right := by
  unfold inputBoundOfPos
  simp [h]

theorem inputBoundOfPos_mid {input : List Bool} {pos : Fin (input.length + 2)}
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1) :
    inputBoundOfPos pos = .mid := by
  simp [inputBoundOfPos, h0, h1]

theorem inputLeft_zero {input : List Bool} {pos : Fin (input.length + 2)}
    (h : pos.val = 0) : inputLeft input pos = [] := by
  simp [inputLeft, h]

theorem inputRight_zero {input : List Bool} {pos : Fin (input.length + 2)}
    (h : pos.val = 0) : inputRight input pos = input.map some := by
  simp [inputRight, h]

theorem inputLeft_last {input : List Bool} {pos : Fin (input.length + 2)}
    (h : pos.val = input.length + 1) :
    inputLeft input pos = input.reverse.map some := by
  simp [inputLeft, h]

theorem inputRight_last {input : List Bool} {pos : Fin (input.length + 2)}
    (h : pos.val = input.length + 1) : inputRight input pos = [] := by
  simp [inputRight, h]

theorem inputLeft_mid {input : List Bool} {pos : Fin (input.length + 2)}
    (h0 : pos.val ≠ 0) :
    inputLeft input pos = (input.take (pos.val - 1)).reverse.map some := by
  simp [inputLeft, h0]

theorem inputRight_mid {input : List Bool} {pos : Fin (input.length + 2)}
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1) :
    inputRight input pos = (input.drop (pos.val - 1)).map some := by
  simp [inputRight, h0, h1]

theorem inputBoundOfPos_init (input : List Bool) :
    inputBoundOfPos (1 : Fin (input.length + 2)) =
      if input = [] then InputBound.right else InputBound.mid := by
  unfold inputBoundOfPos
  cases input <;> simp

theorem inputLeft_init (input : List Bool) :
    inputLeft input (1 : Fin (input.length + 2)) = [] := by
  simp [inputLeft]

theorem inputRight_init (input : List Bool) :
    inputRight input (1 : Fin (input.length + 2)) = input.map some := by
  unfold inputRight
  cases input <;> simp

/-- The symbol the cslib machine reads at this position, recovered from the stacks. -/
def inputPeek (bound : InputBound) (right : List (Option Bool)) : Option Bool :=
  match bound with
  | .mid => right.head?.join
  | .left => none
  | .right => none

theorem inputPeek_correct (input : List Bool) (pos : Fin (input.length + 2)) :
    inputPeek (inputBoundOfPos pos) (inputRight input pos) =
      (if h0 : pos.val = 0 then none
        else if h1 : pos.val = input.length + 1 then none
        else some (input[pos.val - 1]'(by
          have := pos.isLt
          omega))) := by
  by_cases h0 : pos.val = 0
  · have hz : pos = 0 := Fin.eq_of_val_eq h0
    simp [inputPeek, inputBoundOfPos, hz]
  · by_cases h1 : pos.val = input.length + 1
    · have hz : pos ≠ 0 := Fin.ne_of_val_ne h0
      simp [inputPeek, inputBoundOfPos, inputRight, hz, h1]
    · have hz : pos ≠ 0 := Fin.ne_of_val_ne h0
      have hlt : pos.val - 1 < input.length := by
        have := pos.isLt
        omega
      simp [inputPeek, inputBoundOfPos, inputRight, hz, h1,
        List.getElem?_eq_getElem hlt]

theorem inputPeek_eq_inputSymbol {k : ℕ} {State : Type*}
    (q : Option State) (input : List Bool) (pos : Fin (input.length + 2))
    (work : Fin k → ℤ → Option Bool) (wpos : Fin k → ℤ) (out : List Bool) :
    inputPeek (inputBoundOfPos pos) (inputRight input pos) =
      Cfg.inputSymbol ⟨q, pos, work, wpos, out⟩ := by
  rw [inputPeek_correct]
  unfold Cfg.inputSymbol
  have hz : pos = 0 ↔ pos.val = 0 := (Fin.ext_iff (a := pos) (b := 0)).trans (by simp)
  split_ifs <;> simp_all [hz]

/-- Apply an input-head move to the two-stack representation. -/
def moveInputStacks (bound : InputBound) (left right : List (Option Bool))
    (dir : SignType) : InputBound × List (Option Bool) × List (Option Bool) :=
  match bound, dir with
  | .left, .pos =>
      if right = [] then (.right, left, right) else (.mid, left, right)
  | .left, _ => (.left, left, right)
  | .right, .neg =>
      if left = [] then (.left, left, right)
      else (.mid, left.tail, left.headD none :: right)
  | .right, _ => (.right, left, right)
  | .mid, .zero => (.mid, left, right)
  | .mid, .pos =>
      if right.tail = [] then (.right, right.headD none :: left, [])
      else (.mid, right.headD none :: left, right.tail)
  | .mid, .neg =>
      if left = [] then (.left, [], right)
      else (.mid, left.tail, left.headD none :: right)

theorem val_moveInputPos_pos_of_zero {n : ℕ} :
    (moveInputPos (0 : Fin (n + 2)) SignType.pos).val = 1 := by
  have h := val_moveInputPos_eq (0 : Fin (n + 2)) SignType.pos
  have : ((moveInputPos (0 : Fin (n + 2)) SignType.pos).val : ℤ) = 1 := by
    simpa [SignType.cast] using h
  exact_mod_cast this

theorem val_moveInputPos_neg_of_last {n : ℕ} :
    (moveInputPos (⟨n + 1, by omega⟩ : Fin (n + 2)) SignType.neg).val = n := by
  rw [moveInputPos_neg_of_ne_left]
  · simp
  · exact Fin.ne_of_val_ne (by simp)

theorem mid_pos_le_length {input : List Bool} {pos : Fin (input.length + 2)}
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1) :
    pos.val ≤ input.length := by
  have := pos.isLt
  omega





theorem fin_val_eq_zero {n : ℕ} {p : Fin (n + 2)} (h : p.val = 0) : p = 0 :=
  Fin.eq_of_val_eq h

theorem fin_val_eq_last {n : ℕ} {p : Fin (n + 2)} (h : p.val = n + 1) :
    p = ⟨n + 1, by omega⟩ :=
  Fin.eq_of_val_eq h

theorem inputBoundOfPos_eq_left {input : List Bool} {pos : Fin (input.length + 2)} :
    inputBoundOfPos pos = .left ↔ pos.val = 0 := by
  unfold inputBoundOfPos
  constructor
  · intro h; split_ifs at h <;> simp_all
  · intro h; simp [h]

theorem inputBoundOfPos_eq_right {input : List Bool} {pos : Fin (input.length + 2)} :
    inputBoundOfPos pos = .right ↔ pos.val = input.length + 1 := by
  unfold inputBoundOfPos
  constructor
  · intro h; split_ifs at h <;> simp_all
  · intro h
    have h0 : pos.val ≠ 0 := by omega
    simp [h, h0]

theorem val_moveInputPos_neg (input : List Bool) (pos : Fin (input.length + 2))
    (h0 : pos.val ≠ 0) :
    (moveInputPos pos (-1)).val = pos.val - 1 := by
  simpa [SignType.neg_eq_neg_one] using
    congrArg Fin.val (moveInputPos_neg_of_ne_left (n := input.length) pos
      (Fin.ne_of_val_ne h0))

theorem val_moveInputPos_pos (input : List Bool) (pos : Fin (input.length + 2))
    (h1 : pos.val ≠ input.length + 1) :
    (moveInputPos pos 1).val = pos.val + 1 := by
  simpa [SignType.pos_eq_one] using
    congrArg Fin.val (moveInputPos_pos_of_ne_right (n := input.length) pos h1)


theorem moveInputStacks_dir_zero (input : List Bool) (pos : Fin (input.length + 2)) :
    moveInputStacks (inputBoundOfPos pos) (inputLeft input pos)
        (inputRight input pos) 0 =
      (inputBoundOfPos (moveInputPos pos 0),
        inputLeft input (moveInputPos pos 0),
        inputRight input (moveInputPos pos 0)) := by
  rw [moveInputPos_zero]
  cases h : inputBoundOfPos pos <;> simp [moveInputStacks]

theorem moveInputStacks_at_left_pos (input : List Bool) :
    moveInputStacks .left (inputLeft input 0) (inputRight input 0) 1 =
      (inputBoundOfPos (moveInputPos (0 : Fin (input.length + 2)) 1),
        inputLeft input (moveInputPos (0 : Fin (input.length + 2)) 1),
        inputRight input (moveInputPos (0 : Fin (input.length + 2)) 1)) := by
  have hpos' := val_moveInputPos_pos_of_zero (n := input.length)
  have hmv : moveInputPos (0 : Fin (input.length + 2)) (1 : SignType) = 1 :=
    Fin.eq_of_val_eq (by exact hpos')
  rw [hmv, inputLeft_zero (by simp), inputRight_zero (by simp)]
  cases input with
  | nil =>
      simp [moveInputStacks, inputBoundOfPos, inputLeft, inputRight]
  | cons a tl =>
      simp [moveInputStacks, inputBoundOfPos, inputLeft, inputRight]

theorem moveInputStacks_at_left_neg (input : List Bool) :
    moveInputStacks .left (inputLeft input 0) (inputRight input 0) (-1) =
      (inputBoundOfPos (moveInputPos (0 : Fin (input.length + 2)) (-1)),
        inputLeft input (moveInputPos (0 : Fin (input.length + 2)) (-1)),
        inputRight input (moveInputPos (0 : Fin (input.length + 2)) (-1))) := by
  rw [moveInputPos_leftBoundary]
  simp [moveInputStacks, inputBoundOfPos]




def lastPos (input : List Bool) : Fin (input.length + 2) :=
  ⟨input.length + 1, by omega⟩

theorem lastPos_val (input : List Bool) : (lastPos input).val = input.length + 1 :=
  rfl

theorem moveInputPos_last_pos (input : List Bool) :
    moveInputPos (lastPos input) (1 : SignType) = lastPos input := by
  unfold lastPos
  exact moveInputPos_rightBoundary

theorem moveInputPos_last_neg (input : List Bool) :
    moveInputPos (lastPos input) (-1 : SignType) =
      ⟨input.length, by omega⟩ := by
  have h := val_moveInputPos_neg_of_last (n := input.length)
  apply Fin.eq_of_val_eq
  simpa [lastPos, SignType.neg_eq_neg_one] using h

theorem moveInputStacks_at_right_pos (input : List Bool) :
    moveInputStacks .right (inputLeft input (lastPos input))
        (inputRight input (lastPos input)) 1 =
      (inputBoundOfPos (moveInputPos (lastPos input) 1),
        inputLeft input (moveInputPos (lastPos input) 1),
        inputRight input (moveInputPos (lastPos input) 1)) := by
  rw [moveInputPos_last_pos]
  simp [moveInputStacks, inputBoundOfPos_last (lastPos_val input)]


theorem tail_reverse {α : Type*} {l : List α} (hl : l ≠ []) :
    l.reverse.tail = l.dropLast.reverse := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
          have hys : (y :: ys).reverse ≠ [] := by simp
          simp [List.reverse_cons, List.dropLast]
          have happend : ys.reverse ++ [y, x] = (y :: ys).reverse ++ [x] := by
            simp [List.reverse_cons]
          rw [happend, List.tail_append_of_ne_nil hys, tail_reverse (List.cons_ne_nil y ys)]

theorem map_tail {α β : Type*} (f : α → β) (l : List α) :
    l.tail.map f = (l.map f).tail := by
  cases l <;> simp

theorem map_reverse_tail {α β : Type*} (f : α → β) {l : List α} (hl : l ≠ []) :
    (l.reverse.map f).tail = l.dropLast.reverse.map f := by
  rw [List.map_reverse]
  rw [tail_reverse (by simp [hl])]
  have hmap : ∀ {l : List α}, (l.map f).dropLast = l.dropLast.map f := by
    intro l; cases l <;> simp [List.dropLast]
  rw [hmap, List.map_reverse]

theorem map_reverse_headD {α β : Type*} (f : α → β) (d : β) {l : List α}
    (hl : l ≠ []) :
    (l.reverse.map f).headD d = f (l.getLast hl) := by
  have : (l.reverse.map f).head? = some (f (l.getLast hl)) := by
    simp [List.head?_reverse, List.getLast?_eq_getLast hl, List.head?_map]
  cases h : (l.reverse.map f) with
  | nil =>
      have : l.reverse.map f ≠ [] := by simp [hl]
      exact (this h).elim
  | cons b bs =>
      simp [List.headD]
      have := congrArg (fun o => o) this
      simp [h] at this
      exact this

theorem drop_length_pred {α : Type*} {l : List α} (hl : l ≠ []) :
    l.drop (l.length - 1) = [l.getLast hl] := by
  have hlt : l.length - 1 < l.length := Nat.sub_one_lt_of_lt (List.length_pos_of_ne_nil hl)
  have := List.drop_eq_getElem_cons hlt
  have hlast : l[l.length - 1]'(hlt) = l.getLast hl :=
    (List.getLast_eq_getElem hl).symm
  simpa [Nat.sub_add_cancel (List.length_pos_of_ne_nil hl), List.drop_length, hlast] using this

theorem moveInputStacks_at_right_neg (input : List Bool) :
    moveInputStacks .right (inputLeft input (lastPos input))
        (inputRight input (lastPos input)) (-1) =
      (inputBoundOfPos (moveInputPos (lastPos input) (-1)),
        inputLeft input (moveInputPos (lastPos input) (-1)),
        inputRight input (moveInputPos (lastPos input) (-1))) := by
  rw [moveInputPos_last_neg, inputLeft_last (lastPos_val input),
    inputRight_last (lastPos_val input)]
  cases hin : input with
  | nil =>
      simp [moveInputStacks, lastPos, inputBoundOfPos, inputLeft, inputRight]
  | cons a tl =>
      have hneInput : a :: tl ≠ [] := List.cons_ne_nil _ _
      have hne : (a :: tl).reverse.map some ≠ ([] : List (Option Bool)) := by
        simp
      have h0 : (⟨(a :: tl).length, by omega⟩ : Fin ((a :: tl).length + 2)).val ≠ 0 := by
        simp
      have h1 : (⟨(a :: tl).length, by omega⟩ : Fin ((a :: tl).length + 2)).val ≠
          (a :: tl).length + 1 := by
        simp
      simp only [moveInputStacks, hne, ↓reduceIte]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact (inputBoundOfPos_mid h0 h1).symm
      · rw [inputLeft_mid h0, map_reverse_tail some hneInput]
        simp [List.dropLast_eq_take]
      · rw [inputRight_mid h0 h1, drop_length_pred hneInput]
        rw [map_reverse_headD (d := none) (hl := hneInput)]
        simp [List.getLast_cons]







theorem inputRight_mid_length {input : List Bool} {pos : Fin (input.length + 2)}
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1) :
    (inputRight input pos).length = input.length + 1 - pos.val := by
  rw [inputRight_mid h0 h1, List.length_map, List.length_drop]
  omega

theorem moveInputStacks_mid_pos_not_last
    (input : List Bool) (pos : Fin (input.length + 2))
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1)
    (hless : pos.val < input.length) :
    moveInputStacks .mid (inputLeft input pos) (inputRight input pos) 1 =
      (inputBoundOfPos (moveInputPos pos 1),
        inputLeft input (moveInputPos pos 1),
        inputRight input (moveInputPos pos 1)) := by
  have hpos' := val_moveInputPos_pos input pos h1
  have h0' : (moveInputPos pos (1 : SignType)).val ≠ 0 := by
    rw [hpos']; omega
  have h1' : (moveInputPos pos (1 : SignType)).val ≠ input.length + 1 := by
    rw [hpos']; omega
  have htail : (inputRight input pos).tail ≠ [] := by
    intro ht
    have hlen := inputRight_mid_length h0 h1
    have : (inputRight input pos).length ≤ 1 := by
      cases hr : inputRight input pos with
      | nil => simp
      | cons _ xs =>
          simp [hr] at ht
          simp [hr, ht]
    omega
  have hdrop : input.drop (pos.val - 1) =
      input[pos.val - 1]'(by omega) :: input.drop pos.val := by
    have hlt : pos.val - 1 < input.length := by omega
    simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] using
      List.drop_eq_getElem_cons hlt
  have htake : input.take pos.val =
      input.take (pos.val - 1) ++ [input[pos.val - 1]'(by omega)] :=
    List.take_eq_append_getElem_of_pos (Nat.pos_of_ne_zero h0) (by omega)
  have heq :
      moveInputStacks .mid (inputLeft input pos) (inputRight input pos) 1 =
        (.mid,
          (inputRight input pos).headD none :: inputLeft input pos,
          (inputRight input pos).tail) := by
    simp [moveInputStacks, htail]
  rw [heq, inputBoundOfPos_mid h0' h1', inputLeft_mid h0', inputRight_mid h0' h1',
    inputLeft_mid h0, inputRight_mid h0 h1, hdrop]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · -- left: new stack is (take pos).reverse.map some
    rw [hpos']
    have : pos.val + 1 - 1 = pos.val := Nat.add_sub_cancel _ _
    simp only [this]
    simp [List.headD]
    have htake' :
        (input.map some).take pos.val =
          (input.map some).take (pos.val - 1) ++
            [some (input[pos.val - 1]'(by omega))] := by
      rw [← List.map_take, ← List.map_take, htake, List.map_append]
      rfl
    rw [htake', List.reverse_append]
    simp
  · -- right: tail of map some (drop (pos-1)) is map some (drop pos)
    rw [hpos']
    have : pos.val + 1 - 1 = pos.val := Nat.add_sub_cancel _ _
    simp only [this]
    simp




theorem moveInputStacks_mid_pos_last
    (input : List Bool) (pos : Fin (input.length + 2))
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1)
    (hlast : pos.val = input.length) :
    moveInputStacks .mid (inputLeft input pos) (inputRight input pos) 1 =
      (inputBoundOfPos (moveInputPos pos 1),
        inputLeft input (moveInputPos pos 1),
        inputRight input (moveInputPos pos 1)) := by
  have hempty : input ≠ [] := by
    intro he
    have : pos.val = 0 := by simp [he] at hlast ⊢; exact hlast
    exact h0 this
  have hpos' := val_moveInputPos_pos input pos h1
  have hnew : (moveInputPos pos (1 : SignType)).val = input.length + 1 := by
    rw [hpos', hlast]
  have hplast := fin_val_eq_last (n := input.length) hnew
  set L := inputLeft input pos
  set R := inputRight input pos
  have hL : L = (input.take (pos.val - 1)).reverse.map some :=
    inputLeft_mid h0
  have hR : R = (input.drop (pos.val - 1)).map some :=
    inputRight_mid h0 h1
  have htail : R.tail = [] := by
    rw [hR, hlast, drop_length_pred hempty]; simp
  have hhead : R.headD none = some (input.getLast hempty) := by
    rw [hR, hlast, drop_length_pred hempty]; simp
  have heq : moveInputStacks .mid L R 1 = (.right, R.headD none :: L, []) := by
    simp only [moveInputStacks, htail, ↓reduceIte]
  have htd : input.take (pos.val - 1) ++ [input.getLast hempty] = input := by
    have h := List.take_append_drop (pos.val - 1) input
    simpa [hlast, drop_length_pred hempty] using h
  have hlists :
      some (input.getLast hempty) ::
          (input.take (pos.val - 1)).reverse.map some =
        input.reverse.map some := by
    conv => rhs; rw [← htd]
    simp [List.reverse_append]
  rw [heq, hplast, hhead, hL]
  have hBound : inputBoundOfPos (⟨input.length + 1, by omega⟩ : Fin (input.length + 2)) =
      InputBound.right :=
    inputBoundOfPos_last (by rfl)
  have hLeft : inputLeft input (⟨input.length + 1, by omega⟩ : Fin (input.length + 2)) =
      input.reverse.map some :=
    inputLeft_last (by rfl)
  have hRight : inputRight input (⟨input.length + 1, by omega⟩ : Fin (input.length + 2)) =
      [] :=
    inputRight_last (by rfl)
  rw [hBound, hLeft, hRight]
  exact Prod.ext rfl (Prod.ext hlists rfl)

theorem moveInputStacks_mid_pos
    (input : List Bool) (pos : Fin (input.length + 2))
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1) :
    moveInputStacks .mid (inputLeft input pos) (inputRight input pos) 1 =
      (inputBoundOfPos (moveInputPos pos 1),
        inputLeft input (moveInputPos pos 1),
        inputRight input (moveInputPos pos 1)) := by
  have hle := mid_pos_le_length h0 h1
  by_cases hlast : pos.val = input.length
  · exact moveInputStacks_mid_pos_last input pos h0 h1 hlast
  · exact moveInputStacks_mid_pos_not_last input pos h0 h1 (by omega)





theorem dropLast_concat {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).dropLast = l := by
  simp

theorem moveInputStacks_mid_neg_first
    (input : List Bool) (pos : Fin (input.length + 2))
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1)
    (hfirst : pos.val = 1) :
    moveInputStacks .mid (inputLeft input pos) (inputRight input pos) (-1) =
      (inputBoundOfPos (moveInputPos pos (-1)),
        inputLeft input (moveInputPos pos (-1)),
        inputRight input (moveInputPos pos (-1))) := by
  have hpos' := val_moveInputPos_neg input pos h0
  have hzero : moveInputPos pos (-1 : SignType) = 0 :=
    Fin.eq_of_val_eq (by simp [hpos', hfirst])
  have hl : inputLeft input pos = [] := by
    simp [inputLeft_mid h0, hfirst]
  have heq : moveInputStacks .mid (inputLeft input pos) (inputRight input pos) (-1) =
      (.left, [], inputRight input pos) := by
    simp only [moveInputStacks, hl, ↓reduceIte]
  have hR0 : inputRight input pos = input.map some := by
    simp [inputRight_mid h0 h1, hfirst]
  rw [heq, hzero, hR0]
  simp [inputBoundOfPos, inputLeft, inputRight]

theorem moveInputStacks_mid_neg_not_first
    (input : List Bool) (pos : Fin (input.length + 2))
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1)
    (hfirst : pos.val ≠ 1) :
    moveInputStacks .mid (inputLeft input pos) (inputRight input pos) (-1) =
      (inputBoundOfPos (moveInputPos pos (-1)),
        inputLeft input (moveInputPos pos (-1)),
        inputRight input (moveInputPos pos (-1))) := by
  have hle := mid_pos_le_length h0 h1
  have hin : input ≠ [] := by
    intro h
    subst h
    have : pos.val < 2 := pos.isLt
    omega
  have hpos' := val_moveInputPos_neg input pos h0
  have h0' : (moveInputPos pos (-1 : SignType)).val ≠ 0 := by
    rw [hpos']; omega
  have h1' : (moveInputPos pos (-1 : SignType)).val ≠ input.length + 1 := by
    rw [hpos']; omega
  set L := inputLeft input pos
  set R := inputRight input pos
  have hL : L = (input.take (pos.val - 1)).reverse.map some :=
    inputLeft_mid h0
  have hR : R = (input.drop (pos.val - 1)).map some :=
    inputRight_mid h0 h1
  have hl : L ≠ [] := by
    rw [hL]
    intro h
    have ht : input.take (pos.val - 1) = [] := by
      simpa [List.map_eq_nil_iff, List.reverse_eq_nil_iff] using h
    rw [List.take_eq_nil_iff] at ht
    rcases ht with ht | ht
    · omega
    · exact hin ht
  have heq : moveInputStacks .mid L R (-1) =
      (.mid, L.tail, L.headD none :: R) := by
    simp only [moveInputStacks, hl, ↓reduceIte]
  have htake : input.take (pos.val - 1) =
      input.take (pos.val - 2) ++ [input[pos.val - 2]'(by omega)] :=
    List.take_eq_append_getElem_of_pos (by omega) (by omega)
  have hdrop : input.drop (pos.val - 2) =
      input[pos.val - 2]'(by omega) :: input.drop (pos.val - 1) := by
    have hlt : pos.val - 2 < input.length := by
      have := pos.isLt; omega
    have := List.drop_eq_getElem_cons hlt
    have heq' : pos.val - 2 + 1 = pos.val - 1 := by omega
    simpa [heq'] using this
  rw [heq, inputBoundOfPos_mid h0' h1', inputLeft_mid h0', inputRight_mid h0' h1',
    hL, hR, hpos']
  have hid : pos.val - 1 - 1 = pos.val - 2 := by omega
  have hneTake : input.take (pos.val - 1) ≠ [] := by
    intro ht
    rw [List.take_eq_nil_iff] at ht
    rcases ht with ht | ht
    · omega
    · exact hin ht
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [map_reverse_tail some hneTake, hid]
    have : (input.take (pos.val - 1)).dropLast = input.take (pos.val - 2) := by
      rw [htake, dropLast_concat]
    rw [this]
  · have hrev :
        (input.take (pos.val - 1)).reverse =
          input[pos.val - 2]'(by omega) :: (input.take (pos.val - 2)).reverse := by
      rw [htake, List.reverse_append]
      simp
    have hhead :
        ((input.take (pos.val - 1)).reverse.map some).headD none =
          some (input[pos.val - 2]'(by omega)) := by
      rw [hrev]
      simp [List.headD]
    rw [hhead]
    change some (input[pos.val - 2]'(by omega)) :: (input.drop (pos.val - 1)).map some =
      (input.drop (pos.val - 2)).map some
    rw [hdrop, List.map_cons]

theorem moveInputStacks_mid_neg
    (input : List Bool) (pos : Fin (input.length + 2))
    (h0 : pos.val ≠ 0) (h1 : pos.val ≠ input.length + 1) :
    moveInputStacks .mid (inputLeft input pos) (inputRight input pos) (-1) =
      (inputBoundOfPos (moveInputPos pos (-1)),
        inputLeft input (moveInputPos pos (-1)),
        inputRight input (moveInputPos pos (-1))) := by
  by_cases hfirst : pos.val = 1
  · exact moveInputStacks_mid_neg_first input pos h0 h1 hfirst
  · exact moveInputStacks_mid_neg_not_first input pos h0 h1 hfirst

theorem moveInputStacks_correct (input : List Bool) (pos : Fin (input.length + 2))
    (dir : SignType) :
    moveInputStacks (inputBoundOfPos pos) (inputLeft input pos)
        (inputRight input pos) dir =
      (inputBoundOfPos (moveInputPos pos dir),
        inputLeft input (moveInputPos pos dir),
        inputRight input (moveInputPos pos dir)) := by
  rcases SignType.trichotomy dir with hdir | hdir | hdir
  · subst hdir
    by_cases h0 : pos.val = 0
    · rw [fin_val_eq_zero h0, inputBoundOfPos_zero (by simp)]
      exact moveInputStacks_at_left_neg input
    · by_cases h1 : pos.val = input.length + 1
      · have hp := fin_val_eq_last (n := input.length) h1
        rw [hp, inputBoundOfPos_last (by simp)]
        simpa [lastPos, hp] using moveInputStacks_at_right_neg input
      · rw [inputBoundOfPos_mid h0 h1]
        exact moveInputStacks_mid_neg input pos h0 h1
  · subst hdir
    exact moveInputStacks_dir_zero input pos
  · subst hdir
    by_cases h0 : pos.val = 0
    · rw [fin_val_eq_zero h0, inputBoundOfPos_zero (by simp)]
      exact moveInputStacks_at_left_pos input
    · by_cases h1 : pos.val = input.length + 1
      · have hp := fin_val_eq_last (n := input.length) h1
        rw [hp, inputBoundOfPos_last (by simp)]
        simpa [lastPos, hp] using moveInputStacks_at_right_pos input
      · rw [inputBoundOfPos_mid h0 h1]
        exact moveInputStacks_mid_pos input pos h0 h1


end CslibToTM2
