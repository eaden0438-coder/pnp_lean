/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.CookConfigEnc

/-!
# Polynomial-time one-step update of a raw Cook configuration

`stepRaw` is computable in polynomial time, and one step increases the
encoded length by at most `4 * encWordWidth M.Γ`. The assembled
accept-bit decider is not claimed in this file.
-/

namespace Env

open Cslib.Encoding
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {σ : Type} [DecidableEq σ] [Fintype σ]
variable {M : TuringMachine σ}

theorem length_encList_encFintype (l : List M.Γ) :
    (encList (encFintype M.Γ) l).length = encWordWidth M.Γ * l.length := by
  induction l with
  | nil => simp [encWordWidth]
  | cons a t ih =>
      rw [length_encList_encFintype_cons, ih, List.length_cons, Nat.mul_add,
        Nat.mul_one, Nat.add_comm]

/-- The non-staying branch of `stepRaw`. -/
def stepMove (M : TuringMachine σ) (c : RawConfig M) : RawConfig M :=
  if (M.δ c.state (c.right.headD M.blank)).2.2 = Dir.right then
    ⟨(M.δ c.state (c.right.headD M.blank)).2.1 :: c.leftRev,
      (M.δ c.state (c.right.headD M.blank)).1,
      if c.right.tail = [] then [M.blank] else c.right.tail⟩
  else
    if c.leftRev = [] then
      ⟨[], (M.δ c.state (c.right.headD M.blank)).1,
        M.blank :: (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail⟩
    else
      ⟨c.leftRev.tail, (M.δ c.state (c.right.headD M.blank)).1,
        c.leftRev.headD M.blank ::
          (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail⟩

theorem stepRaw_eq_stepMove (c : RawConfig M) :
    stepRaw M c = if M.IsHaltingState c.state then c else stepMove M c := by
  unfold stepRaw stepMove
  simp only [List.headD_eq_head?_getD]
  by_cases h : M.IsHaltingState c.state
  · simp [h]
  · simp [h]
    cases hdir : (M.δ c.state (c.right.head?.getD M.blank)).2.2 <;> simp [hdir]

theorem stepMove_leftRev_length_le (c : RawConfig M) :
    (stepMove M c).leftRev.length ≤ c.leftRev.length + 1 := by
  unfold stepMove
  simp only [List.headD_eq_head?_getD]
  split_ifs <;> simp [List.length_tail] <;> omega

theorem stepMove_right_length_le (c : RawConfig M) :
    (stepMove M c).right.length ≤ c.right.length + 2 := by
  unfold stepMove
  simp only [List.headD_eq_head?_getD]
  split_ifs <;> simp [List.length_tail] <;> omega

theorem length_encRawConfig_eq (c : RawConfig M) :
    (encRawConfig M c).length =
      2 * (encWordWidth M.Γ * c.leftRev.length) + 1 +
        (2 * (encFintype M.Q c.state).length + 1 +
          encWordWidth M.Γ * c.right.length) := by
  rw [length_encRawConfig, length_encList_encFintype, length_encList_encFintype]

theorem length_encFintype_q_eq (q q' : M.Q) :
    (encFintype M.Q q).length = (encFintype M.Q q').length := by
  simp [length_encFintype]

/-- One `stepMove` grows the encoded raw configuration by at most
four symbol widths. -/
theorem length_encRawConfig_stepMove_le (c : RawConfig M) :
    (encRawConfig M (stepMove M c)).length ≤
      (encRawConfig M c).length + 4 * encWordWidth M.Γ := by
  have hL := stepMove_leftRev_length_le c
  have hR := stepMove_right_length_le c
  have hQ := length_encFintype_q_eq (stepMove M c).state c.state
  rw [length_encRawConfig_eq, length_encRawConfig_eq, hQ]
  have hLw : encWordWidth M.Γ * (stepMove M c).leftRev.length ≤
      encWordWidth M.Γ * (c.leftRev.length + 1) :=
    Nat.mul_le_mul_left _ hL
  have hRw : encWordWidth M.Γ * (stepMove M c).right.length ≤
      encWordWidth M.Γ * (c.right.length + 2) :=
    Nat.mul_le_mul_left _ hR
  have : 2 * (encWordWidth M.Γ * (c.leftRev.length + 1)) + 1 +
      (2 * (encFintype M.Q c.state).length + 1 +
        encWordWidth M.Γ * (c.right.length + 2)) =
      2 * (encWordWidth M.Γ * c.leftRev.length) + 1 +
        (2 * (encFintype M.Q c.state).length + 1 +
          encWordWidth M.Γ * c.right.length) + 4 * encWordWidth M.Γ := by
    ring
  omega

theorem length_encRawConfig_stepRaw_le (c : RawConfig M) :
    (encRawConfig M (stepRaw M c)).length ≤
      (encRawConfig M c).length + 4 * encWordWidth M.Γ := by
  rw [stepRaw_eq_stepMove]
  split_ifs
  · exact Nat.le_add_right _ _
  · exact length_encRawConfig_stepMove_le c

/-! ### Polynomial-time certificate for `stepRaw` -/

theorem isHaltingState_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => decide (M.IsHaltingState c.state))
      (encRawConfig M) encBool :=
  (of_finite (encIn := encFintype M.Q) (encOut := encBool)
      (fun q => decide (M.IsHaltingState q))).comp rawConfig_state_polyTime

theorem scanned_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => c.right.headD M.blank)
      (encRawConfig M) (encFintype M.Γ) :=
  listHeadDWithInput rawConfig_right_polyTime (const M.blank)

theorem delta_polyTime :
    ComputableInPolyTime
      (fun c : RawConfig M => M.δ c.state (c.right.headD M.blank))
      (encRawConfig M)
      (encPair (encFintype M.Q) (encPair (encFintype M.Γ) (encFintype Dir))) :=
  (of_finite (encIn := encPair (encFintype M.Q) (encFintype M.Γ))
      (encOut := encPair (encFintype M.Q) (encPair (encFintype M.Γ) (encFintype Dir)))
      (fun p : M.Q × M.Γ => M.δ p.1 p.2)).comp
    (rawConfig_state_polyTime.prod scanned_polyTime)

theorem delta_state_polyTime :
    ComputableInPolyTime
      (fun c : RawConfig M => (M.δ c.state (c.right.headD M.blank)).1)
      (encRawConfig M) (encFintype M.Q) :=
  (fst (encFintype M.Q) (encPair (encFintype M.Γ) (encFintype Dir))).comp
    delta_polyTime

theorem delta_symbol_polyTime :
    ComputableInPolyTime
      (fun c : RawConfig M => (M.δ c.state (c.right.headD M.blank)).2.1)
      (encRawConfig M) (encFintype M.Γ) :=
  (fst (encFintype M.Γ) (encFintype Dir)).comp
    ((snd (encFintype M.Q) (encPair (encFintype M.Γ) (encFintype Dir))).comp
      delta_polyTime)

theorem delta_dir_polyTime :
    ComputableInPolyTime
      (fun c : RawConfig M => (M.δ c.state (c.right.headD M.blank)).2.2)
      (encRawConfig M) (encFintype Dir) :=
  (snd (encFintype M.Γ) (encFintype Dir)).comp
    ((snd (encFintype M.Q) (encPair (encFintype M.Γ) (encFintype Dir))).comp
      delta_polyTime)

theorem dir_isRight_polyTime :
    ComputableInPolyTime
      (fun c : RawConfig M =>
        decide ((M.δ c.state (c.right.headD M.blank)).2.2 = Dir.right))
      (encRawConfig M) encBool :=
  (of_finite (encIn := encFintype Dir) (encOut := encBool)
      (fun d => decide (d = Dir.right))).comp delta_dir_polyTime

theorem right_tail_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => c.right.tail)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
  (listTail (encFintype M.Γ)).comp rawConfig_right_polyTime

theorem left_tail_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => c.leftRev.tail)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
  (listTail (encFintype M.Γ)).comp rawConfig_leftRev_polyTime

theorem left_headD_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => c.leftRev.headD M.blank)
      (encRawConfig M) (encFintype M.Γ) :=
  listHeadDWithInput rawConfig_leftRev_polyTime (const M.blank)

theorem right_isEmpty_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => c.right.tail.isEmpty)
      (encRawConfig M) encBool :=
  (listIsEmpty' (encFintype M.Γ)).comp right_tail_polyTime

theorem left_isEmpty_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => c.leftRev.isEmpty)
      (encRawConfig M) encBool :=
  (listIsEmpty' (encFintype M.Γ)).comp rawConfig_leftRev_polyTime

theorem cons_left_polyTime :
    ComputableInPolyTime
      (fun c : RawConfig M =>
        (M.δ c.state (c.right.headD M.blank)).2.1 :: c.leftRev)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
  (cons (encFintype M.Γ)).comp (delta_symbol_polyTime.prod rawConfig_leftRev_polyTime)

theorem right_after_rightMove_polyTime :
    ComputableInPolyTime
      (fun c : RawConfig M =>
        if c.right.tail.isEmpty then [M.blank] else c.right.tail)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
  ite (encC := encBool) right_isEmpty_polyTime (const [M.blank]) right_tail_polyTime

theorem right_after_leftMove_empty_polyTime :
    ComputableInPolyTime
      (fun c : RawConfig M =>
        M.blank :: (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
  (cons (encFintype M.Γ)).comp
    ((const (encIn := encRawConfig M) (encOut := encFintype M.Γ) M.blank).prod
      ((cons (encFintype M.Γ)).comp (delta_symbol_polyTime.prod right_tail_polyTime)))

theorem right_after_leftMove_nonempty_polyTime :
    ComputableInPolyTime
      (fun c : RawConfig M =>
        c.leftRev.headD M.blank ::
          (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
  (cons (encFintype M.Γ)).comp
    (left_headD_polyTime.prod
      ((cons (encFintype M.Γ)).comp (delta_symbol_polyTime.prod right_tail_polyTime)))

theorem stepMove_polyTime :
    ComputableInPolyTime (stepMove M) (encRawConfig M) (encRawConfig M) := by
  have hleftR : ComputableInPolyTime
      (fun c : RawConfig M =>
        (M.δ c.state (c.right.headD M.blank)).2.1 :: c.leftRev)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
    cons_left_polyTime
  have hleftLempty : ComputableInPolyTime (fun _ : RawConfig M => ([] : List M.Γ))
      (encRawConfig M) (encList (encFintype M.Γ)) :=
    const _
  have hleftL : ComputableInPolyTime
      (fun c : RawConfig M =>
        if c.leftRev.isEmpty then [] else c.leftRev.tail)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
    ite (encC := encBool) left_isEmpty_polyTime hleftLempty left_tail_polyTime
  have hrightL : ComputableInPolyTime
      (fun c : RawConfig M =>
        if c.leftRev.isEmpty then
          M.blank :: (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail
        else
          c.leftRev.headD M.blank ::
            (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
    ite (encC := encBool) left_isEmpty_polyTime
      right_after_leftMove_empty_polyTime right_after_leftMove_nonempty_polyTime
  have hcfgR : ComputableInPolyTime
      (fun c : RawConfig M =>
        RawConfig.mk
          ((M.δ c.state (c.right.headD M.blank)).2.1 :: c.leftRev)
          (M.δ c.state (c.right.headD M.blank)).1
          (if c.right.tail.isEmpty then [M.blank] else c.right.tail))
      (encRawConfig M) (encRawConfig M) :=
    rawConfig_of_pair.comp
      (hleftR.prod (delta_state_polyTime.prod right_after_rightMove_polyTime))
  have hcfgL : ComputableInPolyTime
      (fun c : RawConfig M =>
        RawConfig.mk
          (if c.leftRev.isEmpty then [] else c.leftRev.tail)
          (M.δ c.state (c.right.headD M.blank)).1
          (if c.leftRev.isEmpty then
            M.blank :: (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail
          else
            c.leftRev.headD M.blank ::
              (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail))
      (encRawConfig M) (encRawConfig M) :=
    rawConfig_of_pair.comp
      (hleftL.prod (delta_state_polyTime.prod hrightL))
  have hmove : ComputableInPolyTime
      (fun c : RawConfig M =>
        if decide ((M.δ c.state (c.right.headD M.blank)).2.2 = Dir.right) then
          RawConfig.mk
            ((M.δ c.state (c.right.headD M.blank)).2.1 :: c.leftRev)
            (M.δ c.state (c.right.headD M.blank)).1
            (if c.right.tail.isEmpty then [M.blank] else c.right.tail)
        else
          RawConfig.mk
            (if c.leftRev.isEmpty then [] else c.leftRev.tail)
            (M.δ c.state (c.right.headD M.blank)).1
            (if c.leftRev.isEmpty then
              M.blank :: (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail
            else
              c.leftRev.headD M.blank ::
                (M.δ c.state (c.right.headD M.blank)).2.1 :: c.right.tail))
      (encRawConfig M) (encRawConfig M) :=
    ite (encC := encBool) dir_isRight_polyTime hcfgR hcfgL
  refine hmove.of_enc_eq fun c => ?_
  unfold stepMove
  simp only [decide_eq_true_eq, List.isEmpty_iff]
  split_ifs <;> rfl

theorem stepRaw_polyTime :
    ComputableInPolyTime (stepRaw M) (encRawConfig M) (encRawConfig M) := by
  have hid : ComputableInPolyTime (fun c : RawConfig M => c)
      (encRawConfig M) (encRawConfig M) :=
    id'
  have hite : ComputableInPolyTime
      (fun c : RawConfig M =>
        if decide (M.IsHaltingState c.state) then c else stepMove M c)
      (encRawConfig M) (encRawConfig M) :=
    ite (encC := encBool) isHaltingState_polyTime hid stepMove_polyTime
  refine hite.of_enc_eq fun c => ?_
  simp [stepRaw_eq_stepMove, decide_eq_true_eq]

end Env
