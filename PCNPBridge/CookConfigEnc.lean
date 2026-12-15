/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import PCNP.CslibTMOutLang
import PCNP.Encoding

/-!
# Polynomial-time simulation of an official Cook configuration

A total “raw” configuration (tape + state, with a possibly empty right
tape) is encoded by `encFintype` / `encList`. Official configurations
inject into this type, and official `run` is iteration of the raw step.

This file proves the Cook-bound unary function and the raw initializer
are polynomial-time, and records official agreement with iteration of
`stepRaw`. The one-step `stepRaw` certificate and the assembled decider
are not claimed here.
-/

namespace Env

open Cslib.Encoding
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- A tape-and-state triple without the official `right_ne` invariant.
The simulator treats an empty right tape as a blank under the head. -/
structure RawConfig (M : TuringMachine σ) where
  leftRev : List M.Γ
  state : M.Q
  right : List M.Γ

variable {M : TuringMachine σ}

/-- Official configurations inject into raw triples. -/
def RawConfig.ofOfficial (c : Config M) : RawConfig M :=
  ⟨c.leftRev, c.state, c.right⟩

@[simp] theorem RawConfig.ofOfficial_state (c : Config M) :
    (RawConfig.ofOfficial c).state = c.state :=
  rfl

@[simp] theorem RawConfig.ofOfficial_leftRev (c : Config M) :
    (RawConfig.ofOfficial c).leftRev = c.leftRev :=
  rfl

@[simp] theorem RawConfig.ofOfficial_right (c : Config M) :
    (RawConfig.ofOfficial c).right = c.right :=
  rfl

/-- Encoding of a raw configuration as a framed triple. -/
noncomputable def encRawConfig (M : TuringMachine σ) : RawConfig M ↪ List Bool :=
  ⟨fun c =>
      encPair (encList (encFintype M.Γ))
        (encPair (encFintype M.Q) (encList (encFintype M.Γ)))
        (c.leftRev, c.state, c.right),
    fun c₁ c₂ h => by
      have h' := (encPair (encList (encFintype M.Γ))
        (encPair (encFintype M.Q) (encList (encFintype M.Γ)))).injective h
      cases c₁; cases c₂; simp_all⟩

theorem encRawConfig_apply (c : RawConfig M) :
    encRawConfig M c =
      encPair (encList (encFintype M.Γ))
        (encPair (encFintype M.Q) (encList (encFintype M.Γ)))
        (c.leftRev, c.state, c.right) :=
  rfl

theorem length_encRawConfig (c : RawConfig M) :
    (encRawConfig M c).length =
      2 * (encList (encFintype M.Γ) c.leftRev).length + 1 +
        (2 * (encFintype M.Q c.state).length + 1 +
          (encList (encFintype M.Γ) c.right).length) := by
  simp [encRawConfig_apply, length_encPair]

theorem length_encList_encFintype_cons (a : M.Γ) (l : List M.Γ) :
    (encList (encFintype M.Γ) (a :: l)).length =
      (encList (encFintype M.Γ) l).length + encWordWidth M.Γ := by
  simp [encWordWidth, Cslib.Encoding.length_encList, length_encFintype]
  ac_rfl

theorem length_encList_encFintype_singleton (a : M.Γ) :
    (encList (encFintype M.Γ) [a]).length = encWordWidth M.Γ := by
  simp [encWordWidth, Cslib.Encoding.length_encList, length_encFintype]

/-- The official start configuration, as a raw triple. -/
def initRaw (M : TuringMachine σ) (w : List σ) : RawConfig M :=
  if w = [] then
    ⟨[], M.q0, [M.blank]⟩
  else
    ⟨[], M.q0, w.map M.embed⟩

theorem ofOfficial_init (w : List σ) :
    RawConfig.ofOfficial (init M w) = initRaw M w := by
  unfold init initRaw RawConfig.ofOfficial
  split_ifs <;> rfl

/-- Total one-step update: stay in a halting state; otherwise apply `δ`,
treating an empty right tape as a blank. -/
def stepRaw (M : TuringMachine σ) (c : RawConfig M) : RawConfig M :=
  if M.IsHaltingState c.state then c
  else
    let s := c.right.headD M.blank
    let q' := (M.δ c.state s).1
    let s' := (M.δ c.state s).2.1
    let dir := (M.δ c.state s).2.2
    let y := c.right.tail
    match dir with
    | .right =>
        ⟨s' :: c.leftRev, q', if y = [] then [M.blank] else y⟩
    | .left =>
        if c.leftRev = [] then
          ⟨[], q', M.blank :: s' :: y⟩
        else
          ⟨c.leftRev.tail, q', c.leftRev.headD M.blank :: s' :: y⟩

/-- Official `step` stays put once the configuration is already halting. -/
def stepHalt (M : TuringMachine σ) (c : Config M) : Config M :=
  if h : c.IsHalting then c else step M c h

theorem run_succ (w : List σ) (n : ℕ) :
    run M w (n + 1) = stepHalt M (run M w n) :=
  rfl

theorem ofOfficial_applyDelta (c : Config M) (q' : M.Q) (s' : M.Γ) (dir : Dir) :
    RawConfig.ofOfficial (applyDelta M c q' s' dir) =
      (let y := c.right.tail
        match dir with
        | .right =>
            ⟨s' :: c.leftRev, q', if y = [] then [M.blank] else y⟩
        | .left =>
            if c.leftRev = [] then
              ⟨[], q', M.blank :: s' :: y⟩
            else
              ⟨c.leftRev.tail, q', c.leftRev.headD M.blank :: s' :: y⟩) := by
  cases dir with
  | right =>
      dsimp [applyDelta, RawConfig.ofOfficial]
      split_ifs <;> rfl
  | left =>
      dsimp [applyDelta, RawConfig.ofOfficial]
      cases c.leftRev with
      | nil => rfl
      | cons a x' => simp [List.headD]

theorem headD_right_eq_scanned (c : Config M) :
    c.right.headD M.blank = c.scanned := by
  cases hr : c.right with
  | nil => exact (c.right_ne hr).elim
  | cons a t =>
      simp [Config.scanned, List.headD, hr]

theorem ofOfficial_stepHalt (c : Config M) :
    stepRaw M (RawConfig.ofOfficial c) = RawConfig.ofOfficial (stepHalt M c) := by
  by_cases h : c.IsHalting
  · rw [stepRaw, ite_eq_left (by simpa [RawConfig.ofOfficial_state, Config.IsHalting] using h)]
    simp [stepHalt, h]
  · rw [stepHalt, dite_eq_right h, step, stepRaw,
      ite_eq_right (by simpa [RawConfig.ofOfficial_state, Config.IsHalting] using h)]
    simp only [RawConfig.ofOfficial_leftRev, RawConfig.ofOfficial_right,
      RawConfig.ofOfficial_state]
    rw [headD_right_eq_scanned c]
    exact (ofOfficial_applyDelta c
      (M.δ c.state c.scanned).1
      (M.δ c.state c.scanned).2.1
      (M.δ c.state c.scanned).2.2).symm

theorem ofOfficial_run (w : List σ) :
    ∀ n, RawConfig.ofOfficial (run M w n) = (stepRaw M)^[n] (initRaw M w)
  | 0 => by simp [run, ofOfficial_init]
  | n + 1 => by
      rw [run_succ, Function.iterate_succ_apply', ← ofOfficial_run w n]
      exact (ofOfficial_stepHalt (run M w n)).symm

/-- After the official running time, the raw state is accepting iff `M` accepts. -/
theorem accepts_iff_stepRaw_state (w : List σ) {t : ℕ}
    (ht : tM M w = t) :
    Accepts M w ↔ ((stepRaw M)^[t] (initRaw M w)).state = M.qaccept := by
  have hfirst := first_halt_of_tM_eq (M := M) (w := w) ht
  rw [← ofOfficial_run, RawConfig.ofOfficial_state]
  exact accepts_iff_final_qaccept hfirst.1 hfirst.2

/-! ### Polynomial-time certificates for length and initialization -/

theorem rawConfig_as_pair :
    ComputableInPolyTime
      (fun c : RawConfig M => (c.leftRev, c.state, c.right))
      (encRawConfig M)
      (encPair (encList (encFintype M.Γ))
        (encPair (encFintype M.Q) (encList (encFintype M.Γ)))) :=
  of_eq fun _ => rfl

theorem rawConfig_of_pair :
    ComputableInPolyTime
      (fun p : List M.Γ × M.Q × List M.Γ => RawConfig.mk p.1 p.2.1 p.2.2)
      (encPair (encList (encFintype M.Γ))
        (encPair (encFintype M.Q) (encList (encFintype M.Γ))))
      (encRawConfig M) :=
  of_eq fun _ => rfl

theorem rawConfig_leftRev_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => c.leftRev)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
  (fst (encList (encFintype M.Γ))
    (encPair (encFintype M.Q) (encList (encFintype M.Γ)))).comp rawConfig_as_pair

theorem rawConfig_state_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => c.state)
      (encRawConfig M) (encFintype M.Q) :=
  (fst (encFintype M.Q) (encList (encFintype M.Γ))).comp
    ((snd (encList (encFintype M.Γ))
      (encPair (encFintype M.Q) (encList (encFintype M.Γ)))).comp rawConfig_as_pair)

theorem rawConfig_right_polyTime :
    ComputableInPolyTime (fun c : RawConfig M => c.right)
      (encRawConfig M) (encList (encFintype M.Γ)) :=
  (snd (encFintype M.Q) (encList (encFintype M.Γ))).comp
    ((snd (encList (encFintype M.Γ))
      (encPair (encFintype M.Q) (encList (encFintype M.Γ)))).comp rawConfig_as_pair)

theorem length_encWord_unary :
    ComputableInPolyTime (fun w : List σ => w.length) (encWord σ) encUnary :=
  (length_list (encFintype σ)).comp (of_eq (f := fun w : List σ => w)
    (encIn := encWord σ) (encOut := encList (encFintype σ)) fun _ => rfl)

/-- The official Cook time bound `n^k + k`, in unary, from `encWord`. -/
theorem cookBound_unary (k : ℕ) :
    ComputableInPolyTime (fun w : List σ => w.length ^ k + k)
      (encWord σ) encUnary :=
  unary_add' ((unary_pow k).comp length_encWord_unary)
    (const (encIn := encWord σ) (encOut := encUnary) k)

theorem initRaw_polyTime :
    ComputableInPolyTime (initRaw M) (encWord σ) (encRawConfig M) := by
  have hword : ComputableInPolyTime (fun w : List σ => w)
      (encWord σ) (encList (encFintype σ)) :=
    of_eq fun _ => rfl
  have hempty : ComputableInPolyTime (fun w : List σ => w.isEmpty)
      (encWord σ) encBool :=
    (listIsEmpty' (encFintype σ)).comp hword
  have hmap : ComputableInPolyTime (fun w : List σ => w.map M.embed)
      (encWord σ) (encList (encFintype M.Γ)) :=
    (map (of_finite (encIn := encFintype σ) (encOut := encFintype M.Γ) M.embed)).comp
      hword
  have hblank : ComputableInPolyTime (fun _ : List σ => [M.blank])
      (encWord σ) (encList (encFintype M.Γ)) :=
    const _
  have hright : ComputableInPolyTime
      (fun w : List σ => if w.isEmpty then [M.blank] else w.map M.embed)
      (encWord σ) (encList (encFintype M.Γ)) :=
    ite (encC := encBool) hempty hblank hmap
  have hleft : ComputableInPolyTime (fun _ : List σ => ([] : List M.Γ))
      (encWord σ) (encList (encFintype M.Γ)) :=
    const _
  have hq0 : ComputableInPolyTime (fun _ : List σ => M.q0)
      (encWord σ) (encFintype M.Q) :=
    const _
  have htriple : ComputableInPolyTime
      (fun w : List σ => (([] : List M.Γ), M.q0,
        if w.isEmpty then [M.blank] else w.map M.embed))
      (encWord σ)
      (encPair (encList (encFintype M.Γ))
        (encPair (encFintype M.Q) (encList (encFintype M.Γ)))) :=
    hleft.prod (hq0.prod hright)
  refine (rawConfig_of_pair.comp htriple).of_enc_eq fun w => ?_
  simp [initRaw]
  split_ifs <;> rfl

end Env
