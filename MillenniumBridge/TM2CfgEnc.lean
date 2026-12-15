/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import MillenniumBridge.TM2Live
import MillenniumBridge.TM2Space
import MillenniumBridge.Encodings
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Encodings of live TM2 configurations

A `SimCfg` is encoded as the pair of its label, internal state, and the
dependent table of live stacks. The code of each live symbol has constant
width, so a single `push` grows the encoded configuration by a machine
constant, and one compiled TM2 step grows it by a constant times
`finTM2PushBound`.
-/

open Cslib
open Cslib.Encoding hiding encOption length_encList
open Turing Turing.TM2 Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {tm : FinTM2}

instance : Fintype tm.K := tm.kFin
instance : Fintype tm.Λ := tm.ΛFin
instance : Fintype tm.σ := tm.σFin

/-- Encoding of a live stack symbol. -/
noncomputable def encLive (tm : FinTM2) (k : tm.K) : Live tm k ↪ List Bool :=
  letI := Live.fintype tm k
  encFintype (Live tm k)

/-- Encoding of the full live stack table. -/
noncomputable def encStacks (tm : FinTM2) :
    (∀ k : tm.K, List (Live tm k)) ↪ List Bool :=
  letI := tm.kFin
  encDPi (fun k => encList (encLive tm k))

/-- The tuple underlying a simulated configuration. -/
def SimCfg.tuple (c : SimCfg tm) :
    Option tm.Λ × tm.σ × (∀ k : tm.K, List (Live tm k)) :=
  (c.lbl, c.st, c.stk)

theorem SimCfg.tuple_injective (tm : FinTM2) :
    Function.Injective (SimCfg.tuple (tm := tm)) := by
  intro c₁ c₂ h
  cases c₁
  cases c₂
  injection h with h₁ h₂
  injection h₂ with h₂ h₃
  subst h₁ h₂ h₃
  rfl

/-- Reconstruct a simulated configuration from its tuple. -/
def SimCfg.ofTuple
    (p : Option tm.Λ × tm.σ × (∀ k : tm.K, List (Live tm k))) : SimCfg tm :=
  ⟨p.1, p.2.1, p.2.2⟩

@[simp] theorem SimCfg.ofTuple_tuple (c : SimCfg tm) :
    SimCfg.ofTuple (SimCfg.tuple c) = c := by
  cases c
  rfl

@[simp] theorem SimCfg.tuple_ofTuple
    (p : Option tm.Λ × tm.σ × (∀ k : tm.K, List (Live tm k))) :
    SimCfg.tuple (SimCfg.ofTuple p) = p :=
  rfl

/-- Encoding of a simulated TM2 configuration. -/
noncomputable def encSimCfg (tm : FinTM2) : SimCfg tm ↪ List Bool :=
  letI := tm.ΛFin
  letI := tm.σFin
  letI := tm.kFin
  Function.Embedding.trans
    ⟨SimCfg.tuple, SimCfg.tuple_injective tm⟩
    (encPair (encOption (encFintype tm.Λ))
      (encPair (encFintype tm.σ) (encStacks tm)))

theorem encSimCfg_apply (c : SimCfg tm) :
    encSimCfg tm c =
      encPair (encOption (encFintype tm.Λ))
        (encPair (encFintype tm.σ) (encStacks tm))
        (SimCfg.tuple c) :=
  rfl

/-- Maximum encoded width of a live symbol on any stack. -/
noncomputable def liveCodeLen (tm : FinTM2) : ℕ :=
  letI := tm.kFin
  (Finset.univ : Finset tm.K).sup fun k =>
    letI := Live.fintype tm k
    Nat.clog 2 (Fintype.card (Live tm k))

theorem length_encLive_le (tm : FinTM2) (k : tm.K) (x : Live tm k) :
    (encLive tm k x).length ≤ liveCodeLen tm := by
  let _ := tm.kFin
  let _ := Live.fintype tm k
  have hcard :
      Nat.clog 2 (Fintype.card (Live tm k)) ≤ liveCodeLen tm :=
    Finset.le_sup (f := fun k =>
      letI := Live.fintype tm k
      Nat.clog 2 (Fintype.card (Live tm k))) (Finset.mem_univ k)
  simpa [encLive, length_encFintype] using hcard

/-- Growth of an encoded list caused by consing one live symbol. -/
noncomputable def liveConsGrowth (tm : FinTM2) : ℕ :=
  2 * liveCodeLen tm + 1

theorem length_encList_cons_live (tm : FinTM2) (k : tm.K)
    (x : Live tm k) (xs : List (Live tm k)) :
    (encList (encLive tm k) (x :: xs)).length ≤
      (encList (encLive tm k) xs).length + liveConsGrowth tm := by
  have hx := length_encLive_le tm k x
  have hlen := MultiTapeTM.length_encList (encLive tm k) (x :: xs)
  have hlen' := MultiTapeTM.length_encList (encLive tm k) xs
  simp [liveConsGrowth, List.map_cons] at hlen hlen' ⊢
  omega

/-- Additive growth of an encoded `SimCfg` under one compiled TM2 step.
Each of at most `finTM2PushBound` pushes grows the dependent table by
twice `liveConsGrowth`, and a label change is charged a fixed option
width. -/
noncomputable def tm2CfgStepGrowth (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  2 * liveConsGrowth tm * finTM2PushBound tm +
    2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1)

/-! ### Polynomial-time projections and constructors -/

theorem computable_tuple :
    ComputableInPolyTime (SimCfg.tuple (tm := tm)) (encSimCfg tm)
      (encPair (encOption (encFintype tm.Λ))
        (encPair (encFintype tm.σ) (encStacks tm))) :=
  of_eq fun _ => rfl

theorem computable_ofTuple :
    ComputableInPolyTime (SimCfg.ofTuple (tm := tm))
      (encPair (encOption (encFintype tm.Λ))
        (encPair (encFintype tm.σ) (encStacks tm)))
      (encSimCfg tm) :=
  of_eq fun p => by
    simp [encSimCfg_apply]

theorem computable_lbl :
    ComputableInPolyTime (fun c : SimCfg tm => c.lbl) (encSimCfg tm)
      (encOption (encFintype tm.Λ)) := by
  have hfst :=
    fst (encOption (encFintype tm.Λ))
      (encPair (encFintype tm.σ) (encStacks tm))
  exact hfst.comp computable_tuple

theorem computable_st :
    ComputableInPolyTime (fun c : SimCfg tm => c.st) (encSimCfg tm)
      (encFintype tm.σ) := by
  have hmid :=
    snd (encOption (encFintype tm.Λ))
      (encPair (encFintype tm.σ) (encStacks tm))
  have hfst :=
    fst (encFintype tm.σ) (encStacks tm)
  exact hfst.comp (hmid.comp computable_tuple)

theorem computable_stk :
    ComputableInPolyTime (fun c : SimCfg tm => c.stk) (encSimCfg tm)
      (encStacks tm) := by
  have hmid :=
    snd (encOption (encFintype tm.Λ))
      (encPair (encFintype tm.σ) (encStacks tm))
  have hsnd :=
    snd (encFintype tm.σ) (encStacks tm)
  exact hsnd.comp (hmid.comp computable_tuple)

theorem computable_stk_apply (k : tm.K) :
    ComputableInPolyTime (fun c : SimCfg tm => c.stk k) (encSimCfg tm)
      (encList (encLive tm k)) := by
  let _ := tm.kFin
  exact (dpi_apply (fun k => encList (encLive tm k)) k).comp computable_stk

/-- Rebuild a configuration from computed fields. -/
theorem computable_mk
    {α : Type} {encIn : α ↪ List Bool}
    {lbl : α → Option tm.Λ} {st : α → tm.σ}
    {stk : α → ∀ k : tm.K, List (Live tm k)}
    (hlbl : ComputableInPolyTime lbl encIn
      (encOption (encFintype tm.Λ)))
    (hst : ComputableInPolyTime st encIn
      (encFintype tm.σ))
    (hstk : ComputableInPolyTime stk encIn (encStacks tm)) :
    ComputableInPolyTime
      (fun a => SimCfg.mk (lbl a) (st a) (stk a)) encIn (encSimCfg tm) := by
  have hpair : ComputableInPolyTime (fun a => (st a, stk a)) encIn
      (encPair (encFintype tm.σ) (encStacks tm)) :=
    hst.prod hstk
  have htriple : ComputableInPolyTime
      (fun a => (lbl a, st a, stk a)) encIn
      (encPair (encOption (encFintype tm.Λ))
        (encPair (encFintype tm.σ) (encStacks tm))) :=
    hlbl.prod hpair
  exact computable_ofTuple.comp htriple

/-- Set the label, keeping the internal state and stacks. -/
theorem computable_setLbl
    {α : Type} {encIn : α ↪ List Bool}
    {c : α → SimCfg tm} {lbl : α → Option tm.Λ}
    (hc : ComputableInPolyTime c encIn (encSimCfg tm))
    (hlbl : ComputableInPolyTime lbl encIn
      (encOption (encFintype tm.Λ))) :
    ComputableInPolyTime (fun a => SimCfg.mk (lbl a) (c a).st (c a).stk)
      encIn (encSimCfg tm) :=
  computable_mk hlbl (computable_st.comp hc) (computable_stk.comp hc)

/-- Set the internal state, keeping the label and stacks. -/
theorem computable_setSt
    {α : Type} {encIn : α ↪ List Bool}
    {c : α → SimCfg tm} {st : α → tm.σ}
    (hc : ComputableInPolyTime c encIn (encSimCfg tm))
    (hst : ComputableInPolyTime st encIn
      (encFintype tm.σ)) :
    ComputableInPolyTime (fun a => SimCfg.mk (c a).lbl (st a) (c a).stk)
      encIn (encSimCfg tm) :=
  computable_mk (computable_lbl.comp hc) hst (computable_stk.comp hc)

/-- Set the stack table, keeping the label and internal state. -/
theorem computable_setStk
    {α : Type} {encIn : α ↪ List Bool}
    {c : α → SimCfg tm} {stk : α → ∀ k : tm.K, List (Live tm k)}
    (hc : ComputableInPolyTime c encIn (encSimCfg tm))
    (hstk : ComputableInPolyTime stk encIn (encStacks tm)) :
    ComputableInPolyTime (fun a => SimCfg.mk (c a).lbl (c a).st (stk a))
      encIn (encSimCfg tm) :=
  computable_mk (computable_lbl.comp hc) (computable_st.comp hc) hstk

/-- Update a single live stack. -/
theorem computable_updateStk
    {α : Type} {encIn : α ↪ List Bool}
    {c : α → SimCfg tm} (k : tm.K) {xs : α → List (Live tm k)}
    (hc : ComputableInPolyTime c encIn (encSimCfg tm))
    (hxs : ComputableInPolyTime xs encIn (encList (encLive tm k))) :
    ComputableInPolyTime
      (fun a => SimCfg.mk (c a).lbl (c a).st (Function.update (c a).stk k (xs a)))
      encIn (encSimCfg tm) := by
  let _ := tm.kFin
  exact computable_setStk hc (dpi_update (computable_stk.comp hc) hxs)

/-- Cons a computed live symbol onto a computed stack. -/
theorem computable_consLive
    {α : Type} {encIn : α ↪ List Bool} {k : tm.K}
    {x : α → Live tm k} {xs : α → List (Live tm k)}
    (hx : ComputableInPolyTime x encIn (encLive tm k))
    (hxs : ComputableInPolyTime xs encIn (encList (encLive tm k))) :
    ComputableInPolyTime (fun a => x a :: xs a) encIn (encList (encLive tm k)) := by
  simpa [Function.comp_def] using (cons (encLive tm k)).comp (hx.prod hxs)

/-- Every function out of a finite type, encoded with `encFintype` or
`encLive`, is polynomial-time. -/
theorem computable_ofFinite_sigma
    {β : Type*} {encOut : β ↪ List Bool} (f : tm.σ → β) :
    ComputableInPolyTime f (encFintype tm.σ) encOut :=
  letI := tm.σFin
  of_finite f
