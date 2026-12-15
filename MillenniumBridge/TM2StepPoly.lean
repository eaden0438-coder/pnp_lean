/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import MillenniumBridge.TM2CfgEnc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

/-!
# Polynomial-time compiled TM2 steps on live configurations

`runStmt` interprets one `Stmt` on a `SimCfg`, and `simStep` is the
padded machine step (the identity on a halted configuration). Both are
`ComputableInPolyTime` relative to `encSimCfg`, and `simStep` grows the
encoded configuration by at most `tm2CfgStepGrowth`.
-/

open Cslib
open Cslib.Encoding hiding encOption length_encList
open Turing Turing.TM2 Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {tm : FinTM2}

instance : Fintype tm.K := tm.kFin
instance : Fintype tm.Λ := tm.ΛFin
instance : Fintype tm.σ := tm.σFin

/-- Interpret a program statement on a live configuration. -/
noncomputable def runStmt :
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) → InProgram tm q → SimCfg tm → SimCfg tm
  | .push k f q, hq, c =>
      let x : Live tm k := ⟨f c.st, mem_liveSet_of_push hq c.st⟩
      runStmt q (InProgram.of_push hq)
        (SimCfg.mk c.lbl c.st (Function.update c.stk k (x :: c.stk k)))
  | .peek k f q, hq, c =>
      runStmt q (InProgram.of_peek hq)
        (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val)) c.stk)
  | .pop k f q, hq, c =>
      runStmt q (InProgram.of_pop hq)
        (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
          (Function.update c.stk k (c.stk k).tail))
  | .load a q, hq, c =>
      runStmt q (InProgram.of_load hq) (SimCfg.mk c.lbl (a c.st) c.stk)
  | .branch p q₁ q₂, hq, c =>
      if p c.st then
        runStmt q₁ (InProgram.of_branch_left hq) c
      else
        runStmt q₂ (InProgram.of_branch_right hq) c
  | .goto f, _, c =>
      SimCfg.mk (some (f c.st)) c.st c.stk
  | .halt, _, c =>
      SimCfg.mk none c.st c.stk

/-- One padded TM2 step: a halted configuration is left unchanged. -/
noncomputable def simStep (c : SimCfg tm) : SimCfg tm :=
  match c.lbl with
  | none => c
  | some l => runStmt (tm.m l) (InProgram.of_root tm l) c

/-- Forget liveness after `runStmt` and recover `stepAux`. -/
theorem map_val_update_cons (c : SimCfg tm) (k : tm.K) (x : Live tm k) :
    (fun k' => (Function.update c.stk k (x :: c.stk k) k').map Subtype.val) =
      Function.update (fun k' => (c.stk k').map Subtype.val) k
        (x.val :: (c.stk k).map Subtype.val) := by
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp [Function.update_self, List.map_cons]
  · simp [Function.update_of_ne hk]

theorem map_val_update_tail (c : SimCfg tm) (k : tm.K) :
    (fun k' => (Function.update c.stk k (c.stk k).tail k').map Subtype.val) =
      Function.update (fun k' => (c.stk k').map Subtype.val) k
        ((c.stk k).map Subtype.val).tail := by
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp [Function.update_self, List.map_tail]
  · simp [Function.update_of_ne hk]

theorem toCfg_runStmt (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : InProgram tm q)
    (c : SimCfg tm) :
    (runStmt q hq c).toCfg =
      (stepAux q c.st (fun k => (c.stk k).map Subtype.val) : tm.Cfg) := by
  induction q generalizing c with
  | push k f q ih =>
      dsimp [runStmt]
      rw [ih]
      refine congrArg _ ?_
      exact map_val_update_cons c k ⟨f c.st, mem_liveSet_of_push hq c.st⟩
  | peek k f q ih =>
      have hhead :
          Option.map Subtype.val (c.stk k).head? =
            (List.map Subtype.val (c.stk k)).head? := by
        cases c.stk k <;> simp
      dsimp [runStmt]
      rw [ih, hhead, stepAux]
  | pop k f q ih =>
      have hhead :
          Option.map Subtype.val (c.stk k).head? =
            (List.map Subtype.val (c.stk k)).head? := by
        cases c.stk k <;> simp
      dsimp [runStmt]
      rw [ih, hhead, map_val_update_tail, stepAux]
  | load a q ih =>
      dsimp [runStmt]
      rw [ih, stepAux]
  | branch p q₁ q₂ ih₁ ih₂ =>
      dsimp [runStmt]
      split_ifs with hp
      · rw [ih₁, stepAux]
        simp [hp, Bool.cond_true]
        rfl
      · have : p c.st = false := Bool.eq_false_iff.mpr hp
        rw [ih₂, stepAux]
        simp [this, Bool.cond_false]
        rfl
  | goto f =>
      rfl
  | halt =>
      rfl

theorem toCfg_simStep (c : SimCfg tm) :
    (simStep (tm := tm) c).toCfg = (tm.step c.toCfg).getD c.toCfg := by
  cases c with
  | mk lab st stk =>
    cases lab with
    | none =>
        dsimp [simStep, FinTM2.step, Turing.TM2.step, SimCfg.toCfg, Option.getD]
    | some l =>
        dsimp [simStep, FinTM2.step, Turing.TM2.step, SimCfg.toCfg, Option.getD]
        exact toCfg_runStmt (tm.m l) (InProgram.of_root tm l)
          ⟨some l, st, stk⟩

/-- Iterating the padded step corresponds to iterating `simStep`. -/
theorem toCfg_iterate_simStep (c : SimCfg tm) (n : ℕ) :
    (simStep (tm := tm)^[n] c).toCfg =
      (fun cfg : tm.Cfg => (tm.step cfg).getD cfg)^[n] c.toCfg := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact toCfg_simStep _

/-! ### Polynomial-time compiled interpretation -/

theorem computable_runStmt (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
    (hq : InProgram tm q) :
    ComputableInPolyTime (runStmt (tm := tm) q hq) (encSimCfg tm) (encSimCfg tm) := by
  induction q with
  | push k f q ih =>
      have hx : ComputableInPolyTime
          (fun c : SimCfg tm => (⟨f c.st, mem_liveSet_of_push hq c.st⟩ : Live tm k))
          (encSimCfg tm) (encLive tm k) :=
        (of_finite (fun v : tm.σ => (⟨f v, mem_liveSet_of_push hq v⟩ : Live tm k))).comp
          computable_st
      have hcons := computable_consLive hx (computable_stk_apply k)
      have hupd := computable_updateStk (k := k) (c := fun c : SimCfg tm => c)
        (xs := fun c => (⟨f c.st, mem_liveSet_of_push hq c.st⟩ : Live tm k) :: c.stk k)
        (id' (encIn := encSimCfg tm)) hcons
      exact (ih (InProgram.of_push hq)).comp hupd
  | peek k f q ih =>
      have hhead : ComputableInPolyTime
          (fun c : SimCfg tm => (c.stk k).head?) (encSimCfg tm)
          (encOption (encLive tm k)) :=
        (head? (encLive tm k)).comp (computable_stk_apply k)
      have hf : ComputableInPolyTime
          (fun p : tm.σ × Option (Live tm k) => f p.1 (p.2.map Subtype.val))
          (encPair (encFintype tm.σ) (encOption (encLive tm k)))
          (encFintype tm.σ) :=
        of_finite _
      have harg : ComputableInPolyTime
          (fun c : SimCfg tm => (c.st, (c.stk k).head?)) (encSimCfg tm)
          (encPair (encFintype tm.σ) (encOption (encLive tm k))) :=
        computable_st.prod hhead
      have hst := hf.comp harg
      have hcfg := computable_setSt (c := fun c : SimCfg tm => c)
        (id' (encIn := encSimCfg tm)) hst
      exact (ih (InProgram.of_peek hq)).comp hcfg
  | pop k f q ih =>
      have hhead : ComputableInPolyTime
          (fun c : SimCfg tm => (c.stk k).head?) (encSimCfg tm)
          (encOption (encLive tm k)) :=
        (head? (encLive tm k)).comp (computable_stk_apply k)
      have hf : ComputableInPolyTime
          (fun p : tm.σ × Option (Live tm k) => f p.1 (p.2.map Subtype.val))
          (encPair (encFintype tm.σ) (encOption (encLive tm k)))
          (encFintype tm.σ) :=
        of_finite _
      have hst := hf.comp (computable_st.prod hhead)
      have htail : ComputableInPolyTime
          (fun c : SimCfg tm => (c.stk k).tail) (encSimCfg tm)
          (encList (encLive tm k)) :=
        (listTail (encLive tm k)).comp (computable_stk_apply k)
      have hcfg' : ComputableInPolyTime
          (fun c : SimCfg tm =>
            SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
              (Function.update c.stk k (c.stk k).tail))
          (encSimCfg tm) (encSimCfg tm) := by
        have hsetst := computable_setSt (c := fun c : SimCfg tm => c)
          (id' (encIn := encSimCfg tm)) hst
        have hupd := computable_updateStk (k := k)
          (c := fun c : SimCfg tm =>
            SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val)) c.stk)
          (xs := fun c => (c.stk k).tail) hsetst
          ((listTail (encLive tm k)).comp (computable_stk_apply k))
        exact hupd
      exact (ih (InProgram.of_pop hq)).comp hcfg'
  | load a q ih =>
      have ha : ComputableInPolyTime
          (fun c : SimCfg tm => a c.st) (encSimCfg tm) (encFintype tm.σ) :=
        (of_finite a).comp computable_st
      have hcfg := computable_setSt (c := fun c : SimCfg tm => c)
        (id' (encIn := encSimCfg tm)) ha
      exact (ih (InProgram.of_load hq)).comp hcfg
  | branch p q₁ q₂ ih₁ ih₂ =>
      have hp : ComputableInPolyTime
          (fun c : SimCfg tm => p c.st) (encSimCfg tm) encBool :=
        (of_finite p).comp computable_st
      exact (hp.ite (ih₁ (InProgram.of_branch_left hq))
        (ih₂ (InProgram.of_branch_right hq)))
  | goto f =>
      have hf : ComputableInPolyTime
          (fun c : SimCfg tm => f c.st) (encSimCfg tm) (encFintype tm.Λ) :=
        (of_finite f).comp computable_st
      have hsome : ComputableInPolyTime
          (fun c : SimCfg tm => some (f c.st)) (encSimCfg tm)
          (encOption (encFintype tm.Λ)) :=
        (optionSome (encFintype tm.Λ)).comp hf
      exact computable_setLbl (c := fun c : SimCfg tm => c)
        (id' (encIn := encSimCfg tm)) hsome
  | halt =>
      exact computable_setLbl (c := fun c : SimCfg tm => c)
        (id' (encIn := encSimCfg tm))
        (const (encIn := encSimCfg tm) (encOut := encOption (encFintype tm.Λ)) none)

noncomputable def simStepBranch (lab : Option tm.Λ) (c : SimCfg tm) : SimCfg tm :=
  match lab with
  | none => c
  | some l => runStmt (tm.m l) (InProgram.of_root tm l) c

theorem simStep_eq_branch (c : SimCfg tm) :
    simStep (tm := tm) c = simStepBranch (tm := tm) c.lbl c := by
  cases h : c.lbl <;> simp [simStep, simStepBranch, h]

theorem computable_simStepBranch (lab : Option tm.Λ) :
    ComputableInPolyTime (simStepBranch (tm := tm) lab) (encSimCfg tm) (encSimCfg tm) := by
  cases lab with
  | none =>
      exact of_enc_eq (f := fun c : SimCfg tm => c)
        (g := simStepBranch (tm := tm) none) (id' (encIn := encSimCfg tm))
        (fun _ => rfl)
  | some l =>
      exact of_enc_eq (f := runStmt (tm.m l) (InProgram.of_root tm l))
        (g := simStepBranch (tm := tm) (some l))
        (computable_runStmt (tm.m l) (InProgram.of_root tm l))
        (fun _ => rfl)

theorem computable_simStep :
    ComputableInPolyTime (simStep (tm := tm)) (encSimCfg tm) (encSimCfg tm) := by
  have h : ComputableInPolyTime
      (fun c : SimCfg tm => simStepBranch (tm := tm) c.lbl c)
      (encSimCfg tm) (encSimCfg tm) :=
    finite_cases (tagEncoding := encOption (encFintype tm.Λ))
      (computable_lbl (tm := tm)) (computable_simStepBranch (tm := tm))
  exact of_enc_eq (f := fun c : SimCfg tm => simStepBranch (tm := tm) c.lbl c)
    (g := simStep (tm := tm)) h (fun c => by rw [simStep_eq_branch])
