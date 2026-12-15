/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import MillenniumBridge.TM2StepPoly
import MillenniumBridge.TM2Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# A timed FinTM2 run is a cslib `ComputableInPolyTime` function

Given `TM2ComputableInPolyTime ea encodeBool f` and an input encoding
`encIn a = encList (encFintype _) (ea a)`, the compiled live simulation
`simStep`, iterated for `h.time.eval (ea a).length` steps, is a cslib
polynomial-time computation of `f` with output encoding `encBool`.

The time and space bounds hidden in the resulting
`ComputableInPolyTime` certificate are majorized by the named
polynomials `tm2SimulationTimeBound` and `tm2SimulationSpaceBound`.
-/

open Cslib
open Cslib.Encoding hiding encOption length_encList
open Computability
open Turing Turing.TM2 Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped Polynomial

variable {tm : FinTM2}

instance : Fintype tm.K := tm.kFin
instance : Fintype tm.Λ := tm.ΛFin
instance : Fintype tm.σ := tm.σFin
instance : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

/-! ### Encoded-configuration length -/

theorem length_encOption_fintype_le (o : Option tm.Λ) :
    (encOption (encFintype tm.Λ) o).length ≤ Nat.clog 2 (Fintype.card tm.Λ) + 1 := by
  cases o with
  | none =>
      simp [MultiTapeTM.encOption]
  | some x =>
      simp [MultiTapeTM.encOption, length_encFintype]

theorem length_encList_live_le (k : tm.K) (xs : List (Live tm k)) :
    (encList (encLive tm k) xs).length ≤ liveConsGrowth tm * xs.length := by
  induction xs with
  | nil =>
      simp [MultiTapeTM.length_encList]
  | cons x xs ih =>
      have hx : (encList (encLive tm k) (x :: xs)).length ≤
          (encList (encLive tm k) xs).length + liveConsGrowth tm :=
        length_encList_cons_live (tm := tm) (k := k) x xs
      exact hx.trans (by
        simpa [Nat.mul_add, Nat.add_comm] using Nat.add_le_add_right ih (liveConsGrowth tm))

theorem length_encStacks_le (stk : ∀ k : tm.K, List (Live tm k)) (M : ℕ)
    (hM : ∀ k, (stk k).length ≤ M) :
    (encStacks tm stk).length ≤
      Fintype.card tm.K * (2 * (liveConsGrowth tm * M) + 1) := by
  unfold encStacks
  exact length_encDPi_le (fun k => encList (encLive tm k)) stk fun k =>
    (length_encList_live_le k (stk k)).trans (Nat.mul_le_mul_left _ (hM k))

/-- Uniform majorant for an encoded `SimCfg` in terms of the longest stack. -/
noncomputable def encSimCfgBound (tm : FinTM2) (maxLen : ℕ) : ℕ :=
  2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) + 1 +
    2 * Nat.clog 2 (Fintype.card tm.σ) + 1 +
    Fintype.card tm.K * (2 * (liveConsGrowth tm * maxLen) + 1)

theorem length_encSimCfg_le (c : SimCfg tm) :
    (encSimCfg tm c).length ≤
      encSimCfgBound tm (Finset.univ.sup fun k => (c.stk k).length) := by
  have hlbl := length_encOption_fintype_le (tm := tm) c.lbl
  have hst : (encFintype tm.σ c.st).length = Nat.clog 2 (Fintype.card tm.σ) :=
    length_encFintype _
  have hstk := length_encStacks_le c.stk (Finset.univ.sup fun k => (c.stk k).length)
    (fun k => Finset.le_sup (f := fun k => (c.stk k).length) (Finset.mem_univ k))
  have hlen :
      (encSimCfg tm c).length =
        2 * (encOption (encFintype tm.Λ) c.lbl).length + 1 +
          (2 * (encFintype tm.σ c.st).length + 1 + (encStacks tm c.stk).length) := by
    simp [encSimCfg_apply, length_encProd, SimCfg.tuple]
  rw [hlen]
  simp only [encSimCfgBound, hst]
  omega

/-! ### Initial configuration is polynomial-time -/

theorem computable_ofInputList :
    ComputableInPolyTime (SimCfg.ofInputList tm)
      (encList (encFintype (tm.Γ tm.k₀)))
      (encList (encLive tm tm.k₀)) :=
  map (of_finite fun x => (⟨x, mem_liveSet_of_input x⟩ : Live tm tm.k₀))

theorem computable_init_stacks :
    ComputableInPolyTime (fun xs => (SimCfg.init tm xs).stk)
      (encList (encFintype (tm.Γ tm.k₀))) (encStacks tm) := by
  refine dpi (fun k => ?_)
  if h : k = tm.k₀ then
    subst h
    have hinit : (fun xs => (SimCfg.init tm xs).stk tm.k₀) = SimCfg.ofInputList tm := by
      funext xs
      simp [SimCfg.init]
    simpa [hinit] using computable_ofInputList (tm := tm)
  else
    have hinit : (fun xs => (SimCfg.init tm xs).stk k) = fun _ => [] := by
      funext xs
      simp [SimCfg.init, h]
    simpa [hinit] using
      (const (encIn := encList (encFintype (tm.Γ tm.k₀)))
        (encOut := encList (encLive tm k)) ([] : List (Live tm k)))

theorem computable_init :
    ComputableInPolyTime (SimCfg.init tm)
      (encList (encFintype (tm.Γ tm.k₀))) (encSimCfg tm) :=
  computable_mk
    (const (some tm.main))
    (const tm.initialState)
    computable_init_stacks

/-! ### Padded official steps vs. `simStep` -/

/-- The official one-step map, padded to a total function. -/
def padStep (tm : FinTM2) (c : tm.Cfg) : tm.Cfg :=
  (tm.step c).getD c

theorem padStep_of_stepMap (c : tm.Cfg) (n : ℕ) {c' : tm.Cfg}
    (h : (finTM2StepMap tm)^[n] (some c) = some c') :
    (padStep tm)^[n] c = c' := by
  induction n generalizing c' with
  | zero =>
      simp [finTM2StepMap] at h
      cases h
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at h ⊢
      cases hmid : (finTM2StepMap tm)^[n] (some c) with
      | none =>
          have : (none : Option tm.Cfg).bind tm.step = some c' := by
            simpa [hmid, finTM2StepMap] using h
          cases this
      | some cm =>
          have hcm : (padStep tm)^[n] c = cm := ih (c' := cm) (by simp [hmid])
          rw [hcm]
          have : tm.step cm = some c' := by
            have : (some cm).bind tm.step = some c' := by
              simpa [hmid, finTM2StepMap] using h
            simpa [Option.bind] using this
          change (tm.step cm).getD cm = c'
          rw [this]
          simp [Option.getD]

theorem padStep_haltList (s : List (tm.Γ tm.k₁)) :
    padStep tm (haltList tm s) = haltList tm s := by
  change (tm.step (haltList tm s)).getD (haltList tm s) = haltList tm s
  have hnone : tm.step (haltList tm s) = (none : Option tm.Cfg) := by
    simp [FinTM2.step, Turing.TM2.step, haltList]
    rfl
  change (tm.step (haltList tm s)).getD (haltList tm s) = haltList tm s
  rw [hnone]
  simp [Option.getD]

theorem padStep_iterate_stable {c c' : tm.Cfg} {k n : ℕ}
    (hk : (padStep tm)^[k] c = c') (hhalt : tm.step c' = none) (hn : k ≤ n) :
    (padStep tm)^[n] c = c' := by
  have aux : ∀ i, (padStep tm)^[k + i] c = c' := by
    intro i
    induction i with
    | zero => simpa using hk
    | succ i ih =>
        rw [Nat.add_succ k i, Function.iterate_succ_apply', ih]
        change (tm.step c').getD c' = c'
        rw [hhalt]
        simp [Option.getD]
  have heq : n = k + (n - k) := (Nat.add_sub_of_le hn).symm
  rw [heq]
  exact aux (n - k)

theorem evalsToInTime_padStep (s : List (tm.Γ tm.k₀))
    (out : Option (List (tm.Γ tm.k₁))) {m : ℕ}
    (h : TM2OutputsInTime tm s out m) :
    ∃ t, t ≤ m ∧ (finTM2StepMap tm)^[t] (some (initList tm s)) = Option.map (haltList tm) out :=
  ⟨h.steps, h.steps_le_m, h.evals_in_steps⟩

/-! ### Extracting a Boolean output -/

/-- Read the Boolean on the output stack, defaulting to `false` if the stack is empty. -/
noncomputable def simOutBool {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    (c : SimCfg h.tm) : Bool :=
  ((c.stk h.tm.k₁).head?.map fun x => h.outputAlphabet (x.val)).getD false

theorem computable_simOutBool {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime (simOutBool h) (encSimCfg h.tm) encBool := by
  letI := h.tm.kFin
  letI := h.tm.ΛFin
  letI := h.tm.σFin
  have hstk : ComputableInPolyTime (fun c : SimCfg h.tm => c.stk h.tm.k₁)
      (encSimCfg h.tm) (encList (encLive h.tm h.tm.k₁)) :=
    computable_stk_apply (tm := h.tm) h.tm.k₁
  have hhead : ComputableInPolyTime
      (fun c : SimCfg h.tm => (c.stk h.tm.k₁).head?)
      (encSimCfg h.tm) (encOption (encLive h.tm h.tm.k₁)) :=
    (head? (encLive h.tm h.tm.k₁)).comp hstk
  have hbit : ComputableInPolyTime
      (fun x : Live h.tm h.tm.k₁ => h.outputAlphabet x.val)
      (encLive h.tm h.tm.k₁) encBool :=
    of_finite _
  have hmap : ComputableInPolyTime
      (fun c : SimCfg h.tm =>
        (c.stk h.tm.k₁).head?.map fun x => h.outputAlphabet x.val)
      (encSimCfg h.tm) (encOption encBool) :=
    optionMapWithInput (encB := encLive h.tm h.tm.k₁) (encC := encBool)
      hhead (hbit.comp (snd (encSimCfg h.tm) (encLive h.tm h.tm.k₁)))
  have hgot := optionGetDWithInput (encB := encBool) hmap
      (const (encIn := encSimCfg h.tm) (encOut := encBool) false)
  exact of_enc_eq (f := fun c : SimCfg h.tm =>
      ((c.stk h.tm.k₁).head?.map fun x => h.outputAlphabet x.val).getD false)
    (g := simOutBool h) hgot (fun _ => rfl)


/-! ### Encoded-configuration growth of one compiled step -/

theorem length_encSimCfg_eq (c : SimCfg tm) :
    (encSimCfg tm c).length =
      2 * (encOption (encFintype tm.Λ) c.lbl).length + 1 +
        (2 * (encFintype tm.σ c.st).length + 1 + (encStacks tm c.stk).length) := by
  simp [encSimCfg_apply, length_encProd, SimCfg.tuple]

theorem length_encSimCfg_setLbl (c : SimCfg tm) (lbl : Option tm.Λ) :
    (encSimCfg tm (SimCfg.mk lbl c.st c.stk)).length ≤
      (encSimCfg tm c).length + 2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := by
  rw [length_encSimCfg_eq, length_encSimCfg_eq]
  simp only
  have hnew := length_encOption_fintype_le (tm := tm) lbl
  omega

theorem length_encSimCfg_setSt (c : SimCfg tm) (st : tm.σ) :
    (encSimCfg tm (SimCfg.mk c.lbl st c.stk)).length =
      (encSimCfg tm c).length := by
  rw [length_encSimCfg_eq, length_encSimCfg_eq]
  simp [length_encFintype]

theorem length_encSimCfg_updateStk (c : SimCfg tm) (k : tm.K)
    (xs : List (Live tm k)) {g : ℕ}
    (hg : (encList (encLive tm k) xs).length ≤
      (encList (encLive tm k) (c.stk k)).length + g) :
    (encSimCfg tm (SimCfg.mk c.lbl c.st (Function.update c.stk k xs))).length ≤
      (encSimCfg tm c).length + 2 * g := by
  rw [length_encSimCfg_eq, length_encSimCfg_eq]
  simp only
  have hstk :
      (encStacks tm (Function.update c.stk k xs)).length ≤
        (encStacks tm c.stk).length + 2 * g :=
    length_encDPi_update_le (fun k => encList (encLive tm k)) c.stk k xs hg
  omega

theorem length_encSimCfg_runStmt (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
    (hq : InProgram tm q) (c : SimCfg tm) :
    (encSimCfg tm (runStmt q hq c)).length ≤
      (encSimCfg tm c).length +
        2 * liveConsGrowth tm * tm2StmtPushBound q +
        2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := by
  induction q generalizing c with
  | push k f q ih =>
      have hupd :=
        length_encSimCfg_updateStk c k
          ((⟨f c.st, mem_liveSet_of_push hq c.st⟩ : Live tm k) :: c.stk k)
          (length_encList_cons_live tm k _ (c.stk k))
      have hi := ih (InProgram.of_push hq)
        (SimCfg.mk c.lbl c.st
          (Function.update c.stk k
            ((⟨f c.st, mem_liveSet_of_push hq c.st⟩ : Live tm k) :: c.stk k)))
      calc
        (encSimCfg tm (runStmt (.push k f q) hq c)).length
            = (encSimCfg tm (runStmt q (InProgram.of_push hq)
                (SimCfg.mk c.lbl c.st
                  (Function.update c.stk k
                    ((⟨f c.st, mem_liveSet_of_push hq c.st⟩ : Live tm k) ::
                      c.stk k))))).length := by
              simp [runStmt]
          _ ≤ (encSimCfg tm
                (SimCfg.mk c.lbl c.st
                  (Function.update c.stk k
                    ((⟨f c.st, mem_liveSet_of_push hq c.st⟩ : Live tm k) ::
                      c.stk k)))).length +
              2 * liveConsGrowth tm * tm2StmtPushBound q +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := hi
          _ ≤ (encSimCfg tm c).length + 2 * liveConsGrowth tm +
              2 * liveConsGrowth tm * tm2StmtPushBound q +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) :=
            Nat.add_le_add_right (Nat.add_le_add_right hupd _) _
          _ = (encSimCfg tm c).length +
              2 * liveConsGrowth tm * tm2StmtPushBound (.push k f q) +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := by
              simp [tm2StmtPushBound, Nat.mul_add]
              ac_rfl
  | peek k f q ih =>
      have hst := length_encSimCfg_setSt c
        (f c.st ((c.stk k).head?.map Subtype.val))
      have hi := ih (InProgram.of_peek hq)
        (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val)) c.stk)
      calc
        (encSimCfg tm (runStmt (.peek k f q) hq c)).length
            = (encSimCfg tm (runStmt q (InProgram.of_peek hq)
                (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
                  c.stk))).length := by
              simp [runStmt]
          _ ≤ (encSimCfg tm
                (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
                  c.stk)).length +
              2 * liveConsGrowth tm * tm2StmtPushBound q +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := hi
          _ = (encSimCfg tm c).length +
              2 * liveConsGrowth tm * tm2StmtPushBound (.peek k f q) +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := by
              rw [hst]; simp [tm2StmtPushBound]
  | pop k f q ih =>
      have htail :
          (encList (encLive tm k) (c.stk k).tail).length ≤
            (encList (encLive tm k) (c.stk k)).length + 0 := by
        have hlen := MultiTapeTM.length_encList (encLive tm k)
        cases c.stk k <;> simp [hlen, liveConsGrowth]
      have hupd := length_encSimCfg_updateStk
        (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val)) c.stk)
        k (c.stk k).tail htail
      have hst := length_encSimCfg_setSt c
        (f c.st ((c.stk k).head?.map Subtype.val))
      have hi := ih (InProgram.of_pop hq)
        (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
          (Function.update c.stk k (c.stk k).tail))
      have hmid :
          (encSimCfg tm
            (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
              (Function.update c.stk k (c.stk k).tail))).length ≤
            (encSimCfg tm c).length := by
        have h1 : (encSimCfg tm
            (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
              (Function.update c.stk k (c.stk k).tail))).length ≤
            (encSimCfg tm
              (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
                c.stk)).length := by
          simpa using hupd
        exact h1.trans (le_of_eq hst)
      calc
        (encSimCfg tm (runStmt (.pop k f q) hq c)).length
            = (encSimCfg tm (runStmt q (InProgram.of_pop hq)
                (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
                  (Function.update c.stk k (c.stk k).tail)))).length := by
              simp [runStmt]
          _ ≤ (encSimCfg tm
                (SimCfg.mk c.lbl (f c.st ((c.stk k).head?.map Subtype.val))
                  (Function.update c.stk k (c.stk k).tail))).length +
              2 * liveConsGrowth tm * tm2StmtPushBound q +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := hi
          _ ≤ (encSimCfg tm c).length +
              2 * liveConsGrowth tm * tm2StmtPushBound q +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) :=
            Nat.add_le_add_right (Nat.add_le_add_right hmid _) _
          _ = (encSimCfg tm c).length +
              2 * liveConsGrowth tm * tm2StmtPushBound (.pop k f q) +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := by
              simp [tm2StmtPushBound]
  | load a q ih =>
      have hst := length_encSimCfg_setSt c (a c.st)
      have hi := ih (InProgram.of_load hq) (SimCfg.mk c.lbl (a c.st) c.stk)
      calc
        (encSimCfg tm (runStmt (.load a q) hq c)).length
            = (encSimCfg tm (runStmt q (InProgram.of_load hq)
                (SimCfg.mk c.lbl (a c.st) c.stk))).length := by
              simp [runStmt]
          _ ≤ (encSimCfg tm (SimCfg.mk c.lbl (a c.st) c.stk)).length +
              2 * liveConsGrowth tm * tm2StmtPushBound q +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := hi
          _ = (encSimCfg tm c).length +
              2 * liveConsGrowth tm * tm2StmtPushBound (.load a q) +
              2 * (Nat.clog 2 (Fintype.card tm.Λ) + 1) := by
              rw [hst]; simp [tm2StmtPushBound]
  | branch p q₁ q₂ ih₁ ih₂ =>
      simp only [runStmt, tm2StmtPushBound]
      split_ifs with hp
      · have hi := ih₁ (InProgram.of_branch_left hq) c
        exact hi.trans (by
          gcongr
          exact Nat.le_max_left _ _)
      · have hi := ih₂ (InProgram.of_branch_right hq) c
        exact hi.trans (by
          gcongr
          exact Nat.le_max_right _ _)
  | goto f =>
      simpa [runStmt, tm2StmtPushBound] using
        length_encSimCfg_setLbl c (some (f c.st))
  | halt =>
      simpa [runStmt, tm2StmtPushBound] using
        length_encSimCfg_setLbl c none

theorem length_encSimCfg_simStep (c : SimCfg tm) :
    (encSimCfg tm (simStep (tm := tm) c)).length ≤
      (encSimCfg tm c).length + tm2CfgStepGrowth tm := by
  cases hc : c.lbl with
  | none =>
      simp [simStep, hc, tm2CfgStepGrowth]
  | some l =>
      simp [simStep, hc]
      have hrun := length_encSimCfg_runStmt (tm.m l) (InProgram.of_root tm l) c
      have hbound : tm2StmtPushBound (tm.m l) ≤ finTM2PushBound tm :=
        tm2StmtPushBound_le_finTM2PushBound tm l
      refine hrun.trans ?_
      have hmul : 2 * liveConsGrowth tm * tm2StmtPushBound (tm.m l) ≤
          2 * liveConsGrowth tm * finTM2PushBound tm :=
        Nat.mul_le_mul_left _ hbound
      simp only [tm2CfgStepGrowth]
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add_right hmul _) _

/-! ### Extracting the official Boolean result -/

theorem simOutBool_of_toCfg_halt
    {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    {c : SimCfg h.tm} {b : Bool}
    (htc : c.toCfg =
      haltList h.tm (List.map h.outputAlphabet.invFun (encodeBool b))) :
    simOutBool h c = b := by
  have hlbl : c.lbl = none := by
    have := congrArg Turing.TM2.Cfg.l htc
    simpa [SimCfg.toCfg, haltList] using this
  have hstk :
      (c.stk h.tm.k₁).map Subtype.val =
        List.map h.outputAlphabet.invFun (encodeBool b) := by
    have := congrArg (fun cfg : h.tm.Cfg => cfg.stk h.tm.k₁) htc
    simpa [SimCfg.toCfg, haltList] using this
  -- `encodeBool b = [b]`, so the output stack is a singleton.
  have hs : encodeBool b = [b] := rfl
  have head : (c.stk h.tm.k₁).head?.map Subtype.val =
      some (h.outputAlphabet.invFun b) := by
    have hx := hstk
    simp only [hs, List.map_cons, List.map_nil] at hx
    cases hc : c.stk h.tm.k₁ with
    | nil =>
        simp [hc] at hx
    | cons x xs =>
        simp [hc, List.map_cons] at hx
        rcases hx with ⟨hval, htl⟩
        simp [hval]
  have hbit : ((c.stk h.tm.k₁).head?.map fun x => h.outputAlphabet x.val).getD false = b := by
    have : (c.stk h.tm.k₁).head?.map (fun x => h.outputAlphabet x.val) =
        some b := by
      have hx := head
      cases hhd : (c.stk h.tm.k₁).head? with
      | none => simp [hhd] at hx
      | some x =>
          simp [hhd] at hx
          simp [hhd, hx, Equiv.apply_symm_apply]
    simp [this]
  simpa [simOutBool] using hbit

/-! ### Explicit polynomial majorants -/

noncomputable def polyBound_coeff {g : ℕ → ℕ} (hg : PolynomiallyBounded g) : ℕ :=
  (polynomiallyBounded_iff_le.mp hg).choose

noncomputable def polyBound_exp {g : ℕ → ℕ} (hg : PolynomiallyBounded g) : ℕ :=
  (polynomiallyBounded_iff_le.mp hg).choose_spec.choose

theorem polyBound_le {g : ℕ → ℕ} (hg : PolynomiallyBounded g) (n : ℕ) :
    g n ≤ polyBound_coeff hg * (n + 1) ^ polyBound_exp hg :=
  (polynomiallyBounded_iff_le.mp hg).choose_spec.choose_spec n

/-- The monic-in-`(X + 1)` polynomial witnessing a `PolynomiallyBounded` bound. -/
noncomputable def polyBound_poly {g : ℕ → ℕ} (hg : PolynomiallyBounded g) :
    Polynomial ℕ :=
  Polynomial.C (polyBound_coeff hg) * (Polynomial.X + 1) ^ polyBound_exp hg

theorem polyBound_poly_eval {g : ℕ → ℕ} (hg : PolynomiallyBounded g) (n : ℕ) :
    (polyBound_poly hg).eval n = polyBound_coeff hg * (n + 1) ^ polyBound_exp hg := by
  simp [polyBound_poly]

/-! ### Main simulation theorem -/

/-- A timed FinTM2 Boolean computation, with the standard list encoding of
its official input word, is a cslib polynomial-time function. -/
theorem TM2ComputableInPolyTime.toComputableInPolyTime_encBool
    {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    (henc : ∀ a, encIn a = encList (encFintype αΓ) (ea a)) :
    ComputableInPolyTime f encIn encBool := by
  letI := h.tm.kFin
  letI := h.tm.ΛFin
  letI := h.tm.σFin
  letI := h.tm.Γk₀Fin
  let xs : α → List (h.tm.Γ h.tm.k₀) :=
    fun a => (ea a).map h.inputAlphabet.invFun
  have hea : ComputableInPolyTime ea encIn (encList (encFintype αΓ)) :=
    of_eq fun a => (henc a).symm
  have hxs : ComputableInPolyTime xs encIn
      (encList (encFintype (h.tm.Γ h.tm.k₀))) :=
    (map (of_finite (encIn := encFintype αΓ)
      (encOut := encFintype (h.tm.Γ h.tm.k₀)) h.inputAlphabet.invFun)).comp hea
  have hinit : ComputableInPolyTime (fun a => SimCfg.init h.tm (xs a))
      encIn (encSimCfg h.tm) :=
    (computable_init (tm := h.tm)).comp hxs
  have hlen : ComputableInPolyTime (fun a => (ea a).length) encIn encUnary :=
    (length_list (encFintype αΓ)).comp hea
  have hcount : ComputableInPolyTime (fun a => h.time.eval (ea a).length)
      encIn encUnary :=
    (unary_eval h.time).comp hlen
  have hiter : ComputableInPolyTime
      (fun a =>
        (simStep (tm := h.tm))^[h.time.eval (ea a).length]
          (SimCfg.init h.tm (xs a)))
      encIn (encSimCfg h.tm) :=
    iterate_of_bounded_growth hcount hinit (computable_simStep (tm := h.tm))
      (length_encSimCfg_simStep (tm := h.tm))
  have hout := (computable_simOutBool h).comp hiter
  refine of_enc_eq (f := fun a =>
      simOutBool h
        ((simStep (tm := h.tm))^[h.time.eval (ea a).length]
          (SimCfg.init h.tm (xs a))))
    (g := f) hout fun a => ?_
  have hf : simOutBool h
      ((simStep (tm := h.tm))^[h.time.eval (ea a).length]
        (SimCfg.init h.tm (xs a))) = f a := by
    let out : List (h.tm.Γ h.tm.k₁) :=
      List.map h.outputAlphabet.invFun (encodeBool (f a))
    have hrun : TM2OutputsInTime h.tm (xs a) (some out)
        (h.time.eval (ea a).length) :=
      h.outputsFun a
    have heq : (finTM2StepMap h.tm)^[hrun.steps] (some (initList h.tm (xs a))) =
        some (haltList h.tm out) :=
      hrun.evals_in_steps
    have hpad₀ : (padStep h.tm)^[hrun.steps] (initList h.tm (xs a)) =
        haltList h.tm out :=
      padStep_of_stepMap _ _ heq
    have hhalt : h.tm.step (haltList h.tm out) = (none : Option h.tm.Cfg) := by
      simp [FinTM2.step, Turing.TM2.step, haltList]
      rfl
    have hpad : (padStep h.tm)^[h.time.eval (ea a).length] (initList h.tm (xs a)) =
        haltList h.tm out :=
      padStep_iterate_stable hpad₀ hhalt hrun.steps_le_m
    have hcfg :
        ((simStep (tm := h.tm))^[h.time.eval (ea a).length]
          (SimCfg.init h.tm (xs a))).toCfg = haltList h.tm out := by
      rw [toCfg_iterate_simStep, SimCfg.toCfg_init]
      exact hpad
    exact simOutBool_of_toCfg_halt h hcfg
  simp [hf]

/-- Package the simulation as a named `ComputableInPolyTime` certificate. -/
noncomputable def tm2Simulation_cslib
    {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    (henc : ∀ a, encIn a = encList (encFintype αΓ) (ea a)) :
    ComputableInPolyTime f encIn encBool :=
  TM2ComputableInPolyTime.toComputableInPolyTime_encBool h henc

/-- The time witness packaged in the simulation certificate. -/
noncomputable def tm2SimulationTimeFn
    {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    (henc : ∀ a, encIn a = encList (encFintype αΓ) (ea a)) :
    ℕ → ℕ :=
  (tm2Simulation_cslib h henc).exists_bounds.choose

/-- The space witness packaged in the simulation certificate. -/
noncomputable def tm2SimulationSpaceFn
    {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    (henc : ∀ a, encIn a = encList (encFintype αΓ) (ea a)) :
    ℕ → ℕ :=
  (tm2Simulation_cslib h henc).exists_bounds.choose_spec.choose

/-- Explicit polynomial majorant for the cslib time bound of the TM2 simulation. -/
noncomputable def tm2SimulationTimeBound
    {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    (henc : ∀ a, encIn a = encList (encFintype αΓ) (ea a)) :
    Polynomial ℕ :=
  polyBound_poly
    (tm2Simulation_cslib h henc).exists_bounds.choose_spec.choose_spec.1

/-- Explicit polynomial majorant for the cslib space bound of the TM2 simulation. -/
noncomputable def tm2SimulationSpaceBound
    {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    (henc : ∀ a, encIn a = encList (encFintype αΓ) (ea a)) :
    Polynomial ℕ :=
  polyBound_poly
    (tm2Simulation_cslib h henc).exists_bounds.choose_spec.choose_spec.2.1

theorem tm2SimulationTimeBound_majorizes
    {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    (henc : ∀ a, encIn a = encList (encFintype αΓ) (ea a)) (n : ℕ) :
    tm2SimulationTimeFn h henc n ≤
      (tm2SimulationTimeBound h henc).eval n := by
  rw [tm2SimulationTimeFn, tm2SimulationTimeBound, polyBound_poly_eval]
  exact polyBound_le _ n

theorem tm2SimulationSpaceBound_majorizes
    {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} {f : α → Bool} {encIn : α ↪ List Bool}
    (h : TM2ComputableInPolyTime ea encodeBool f)
    (henc : ∀ a, encIn a = encList (encFintype αΓ) (ea a)) (n : ℕ) :
    tm2SimulationSpaceFn h henc n ≤
      (tm2SimulationSpaceBound h henc).eval n := by
  rw [tm2SimulationSpaceFn, tm2SimulationSpaceBound, polyBound_poly_eval]
  exact polyBound_le _ n

/-! ### Axiom footprint -/

#print axioms TM2ComputableInPolyTime.toComputableInPolyTime_encBool
#print axioms tm2SimulationTimeBound_majorizes
#print axioms tm2SimulationSpaceBound_majorizes
