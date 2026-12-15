/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.EncodeSimReady
import PCNPBridge.CslibPToSingleTape

/-!
# Lifted simulation of `fromCslibHaltTM (toSingleTapeTM tm)`

After `IsEncodeReady`, `encodeSimTM` takes the same official steps as
`fromCslibHaltTM (toSingleTapeTM tm)` on `simEncode (encWord σ w)`. A
cslib halt is sent to `.pre .check`, and the next step accepts iff the
parked cell is `outputCell true`.

Polynomial running time and membership in `Env.P` are not claimed here.
-/

namespace Env

open MultiToSingle
open Cslib.Encoding
open Cslib.Turing
open Relation
open _root_.Turing (Dir)

variable {σ : Type} [DecidableEq σ] [Fintype σ]
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

noncomputable instance (tm : Turing.MultiTapeTM k Bool S) :
    DecidableEq (toSingleTapeTM tm).State :=
  inferInstanceAs (DecidableEq (SimState k Bool S))

/-! ### `OutputsWithinTime` to a halted `fromCslibHaltTM` tape -/

theorem relatesInSteps_cases {α : Type} {r : α → α → Prop} {a b : α} {n : ℕ}
    (h : RelatesInSteps r a b n) :
    (n = 0 ∧ a = b) ∨
      ∃ n' mid, n = n' + 1 ∧ RelatesInSteps r a mid n' ∧ r mid b := by
  cases h with
  | refl =>
      exact Or.inl ⟨rfl, rfl⟩
  | tail t' t'' n' h1 h2 =>
      exact Or.inr ⟨n', t', rfl, h1, h2⟩

theorem relatesInSteps_iterCfg {α : Type} [Inhabited α] [Fintype α]
    {tm : SingleTapeTM α} {c c' : tm.Cfg} {n : ℕ}
    (h : RelatesInSteps tm.TransitionRelation c c' n) :
    iterCfg tm c n = c' ∧ ∀ m < n, (iterCfg tm c m).state ≠ none :=
  Nat.rec
    (motive := fun n =>
      ∀ (c c' : tm.Cfg)
        (h : RelatesInSteps tm.TransitionRelation c c' n),
        iterCfg tm c n = c' ∧ ∀ m < n, (iterCfg tm c m).state ≠ none)
    (by
      intro c c' h
      have heq : c = c' :=
        RelatesWithinSteps.zero
          (RelatesWithinSteps.of_relatesInSteps h)
      subst heq
      refine ⟨rfl, ?_⟩
      intro m hm
      exact (Nat.not_lt_zero m hm).elim)
    (by
      intro n ih c c' h
      rcases relatesInSteps_cases h with h0 | ⟨n', mid, hnn, hmid, hstep⟩
      · exact (Nat.succ_ne_zero n h0.1).elim
      · have hnn' : n' = n := Nat.succ_injective (by
          simpa using hnn.symm)
        rw [hnn'] at hmid
        obtain ⟨heq, hlive⟩ := ih c mid hmid
        have hsucc : iterCfg tm c (n + 1) = c' := by
          apply iterCfg_succ_some
          rw [heq]
          exact hstep
        refine ⟨hsucc, ?_⟩
        intro m hm
        by_cases hmn : m < n
        · exact hlive m hmn
        · have hmeq : m = n := by
            have : m ≤ n := Nat.lt_succ_iff.mp hm
            omega
          intro hs
          have hs' : (iterCfg tm c n).state = none := by
            rw [← hmeq]
            exact hs
          have hnone : tm.step (iterCfg tm c n) = none :=
            step_eq_none_of_state_none (β := α) (tm := tm)
              (cfg := iterCfg tm c n) hs'
          have hsome : tm.step mid = some c' := hstep
          rw [heq, hsome] at hnone
          cases hnone)
    n c c' h

theorem fromCslibHalt_of_outputsWithinTime
    {α : Type} [Inhabited α] [Fintype α] [DecidableEq α]
    {tm : SingleTapeTM α} [DecidableEq tm.State]
    {inp out : List α} {T : ℕ}
    (h : tm.OutputsWithinTime inp out T) :
    ∃ k, k ≤ 2 * T ∧
      (run (fromCslibHaltTM tm) inp k).state = (fromCslibHaltTM tm).qaccept ∧
      (∀ t < k, ¬ (run (fromCslibHaltTM tm) inp t).IsHalting) ∧
      ∀ i : ℤ,
        tapeAt (run (fromCslibHaltTM tm) inp k) i =
          biTapeAt (BiTape.mk₁ out) i := by
  obtain ⟨m, hmT, hrel⟩ := h
  obtain ⟨heq, hlive⟩ := relatesInSteps_iterCfg hrel
  have hnone : (iterCslib tm inp m).state = none := by
    change (iterCfg tm (SingleTapeTM.initCfg tm inp) m).state = none
    rw [heq]
    rfl
  obtain ⟨k, _hmk, hk2, hacc, hrest⟩ :=
    (fromCslibHalt_sim tm inp m (by
      intro i hi
      simpa [iterCslib] using hlive i hi)).1 hnone
  obtain ⟨hfirst, htape⟩ := hrest
  refine ⟨k, hk2.trans (Nat.mul_le_mul_left 2 hmT), hacc, hfirst, ?_⟩
  intro i
  have ht := htape i
  have heq' : iterCslib tm inp m = tm.haltCfg out := heq
  rw [ht, heq']
  rfl

/-! ### Integer-tape agreement between `encodeSimTM` and `fromCslibHaltTM` -/

def LiftTape (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (c' : Config (fromCslibHaltTM (toSingleTapeTM tm))) : Prop :=
  ∀ i : ℤ, tapeAt c i = EncodeSimΓ.cell (σ := σ) (k := k) (tapeAt c' i)

/-- After the first simulator step: either the machines are both still
working, with matching `FromQH` states, or the official machine is in
`.check` and the stay-simulator has halted. -/
def LiftSim (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (c' : Config (fromCslibHaltTM (toSingleTapeTM tm))) : Prop :=
  ((¬ c'.IsHalting ∧ c.state = .sim c'.state) ∨
      (c'.IsHalting ∧ c.state = .pre .check)) ∧
    LiftTape (tm := tm) c c'

theorem getD_encodeSimCells_append_blank (ys : List (SimCell k Bool)) (n : ℕ) :
    (encodeSimCells (σ := σ) ys ++
        [EncodeSimΓ.cell (σ := σ) (k := k) none]).getD n
      (EncodeSimΓ.cell (σ := σ) (k := k) none) =
      match ys[n]? with
      | some c => EncodeSimΓ.cell (σ := σ) (k := k) (some c)
      | none => EncodeSimΓ.cell (σ := σ) (k := k) none := by
  simp [encodeSimCells, List.getD_eq_getElem?, List.getElem?_append,
    List.getElem?_map, List.getElem?_cons, List.getElem?_nil]
  split_ifs <;> simp_all [List.getElem?_eq_none, List.getElem?_eq_getElem]

theorem tapeAt_isEncodeReady (tm : Turing.MultiTapeTM k Bool S) (w : List σ)
    {c : Config (encodeSimTM (σ := σ) tm)} (h : IsEncodeReady tm w c) :
    LiftTape (tm := tm) c
      (init (fromCslibHaltTM (toSingleTapeTM tm))
        (simEncode (k := k) (encWord σ w))) := by
  intro i
  obtain ⟨_, _, _, hleft, hright⟩ := h
  have hblank : (encodeSimTM (σ := σ) tm).blank =
      EncodeSimΓ.cell (σ := σ) (k := k) none := rfl
  have hinit := tapeAt_init (fromCslibHaltTM (toSingleTapeTM tm))
    (simEncode (k := k) (encWord σ w)) i
  have hembed : ∀ a, (fromCslibHaltTM (toSingleTapeTM tm)).embed a = some a :=
    fun _ => rfl
  have hblank' : (fromCslibHaltTM (toSingleTapeTM tm)).blank = none := rfl
  by_cases hpos : 0 ≤ i
  · rw [tapeAt_nonneg c hpos, hright]
    have hgot := getD_encodeSimCells_append_blank (σ := σ) (k := k)
      (simEncode (k := k) (encWord σ w)) i.toNat
    have hdef :
        List.getD
          (encodeSimCells (σ := σ) (simEncode (k := k) (encWord σ w)) ++
            [EncodeSimΓ.cell (σ := σ) (k := k) none])
          i.toNat (encodeSimTM (σ := σ) tm).blank =
        List.getD
          (encodeSimCells (σ := σ) (simEncode (k := k) (encWord σ w)) ++
            [EncodeSimΓ.cell (σ := σ) (k := k) none])
          i.toNat (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
      simp only [hblank]
    have hrest :
        (match (simEncode (k := k) (encWord σ w))[i.toNat]? with
          | some c => EncodeSimΓ.cell (σ := σ) (k := k) (some c)
          | none => EncodeSimΓ.cell (σ := σ) (k := k) none) =
        EncodeSimΓ.cell (σ := σ) (k := k)
          (tapeAt
            (init (fromCslibHaltTM (toSingleTapeTM tm))
              (simEncode (k := k) (encWord σ w)))
            i) := by
      rw [hinit]
      by_cases hcond : 0 ≤ i ∧ i.toNat <
          (simEncode (k := k) (encWord σ w)).length
      · rw [dite_eq_left hcond, List.getElem?_eq_getElem hcond.2]
        simp [hembed]
      · rw [dite_eq_right hcond, hblank']
        have hge : ¬ i.toNat < (simEncode (k := k) (encWord σ w)).length := by
          intro hlt; exact hcond ⟨hpos, hlt⟩
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)]
    exact (hdef.trans hgot).trans hrest
  · have hneg : i < 0 := lt_of_not_ge hpos
    rw [tapeAt_neg c hneg]
    obtain ⟨e, hle⟩ := hleft
    rw [hle]
    have hrep :
        (List.replicate e
            (EncodeSimΓ.cell (σ := σ) (k := k) none)).getD
          (-i - 1).toNat (encodeSimTM (σ := σ) tm).blank =
        EncodeSimΓ.cell (σ := σ) (k := k) none := by
      simp only [hblank]
      by_cases ht : (-i - 1).toNat < e
      · rw [List.getD_eq_getElem _ _ (by simpa [List.length_replicate] using ht)]
        simp
      · exact List.getD_eq_default _ _
          (by simpa [List.length_replicate] using Nat.not_lt.mp ht)
    have hrest :
        EncodeSimΓ.cell (σ := σ) (k := k) none =
        EncodeSimΓ.cell (σ := σ) (k := k)
          (tapeAt
            (init (fromCslibHaltTM (toSingleTapeTM tm))
              (simEncode (k := k) (encWord σ w)))
            i) := by
      rw [hinit]
      have : ¬ (0 ≤ i ∧ i.toNat <
          (simEncode (k := k) (encWord σ w)).length) :=
        fun h => hpos h.1
      rw [dite_eq_right this, hblank']
    exact hrep.trans hrest

theorem liftTape_scanned (tm : Turing.MultiTapeTM k Bool S)
    {c : Config (encodeSimTM (σ := σ) tm)}
    {c' : Config (fromCslibHaltTM (toSingleTapeTM tm))}
    (h : LiftTape (tm := tm) c c') :
    c.scanned = EncodeSimΓ.cell (σ := σ) (k := k) c'.scanned := by
  have h0 := h 0
  simpa [tapeAt_zero] using h0

theorem liftTape_applyDelta_right (tm : Turing.MultiTapeTM k Bool S)
    {c : Config (encodeSimTM (σ := σ) tm)}
    {c' : Config (fromCslibHaltTM (toSingleTapeTM tm))}
    (h : LiftTape (tm := tm) c c')
    (q : EncodeSimState σ k S) (q' : FromQH (SimState k Bool S))
    (s' : Option (SimCell k Bool)) :
    LiftTape (tm := tm)
      (applyDelta (encodeSimTM (σ := σ) tm) c q
        (EncodeSimΓ.cell (σ := σ) (k := k) s') Dir.right)
      (applyDelta (fromCslibHaltTM (toSingleTapeTM tm)) c' q' s' Dir.right) := by
  intro i
  rw [tapeAt_applyDelta_right (M := encodeSimTM (σ := σ) tm) (c := c)
      (q' := q) (s' := EncodeSimΓ.cell (σ := σ) (k := k) s') (i := i),
    tapeAt_applyDelta_right (M := fromCslibHaltTM (toSingleTapeTM tm))
      (c := c') (q' := q') (s' := s') (i := i)]
  by_cases hi : i = -1
  · subst hi
    simp
    apply congr_arg (EncodeSimΓ.cell (σ := σ) (k := k))
    rfl
  · simp [hi]
    exact h (i + 1)

theorem liftTape_applyDelta_left (tm : Turing.MultiTapeTM k Bool S)
    {c : Config (encodeSimTM (σ := σ) tm)}
    {c' : Config (fromCslibHaltTM (toSingleTapeTM tm))}
    (h : LiftTape (tm := tm) c c')
    (q : EncodeSimState σ k S) (q' : FromQH (SimState k Bool S))
    (s' : Option (SimCell k Bool)) :
    LiftTape (tm := tm)
      (applyDelta (encodeSimTM (σ := σ) tm) c q
        (EncodeSimΓ.cell (σ := σ) (k := k) s') Dir.left)
      (applyDelta (fromCslibHaltTM (toSingleTapeTM tm)) c' q' s' Dir.left) := by
  intro i
  rw [tapeAt_applyDelta_left (M := encodeSimTM (σ := σ) tm) (c := c)
      (q' := q) (s' := EncodeSimΓ.cell (σ := σ) (k := k) s') (i := i),
    tapeAt_applyDelta_left (M := fromCslibHaltTM (toSingleTapeTM tm))
      (c := c') (q' := q') (s' := s') (i := i)]
  by_cases hi : i = 1
  · subst hi
    simp
    apply congr_arg (EncodeSimΓ.cell (σ := σ) (k := k))
    rfl
  · simp [hi]
    exact h (i - 1)

theorem liftTape_applyDelta (tm : Turing.MultiTapeTM k Bool S)
    {c : Config (encodeSimTM (σ := σ) tm)}
    {c' : Config (fromCslibHaltTM (toSingleTapeTM tm))}
    (h : LiftTape (tm := tm) c c')
    (q : EncodeSimState σ k S) (q' : FromQH (SimState k Bool S))
    (s' : Option (SimCell k Bool)) (d : Dir) :
    LiftTape (tm := tm)
      (applyDelta (encodeSimTM (σ := σ) tm) c q
        (EncodeSimΓ.cell (σ := σ) (k := k) s') d)
      (applyDelta (fromCslibHaltTM (toSingleTapeTM tm)) c' q' s' d) := by
  cases d with
  | left => exact liftTape_applyDelta_left (tm := tm) h q q' s'
  | right => exact liftTape_applyDelta_right (tm := tm) h q q' s'

/-! ### One-step agreement of `stepSim` with `fromCslibHaltδ` -/

theorem encodeSimDelta_sim (tm : Turing.MultiTapeTM k Bool S)
    (q : FromQH (SimState k Bool S)) (c : Option (SimCell k Bool)) :
    encodeSimDelta (σ := σ) tm (.sim q) (.cell c) = stepSim (σ := σ) tm q c :=
  rfl

theorem encodeSimDelta_backToOrigin_origin (tm : Turing.MultiTapeTM k Bool S)
    (c : SimCell k Bool) (horig : c.origin = true) :
    encodeSimDelta (σ := σ) tm (.pre .backToOrigin)
        (.cell (some c)) =
      stepSim (σ := σ) tm
        (.work (SimState.start (k := k) (Symbol := Bool) tm.q₀)) (some c) := by
  simp [encodeSimDelta, horig]

theorem stepSim_eq (tm : Turing.MultiTapeTM k Bool S)
    (q : FromQH (SimState k Bool S)) (c : Option (SimCell k Bool))
    {q' : FromQH (SimState k Bool S)} {s' : Option (SimCell k Bool)} {d : Dir}
    (h : fromCslibHaltδ (toSingleTapeTM tm) q c = (q', s', d)) :
    stepSim (σ := σ) tm q c =
      (match q' with
        | .accept => EncodeSimState.pre (σ := σ) (k := k) .check
        | .reject => EncodeSimState.pre (σ := σ) (k := k) .check
        | q'' => .sim q'',
        EncodeSimΓ.cell (σ := σ) (k := k) s', d) := by
  cases q' with
  | accept =>
      simp [stepSim, h]
  | reject =>
      simp [stepSim, h]
  | work q'' =>
      simp [stepSim, h]
  | undo q'' =>
      simp [stepSim, h]
  | haltUndo =>
      simp [stepSim, h]

theorem not_isHalting_check (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (h : c.state = .pre .check) : ¬ c.IsHalting := by
  intro H
  rw [encodeSimTM_isHalting_iff, h] at H
  rcases H with h' | h' <;> cases h'

theorem originCell_origin (k : ℕ) : (originCell k).origin = true :=
  rfl

theorem init_fromCslibHalt_scanned (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) :
    (init (fromCslibHaltTM (toSingleTapeTM tm))
        (simEncode (k := k) (encWord σ w))).scanned =
      some (originCell k) := by
  have hlen : 0 < (simEncode (k := k) (encWord σ w)).length := by
    rw [length_simEncode]
    omega
  have h0 := tapeAt_zero (c := init (fromCslibHaltTM (toSingleTapeTM tm))
    (simEncode (k := k) (encWord σ w)))
  have hinit := tapeAt_init (fromCslibHaltTM (toSingleTapeTM tm))
    (simEncode (k := k) (encWord σ w)) 0
  have hpos : (0 : ℤ) ≤ 0 ∧ (0 : ℤ).toNat <
      (simEncode (k := k) (encWord σ w)).length := ⟨le_rfl, hlen⟩
  rw [← h0, hinit, dite_eq_left hpos]
  change some ((simEncode (k := k) (encWord σ w))[(0 : ℤ).toNat]) = some (originCell k)
  simp only [Int.toNat_zero]
  congr 1
  have hget := simEncode_get (k := k) (encWord σ w) 0 (by
    have : (encWord σ w).length + 2 = (simEncode (k := k) (encWord σ w)).length :=
      (length_simEncode (encWord σ w)).symm
    omega)
  rw [hget, ← originCell_eq_initialCell_zero k (encWord σ w)]

theorem init_fromCslibHalt_state (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) :
    (init (fromCslibHaltTM (toSingleTapeTM tm))
        (simEncode (k := k) (encWord σ w))).state =
      FromQH.work (SimState.start (k := k) (Symbol := Bool) tm.q₀) := by
  rw [init_state]
  rfl

theorem init_fromCslibHalt_not_halting (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) :
    ¬ (init (fromCslibHaltTM (toSingleTapeTM tm))
        (simEncode (k := k) (encWord σ w))).IsHalting :=
  fromCslibHalt_work_not_halting (init_fromCslibHalt_state tm w)

/-! ### First official simulator step, then lockstep -/

theorem liftSim_of_stepSim (tm : Turing.MultiTapeTM k Bool S)
    {c : Config (encodeSimTM (σ := σ) tm)}
    {c' : Config (fromCslibHaltTM (toSingleTapeTM tm))}
    (htape : LiftTape (tm := tm) c c')
    (hnh : ¬ c.IsHalting) (hnh' : ¬ c'.IsHalting)
    {q : FromQH (SimState k Bool S)}
    (hδenc : encodeSimDelta (σ := σ) tm c.state c.scanned =
      stepSim (σ := σ) tm q c'.scanned)
    (hδhalt : c'.state = q) :
    LiftSim (tm := tm)
      (step (encodeSimTM (σ := σ) tm) c hnh)
      (step (fromCslibHaltTM (toSingleTapeTM tm)) c' hnh') := by
  rcases hδval : fromCslibHaltδ (toSingleTapeTM tm) q c'.scanned with ⟨q', s', d⟩
  have hsim := stepSim_eq (σ := σ) (k := k) (S := S) tm q c'.scanned hδval
  have hcook :
      step (encodeSimTM (σ := σ) tm) c hnh =
        applyDelta (encodeSimTM (σ := σ) tm) c
          (stepSim (σ := σ) tm q c'.scanned).1
          (stepSim (σ := σ) tm q c'.scanned).2.1
          (stepSim (σ := σ) tm q c'.scanned).2.2 :=
    step_encode_of (σ := σ) (k := k) (S := S) tm c hnh hδenc
  have hδ' : (fromCslibHaltTM (toSingleTapeTM tm)).δ c'.state c'.scanned =
      (q', s', d) := by
    rw [fromCslibHalt_δ_eq, hδhalt, hδval]
  have hhalt :
      step (fromCslibHaltTM (toSingleTapeTM tm)) c' hnh' =
        applyDelta (fromCslibHaltTM (toSingleTapeTM tm)) c' q' s' d := by
    rw [step_eq_applyDelta, hδ']
  have htape' : LiftTape (tm := tm)
      (step (encodeSimTM (σ := σ) tm) c hnh)
      (step (fromCslibHaltTM (toSingleTapeTM tm)) c' hnh') := by
    rw [hcook, hhalt, hsim]
    exact liftTape_applyDelta (tm := tm) htape _ q' s' d
  refine ⟨?_, htape'⟩
  have hstenc :
      (step (encodeSimTM (σ := σ) tm) c hnh).state =
        (stepSim (σ := σ) tm q c'.scanned).1 := by
    rw [hcook]
    exact applyDelta_state (M := encodeSimTM (σ := σ) tm) c
      (stepSim (σ := σ) tm q c'.scanned).1
      (stepSim (σ := σ) tm q c'.scanned).2.1
      (stepSim (σ := σ) tm q c'.scanned).2.2
  have hsthalt :
      (step (fromCslibHaltTM (toSingleTapeTM tm)) c' hnh').state = q' := by
    rw [hhalt]
    exact applyDelta_state (M := fromCslibHaltTM (toSingleTapeTM tm)) c'
      q' s' d
  rw [hstenc, hsthalt, hsim]
  cases q' with
  | accept =>
      refine Or.inr ⟨?_, rfl⟩
      change (step (fromCslibHaltTM (toSingleTapeTM tm)) c' hnh').state =
          (fromCslibHaltTM (toSingleTapeTM tm)).qaccept ∨
        (step (fromCslibHaltTM (toSingleTapeTM tm)) c' hnh').state =
          (fromCslibHaltTM (toSingleTapeTM tm)).qreject
      exact Or.inl (by simpa [fromCslibHaltTM] using hsthalt)
  | reject =>
      refine Or.inr ⟨?_, rfl⟩
      change (step (fromCslibHaltTM (toSingleTapeTM tm)) c' hnh').state =
          (fromCslibHaltTM (toSingleTapeTM tm)).qaccept ∨
        (step (fromCslibHaltTM (toSingleTapeTM tm)) c' hnh').state =
          (fromCslibHaltTM (toSingleTapeTM tm)).qreject
      exact Or.inr (by simpa [fromCslibHaltTM] using hsthalt)
  | work q' =>
      refine Or.inl ⟨fromCslibHalt_work_not_halting hsthalt, rfl⟩
  | undo q' =>
      refine Or.inl ⟨fromCslibHalt_undo_not_halting hsthalt, rfl⟩
  | haltUndo =>
      refine Or.inl ⟨fromCslibHalt_haltUndo_not_halting hsthalt, rfl⟩

theorem runFrom_ready_one (tm : Turing.MultiTapeTM k Bool S) (w : List σ)
    {c : Config (encodeSimTM (σ := σ) tm)} (h : IsEncodeReady tm w c) :
    LiftSim (tm := tm) (runFrom c 1)
      (run (fromCslibHaltTM (toSingleTapeTM tm))
        (simEncode (k := k) (encWord σ w)) 1) := by
  have hnh := h.1
  have hst := h.2.1
  have hscan := h.2.2.1
  have hnh' := init_fromCslibHalt_not_halting (σ := σ) (k := k) (S := S) tm w
  have hrun : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh :=
    runFrom_succ_of_not_halting c 0 (by simpa [runFrom] using hnh)
  have hrun' :
      run (fromCslibHaltTM (toSingleTapeTM tm))
          (simEncode (k := k) (encWord σ w)) 1 =
        step (fromCslibHaltTM (toSingleTapeTM tm))
          (init (fromCslibHaltTM (toSingleTapeTM tm))
            (simEncode (k := k) (encWord σ w))) hnh' :=
    run_succ_of_not_halting (fromCslibHaltTM (toSingleTapeTM tm))
      (simEncode (k := k) (encWord σ w)) 0 (by
        simpa [run] using hnh')
  have htape := tapeAt_isEncodeReady (tm := tm) w h
  have hδenc :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        stepSim (σ := σ) tm
          (.work (SimState.start (k := k) (Symbol := Bool) tm.q₀))
          (some (originCell k)) := by
    rw [hst, hscan, encodeSimDelta_backToOrigin_origin]
    exact originCell_origin k
  have hδenc' :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        stepSim (σ := σ) tm
          (.work (SimState.start (k := k) (Symbol := Bool) tm.q₀))
          (init (fromCslibHaltTM (toSingleTapeTM tm))
            (simEncode (k := k) (encWord σ w))).scanned := by
    rw [hδenc, init_fromCslibHalt_scanned]
  rw [hrun, hrun']
  exact liftSim_of_stepSim (tm := tm) htape hnh hnh' hδenc'
    (init_fromCslibHalt_state tm w)

theorem liftSim_step (tm : Turing.MultiTapeTM k Bool S)
    {c : Config (encodeSimTM (σ := σ) tm)}
    {c' : Config (fromCslibHaltTM (toSingleTapeTM tm))}
    (h : LiftSim (tm := tm) c c') (hnh' : ¬ c'.IsHalting) :
    ¬ c.IsHalting ∧
      LiftSim (tm := tm)
        (step (encodeSimTM (σ := σ) tm) c (by
          have : ¬ c.IsHalting := by
            rcases h.1 with ⟨_, hsim⟩ | ⟨hhalt, _⟩
            · exact not_isHalting_sim (tm := tm) c hsim
            · exact (hnh' hhalt).elim
          exact this))
        (step (fromCslibHaltTM (toSingleTapeTM tm)) c' hnh') := by
  have hnh : ¬ c.IsHalting := by
    rcases h.1 with ⟨_, hsim⟩ | ⟨hhalt, _⟩
    · exact not_isHalting_sim (tm := tm) c hsim
    · exact (hnh' hhalt).elim
  refine ⟨hnh, ?_⟩
  have hsim : c.state = .sim c'.state := by
    rcases h.1 with ⟨_, hsim⟩ | ⟨hhalt, _⟩
    · exact hsim
    · exact (hnh' hhalt).elim
  have hscan := liftTape_scanned (tm := tm) h.2
  have hδenc :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        stepSim (σ := σ) tm c'.state c'.scanned := by
    rw [hsim, hscan]
    exact encodeSimDelta_sim (σ := σ) (k := k) (S := S) tm c'.state c'.scanned
  exact liftSim_of_stepSim (tm := tm) h.2 hnh hnh' hδenc rfl

theorem runFrom_ready_sim (tm : Turing.MultiTapeTM k Bool S) (w : List σ)
    {c : Config (encodeSimTM (σ := σ) tm)} (h : IsEncodeReady tm w c) :
    ∀ n,
      (∀ m ≤ n, ¬ (run (fromCslibHaltTM (toSingleTapeTM tm))
          (simEncode (k := k) (encWord σ w)) m).IsHalting) →
      LiftSim (tm := tm) (runFrom c (n + 1))
        (run (fromCslibHaltTM (toSingleTapeTM tm))
          (simEncode (k := k) (encWord σ w)) (n + 1)) := by
  intro n
  induction n with
  | zero =>
      intro _
      exact runFrom_ready_one (tm := tm) w h
  | succ n ih =>
      intro hlive
      have hlive' : ∀ m ≤ n, ¬ (run (fromCslibHaltTM (toSingleTapeTM tm))
          (simEncode (k := k) (encWord σ w)) m).IsHalting :=
        fun m hm => hlive m (Nat.le_succ_of_le hm)
      have hL := ih hlive'
      have hnh' : ¬ (run (fromCslibHaltTM (toSingleTapeTM tm))
          (simEncode (k := k) (encWord σ w)) (n + 1)).IsHalting :=
        hlive (n + 1) le_rfl
      have hstep := liftSim_step (tm := tm) hL hnh'
      have hnh := hstep.1
      have hrun : runFrom c (n + 1 + 1) =
          step (encodeSimTM (σ := σ) tm) (runFrom c (n + 1)) hnh :=
        runFrom_succ_of_not_halting c (n + 1) hnh
      have hrun' :
          run (fromCslibHaltTM (toSingleTapeTM tm))
              (simEncode (k := k) (encWord σ w)) (n + 1 + 1) =
            step (fromCslibHaltTM (toSingleTapeTM tm))
              (run (fromCslibHaltTM (toSingleTapeTM tm))
                (simEncode (k := k) (encWord σ w)) (n + 1)) hnh' :=
        run_succ_of_not_halting (fromCslibHaltTM (toSingleTapeTM tm))
          (simEncode (k := k) (encWord σ w)) (n + 1) hnh'
      rw [hrun, hrun']
      exact hstep.2

/-! ### Output-bit postamble -/

theorem isTrueOutputCell_outputCell (b : Bool) :
    isTrueOutputCell (σ := σ)
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (outputCell (k := k) b))) = b := by
  simp [isTrueOutputCell, outputCell]

theorem encodeSimDelta_check (tm : Turing.MultiTapeTM k Bool S)
    (s : EncodeSimΓ σ k) :
    encodeSimDelta (σ := σ) tm (.pre .check) s =
      if isTrueOutputCell s then
        (EncodeSimState.pre (σ := σ) (k := k) .accept, s, Dir.right)
      else
        (.pre .reject, s, Dir.right) :=
  rfl

theorem biTapeAt_mk₁_simEncodeOutput_zero (b : Bool) :
    biTapeAt (BiTape.mk₁ (simEncodeOutput (k := k) (encBool b))) 0 =
      some (outputCell (k := k) b) := by
  have hlen : (simEncodeOutput (k := k) (encBool b)).length = 1 := by
    rw [length_simEncodeOutput, encBool_length]
  have hlt : 0 < (simEncodeOutput (k := k) (encBool b)).length := by
    rw [hlen]
    exact Nat.zero_lt_one
  have hcond : (0 : ℤ) ≤ 0 ∧ (0 : ℤ).toNat <
      (simEncodeOutput (k := k) (encBool b)).length := ⟨le_rfl, hlt⟩
  rw [biTapeAt_mk₁, dite_eq_left hcond]
  have hget :
      (simEncodeOutput (k := k) (encBool b))[0]'hlt =
        outputCell (k := k) b := by
    simp [simEncodeOutput, encBool]
  simp only [Int.toNat_zero]
  rw [hget]

theorem runFrom_check (tm : Turing.MultiTapeTM k Bool S)
    {c : Config (encodeSimTM (σ := σ) tm)}
    (hst : c.state = .pre .check) (hnh : ¬ c.IsHalting) :
    (step (encodeSimTM (σ := σ) tm) c hnh).state =
      (if isTrueOutputCell c.scanned then
        (encodeSimTM (σ := σ) tm).qaccept
      else
        (encodeSimTM (σ := σ) tm).qreject) := by
  have hδ := encodeSimDelta_check (σ := σ) (k := k) (S := S) tm c.scanned
  have hstep := step_encode_of (σ := σ) (k := k) (S := S) tm c hnh (by
    rw [hst, hδ])
  have hst' :
      (step (encodeSimTM (σ := σ) tm) c hnh).state =
        (encodeSimDelta (σ := σ) tm (.pre .check) c.scanned).1 := by
    rw [hstep]
    exact applyDelta_state (M := encodeSimTM (σ := σ) tm) c
      (encodeSimDelta (σ := σ) tm (.pre .check) c.scanned).1
      (encodeSimDelta (σ := σ) tm (.pre .check) c.scanned).2.1
      (encodeSimDelta (σ := σ) tm (.pre .check) c.scanned).2.2
  rw [hst', hδ]
  split <;> rfl

/-- From a ready configuration, one extra official step after the
stay-simulator's first halt accepts iff the parked output bit is `true`. -/
theorem runFrom_ready_outputs (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (b : Bool) {T : ℕ}
    {c : Config (encodeSimTM (σ := σ) tm)}
    (h : IsEncodeReady tm w c)
    (hout : (toSingleTapeTM tm).OutputsWithinTime
      (simEncode (k := k) (encWord σ w))
      (simEncodeOutput (k := k) (encBool b)) T) :
    ∃ t, t ≤ 2 * T + 1 ∧
      (runFrom c t).state =
        (if b then (encodeSimTM (σ := σ) tm).qaccept
          else (encodeSimTM (σ := σ) tm).qreject) := by
  obtain ⟨khalt, hkT, hacc, hfirst, htape⟩ :=
    fromCslibHalt_of_outputsWithinTime (tm := toSingleTapeTM tm) hout
  have hkpos : 0 < khalt := by
    refine Nat.pos_of_ne_zero ?_
    intro hk0
    subst hk0
    have hst0 :
        (init (fromCslibHaltTM (toSingleTapeTM tm))
          (simEncode (k := k) (encWord σ w))).state =
        (fromCslibHaltTM (toSingleTapeTM tm)).qaccept := by
      simpa [run] using hacc
    have : ¬ (init (fromCslibHaltTM (toSingleTapeTM tm))
        (simEncode (k := k) (encWord σ w))).IsHalting :=
      init_fromCslibHalt_not_halting (σ := σ) (k := k) (S := S) tm w
    exact this (Or.inl hst0)
  have hlive : ∀ m ≤ khalt - 1,
      ¬ (run (fromCslibHaltTM (toSingleTapeTM tm))
          (simEncode (k := k) (encWord σ w)) m).IsHalting :=
    fun m hm => hfirst m (lt_of_le_of_lt hm (Nat.sub_lt hkpos (by decide)))
  have hL := runFrom_ready_sim (tm := tm) w h (khalt - 1) hlive
  have hstep : khalt = khalt - 1 + 1 :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt hkpos)).symm
  have hsim : LiftSim (tm := tm) (runFrom c khalt)
      (run (fromCslibHaltTM (toSingleTapeTM tm))
        (simEncode (k := k) (encWord σ w)) khalt) := by
    rwa [hstep]
  have hHalt :
      (run (fromCslibHaltTM (toSingleTapeTM tm))
        (simEncode (k := k) (encWord σ w)) khalt).IsHalting :=
    Or.inl hacc
  have hcheck : (runFrom c khalt).state = .pre .check :=
    (hsim.1.resolve_left (fun hnl => hnl.1 hHalt)).2
  have hnhc : ¬ (runFrom c khalt).IsHalting :=
    not_isHalting_check (tm := tm) (runFrom c khalt) hcheck
  have hrun : runFrom c (khalt + 1) =
      step (encodeSimTM (σ := σ) tm) (runFrom c khalt) hnhc :=
    runFrom_succ_of_not_halting c khalt hnhc
  have hscan :
      (runFrom c khalt).scanned =
        EncodeSimΓ.cell (σ := σ) (k := k)
          (some (outputCell (k := k) b)) := by
    have hs := liftTape_scanned (tm := tm) hsim.2
    have h0 := htape 0
    have hz := tapeAt_zero
      (c := run (fromCslibHaltTM (toSingleTapeTM tm))
        (simEncode (k := k) (encWord σ w)) khalt)
    have hout0 := biTapeAt_mk₁_simEncodeOutput_zero (k := k) b
    rw [hs, ← hz, h0, hout0]
  have hbit : isTrueOutputCell (σ := σ)
      (runFrom c khalt).scanned = b := by
    rw [hscan, isTrueOutputCell_outputCell]
  have haccst := runFrom_check (tm := tm) hcheck hnhc
  refine ⟨khalt + 1, Nat.succ_le_succ hkT, ?_⟩
  rw [hrun, haccst, hbit]

end Env
