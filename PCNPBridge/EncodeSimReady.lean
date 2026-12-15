/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.EncodeSimPark

/-!
# Write the right mark and return onto the origin

After every official symbol has been encoded, `writeRightSeek` walks to
the first trailing blank, writes the right mark of `simEncode`, and
`backToOrigin` returns onto the origin. The lifted simulation and the
output-bit postamble are not claimed here.
-/

namespace Env

open MultiToSingle

variable {σ : Type} [DecidableEq σ] [Fintype σ]
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq σ] [Fintype σ] in
theorem isOriginCell_rightCell (first : Bool) :
    isOriginCell (σ := σ) (.cell (some (rightCell k first))) = false := by
  simp [isOriginCell, rightCell]

omit [DecidableEq σ] in
theorem encodeSimCells_simEncode (w : List σ) :
    encodeSimCells (σ := σ) (simEncode (k := k) (encWord σ w)) =
      EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
        (bitCells (σ := σ) (k := k) (encWord σ w) ++
          [EncodeSimΓ.cell (σ := σ) (k := k)
            (some (rightCell k (decide ((encWord σ w).length = 0))))]) := by
  apply List.ext_getElem
  · simp [encodeSimCells, length_simEncode, length_bitCells]
  · intro i hi hi'
    have hilen : i < (encWord σ w).length + 2 := by
      simpa [encodeSimCells, length_simEncode] using hi
    have hcell :
        (encodeSimCells (σ := σ) (simEncode (k := k) (encWord σ w)))[i] =
          EncodeSimΓ.cell (σ := σ) (k := k)
            (some (initialCell (k := k) (encWord σ w) i)) := by
      simp [encodeSimCells, simEncode_get (encWord σ w) i hilen]
    rw [hcell]
    if hi0 : i = 0 then
      subst hi0
      exact congrArg (fun c =>
          EncodeSimΓ.cell (σ := σ) (k := k) (some c))
        (originCell_eq_initialCell_zero k (encWord σ w)).symm
    else if hlast : i = (encWord σ w).length + 1 then
      subst hlast
      have hge : (bitCells (σ := σ) (k := k) (encWord σ w)).length ≤
          (encWord σ w).length := by simp [length_bitCells]
      have hidx : (encWord σ w).length =
          (bitCells (σ := σ) (k := k) (encWord σ w)).length + 0 := by
        simp [length_bitCells]
      have hgot :
          (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
              (bitCells (σ := σ) (k := k) (encWord σ w) ++
                [EncodeSimΓ.cell (σ := σ) (k := k)
                  (some (rightCell k
                    (decide ((encWord σ w).length = 0))))]))[(encWord σ w).length + 1] =
            EncodeSimΓ.cell (σ := σ) (k := k)
              (some (rightCell k (decide ((encWord σ w).length = 0)))) := by
        rw [List.getElem_cons_succ, List.getElem_append_right]
        · simp [length_bitCells]
        · simp [length_bitCells]
      rw [hgot]
      exact congrArg (fun c =>
          EncodeSimΓ.cell (σ := σ) (k := k) (some c))
        (rightCell_eq_initialCell_last k (encWord σ w)).symm
    else
      have hpos : 0 < i := Nat.pos_of_ne_zero hi0
      have hilt : i - 1 < (encWord σ w).length := by omega
      have hi1 : (i - 1) + 1 = i := Nat.sub_add_cancel hpos
      have hgot :
          (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
              (bitCells (σ := σ) (k := k) (encWord σ w) ++
                [EncodeSimΓ.cell (σ := σ) (k := k)
                  (some (rightCell k
                    (decide ((encWord σ w).length = 0))))]))[(i - 1) + 1] =
            (bitCells (σ := σ) (k := k) (encWord σ w))[i - 1]'(by
              simp [length_bitCells]; omega) := by
        rw [List.getElem_cons_succ, List.getElem_append_left]
      have hgot' :
          (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
              (bitCells (σ := σ) (k := k) (encWord σ w) ++
                [EncodeSimΓ.cell (σ := σ) (k := k)
                  (some (rightCell k
                    (decide ((encWord σ w).length = 0))))]))[i] =
            (bitCells (σ := σ) (k := k) (encWord σ w))[i - 1]'(by
              simp [length_bitCells]; omega) := by
        convert hgot
        exact hi1.symm
      rw [hgot']
      have hbit :
          (bitCells (σ := σ) (k := k) (encWord σ w))[i - 1]'(by
              simp [length_bitCells]; omega) =
            EncodeSimΓ.cell (σ := σ) (k := k)
              (some (bitCell k (encWord σ w)[i - 1] (decide (i - 1 = 0)))) := by
        simp [bitCells, List.getElem_mapIdx]
      rw [hbit, bitCell_eq_initialCell k (encWord σ w) (i - 1) hilt]
      exact congrArg (fun j =>
          EncodeSimΓ.cell (σ := σ) (k := k)
            (some (initialCell (k := k) (encWord σ w) j))) hi1.symm

theorem runFrom_writeRightSeek_skip_one (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (s : EncodeSimΓ σ k) (L ys : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.writeRightSeek first))
    (hleft : c.leftRev = L)
    (hright : c.right = s :: ys)
    (hs : s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none)
    (hys : ys ≠ []) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.writeRightSeek first) ∧
    (runFrom c 1).leftRev = s :: L ∧
    (runFrom c 1).right = ys := by
  have hsc : c.scanned = s := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.writeRightSeek first), s, .right) := by
    rw [hst, hsc, encodeSimDelta_writeRightSeek_not_blank (σ := σ) tm first s hs]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail ≠ [] := by
    rw [hright]
    exact hys
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_writeRightSeek first, not_reject_writeRightSeek first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail]
    rw [hright]
    rfl

theorem runFrom_writeRightSeek_skip (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (cs rest L : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.writeRightSeek first))
    (hleft : c.leftRev = L)
    (hright : c.right = cs ++ rest)
    (hall : ∀ s ∈ cs, s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none)
    (hrest : rest ≠ []) :
    ¬ (runFrom c cs.length).IsHalting ∧
    (runFrom c cs.length).state = .pre (.writeRightSeek first) ∧
    (runFrom c cs.length).leftRev = cs.reverse ++ L ∧
    (runFrom c cs.length).right = rest := by
  induction cs generalizing c L with
  | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [runFrom_zero] using hnh
      · simpa [runFrom_zero] using hst
      · simpa [runFrom_zero] using hleft
      · simpa [runFrom_zero] using hright
  | cons s cs ih =>
      have hs : s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none :=
        hall s (by simp)
      have hrest' : cs ++ rest ≠ [] := by
        cases cs with
        | nil => simpa using hrest
        | cons _ _ => simp
      have hone :=
        runFrom_writeRightSeek_skip_one (tm := tm) (c := c) first s L
          (cs ++ rest) hnh hst hleft (by simpa using hright) hs hrest'
      have hih :=
        ih (c := runFrom c 1) (L := s :: L) hone.1 hone.2.1
          hone.2.2.1 (by exact hone.2.2.2)
          (fun t ht => hall t (by simp [ht]))
      have hadd :
          runFrom c (s :: cs).length = runFrom (runFrom c 1) cs.length := by
        simp
        rw [Nat.add_comm]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c 1 cs.length
      rw [hadd]
      refine ⟨hih.1, hih.2.1, ?_, hih.2.2.2⟩
      rw [hih.2.2.1]
      simp [List.reverse_cons, List.append_assoc]
      rfl

theorem runFrom_writeRightSeek_write (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (L : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.writeRightSeek first))
    (hleft : c.leftRev = L)
    (hright : c.right = [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre .backToOrigin ∧
    (runFrom c 1).leftRev =
      EncodeSimΓ.cell (σ := σ) (k := k) (some (rightCell k first)) :: L ∧
    (runFrom c 1).right =
      [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  have hsc : c.scanned = .cell none := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre .backToOrigin, .cell (some (rightCell k first)), .right) := by
    rw [hst, hsc, encodeSimDelta_writeRightSeek_blank]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail = [] := by
    rw [hright]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_backToOrigin, not_reject_backToOrigin⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank]
    rfl

theorem runFrom_backToOrigin_not_origin_cons (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (s b : EncodeSimΓ σ k) (L ys : List (EncodeSimΓ σ k))
    (hs : isOriginCell s = false)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .backToOrigin)
    (hleft : c.leftRev = b :: L)
    (hright : c.right = s :: ys) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre .backToOrigin ∧
    (runFrom c 1).leftRev = L ∧
    (runFrom c 1).right = b :: s :: ys := by
  have hsc : c.scanned = s := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre .backToOrigin, s, .left) := by
    rw [hst, hsc, encodeSimDelta_backToOrigin_not_origin (hs := hs)]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_backToOrigin, not_reject_backToOrigin⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, hleft, hright]
    rfl

/-- Walk left through a (possibly empty) block of non-origin cells that
sits immediately to the left of the origin; after `|xs| + 1` steps the
head is on the origin, still in `backToOrigin`. -/
theorem runFrom_backToOrigin_onto_origin (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (s : EncodeSimΓ σ k) (xs rest ys : List (EncodeSimΓ σ k))
    (hs : isOriginCell s = false)
    (hall : ∀ t ∈ xs, isOriginCell t = false)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .backToOrigin)
    (hleft : c.leftRev = xs ++
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) :: rest))
    (hright : c.right = s :: ys) :
    ¬ (runFrom c (xs.length + 1)).IsHalting ∧
    (runFrom c (xs.length + 1)).state = .pre .backToOrigin ∧
    (runFrom c (xs.length + 1)).leftRev = rest ∧
    (runFrom c (xs.length + 1)).right =
      EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
        (xs.reverse ++ s :: ys) := by
  induction xs generalizing c s ys with
  | nil =>
      have hsc : c.scanned = s := scanned_eq_of_right_cons _ hright
      have hδ :
          encodeSimDelta (σ := σ) tm c.state c.scanned =
            (.pre .backToOrigin, s, .left) := by
        rw [hst, hsc, encodeSimDelta_backToOrigin_not_origin (hs := hs)]
      have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
        simpa [runFrom_zero] using
          runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
      have hleft' :
          c.leftRev =
            EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) :: rest := by
        simpa using hleft
      have hlen0 : ([] : List (EncodeSimΓ σ k)).length + 1 = 1 := rfl
      rw [hlen0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep, step_encode_of (hδ := hδ)]
        simp [applyDelta, hleft']
        exact not_isHalting_pre (σ := σ) tm _ rfl
          ⟨not_accept_backToOrigin, not_reject_backToOrigin⟩
      · rw [hstep, step_encode_of (hδ := hδ)]
        simp [applyDelta, hleft']
        rfl
      · rw [hstep, step_encode_of (hδ := hδ)]
        simp [applyDelta, hleft']
        rfl
      · rw [hstep, step_encode_of (hδ := hδ)]
        simp [applyDelta, hleft', hright]
        rfl
  | cons x xs ih =>
      have hx : isOriginCell x = false := hall x (by simp)
      have hone :=
        runFrom_backToOrigin_not_origin_cons (tm := tm) (c := c) s x
          (xs ++
            (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) :: rest))
          ys hs hnh hst (by simpa using hleft) hright
      have hih :=
        ih (c := runFrom c 1) (s := x) (ys := s :: ys) hx
          (fun t ht => hall t (by simp [ht]))
          hone.1 hone.2.1 hone.2.2.1 (by exact hone.2.2.2)
      have hadd :
          runFrom c ((x :: xs).length + 1) =
            runFrom (runFrom c 1) (xs.length + 1) := by
        have hlen : (x :: xs).length + 1 = 1 + (xs.length + 1) := by
          simp [Nat.add_comm, Nat.add_left_comm]
        rw [hlen]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c 1 (xs.length + 1)
      rw [hadd]
      refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
      rw [hih.2.2.2]
      simp [List.reverse_cons, List.append_assoc]
      rfl


/-- One `writeRightSeek` step from the last non-blank cell onto a fresh
trailing blank. -/
theorem runFrom_writeRightSeek_skip_one_end (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (s : EncodeSimΓ σ k) (L : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.writeRightSeek first))
    (hleft : c.leftRev = L)
    (hright : c.right = [s])
    (hs : s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre (.writeRightSeek first) ∧
    (runFrom c 1).leftRev = s :: L ∧
    (runFrom c 1).right =
      [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  have hsc : c.scanned = s := scanned_eq_of_right_cons _ hright
  have hδ :
      encodeSimDelta (σ := σ) tm c.state c.scanned =
        (.pre (.writeRightSeek first), s, .right) := by
    rw [hst, hsc, encodeSimDelta_writeRightSeek_not_blank (σ := σ) tm first s hs]
  have hstep : runFrom c 1 = step (encodeSimTM (σ := σ) tm) c hnh := by
    simpa [runFrom_zero] using
      runFrom_succ_of_not_halting (M := encodeSimTM (σ := σ) tm) c 0 hnh
  have htail : c.right.tail = [] := by
    rw [hright]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank]
    exact not_isHalting_pre (σ := σ) tm _ rfl
      ⟨not_accept_writeRightSeek first, not_reject_writeRightSeek first⟩
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank, hleft]
    rfl
  · rw [hstep, step_encode_of (hδ := hδ)]
    simp [applyDelta, htail, encodeSimTM_blank]
    rfl

/-- `writeRightSeek` walks a nonempty block of non-blank cells all the
way to the right end and sits on a fresh blank. -/
theorem runFrom_writeRightSeek_skip_end (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (first : Bool)
    (cs L : List (EncodeSimΓ σ k))
    (hcs : cs ≠ [])
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.writeRightSeek first))
    (hleft : c.leftRev = L)
    (hright : c.right = cs)
    (hall : ∀ s ∈ cs, s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none) :
    ¬ (runFrom c cs.length).IsHalting ∧
    (runFrom c cs.length).state = .pre (.writeRightSeek first) ∧
    (runFrom c cs.length).leftRev = cs.reverse ++ L ∧
    (runFrom c cs.length).right =
      [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  have hsplit := (List.dropLast_append_getLast (l := cs) hcs).symm
  have hpre :=
    runFrom_writeRightSeek_skip (tm := tm) (c := c) first
      cs.dropLast [cs.getLast hcs] L
      hnh hst hleft (by rw [hright]; exact hsplit)
      (fun t ht => hall t (List.dropLast_subset cs ht))
      (List.cons_ne_nil _ _)
  have hone :=
    runFrom_writeRightSeek_skip_one_end (tm := tm)
      (c := runFrom c cs.dropLast.length) first (cs.getLast hcs)
      (cs.dropLast.reverse ++ L)
      hpre.1 hpre.2.1 hpre.2.2.1 (by rw [hpre.2.2.2])
      (hall _ (List.getLast_mem hcs))
  have hadd :
      runFrom c cs.length =
        runFrom (runFrom c cs.dropLast.length) 1 := by
    have hlen : cs.length = cs.dropLast.length + 1 := by
      rw [List.length_dropLast]
      exact (Nat.sub_add_cancel (List.length_pos_iff.mpr hcs)).symm
    rw [hlen]
    exact runFrom_add (M := encodeSimTM (σ := σ) tm) c
      cs.dropLast.length 1
  rw [hadd]
  refine ⟨hone.1, hone.2.1, ?_, hone.2.2.2⟩
  rw [hone.2.2.1]
  have hrev :
      cs.getLast hcs :: cs.dropLast.reverse = cs.reverse := by
    exact (reverse_eq_getLast_cons_dropLast hcs).symm
  rw [← List.cons_append, hrev]

/-- One `backToOrigin` step off a trailing blank onto the cell
immediately to its left. -/
theorem runFrom_backToOrigin_off_blank (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm))
    (b : EncodeSimΓ σ k) (L : List (EncodeSimΓ σ k))
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre .backToOrigin)
    (hleft : c.leftRev = b :: L)
    (hright : c.right = [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    ¬ (runFrom c 1).IsHalting ∧
    (runFrom c 1).state = .pre .backToOrigin ∧
    (runFrom c 1).leftRev = L ∧
    (runFrom c 1).right =
      b :: [EncodeSimΓ.cell (σ := σ) (k := k) none] :=
  runFrom_backToOrigin_not_origin_cons (tm := tm) (c := c)
    (.cell none) b L []
    (by simp [isOriginCell]) hnh hst hleft hright

/-- After the shuttle, the machine sits on the origin in `backToOrigin`,
with `simEncode (encWord σ w)` written from the origin through the right
mark and a single trailing blank. -/
def IsEncodeReady (tm : Turing.MultiTapeTM k Bool S) (w : List σ)
    (c : Config (encodeSimTM (σ := σ) tm)) : Prop :=
  ¬ c.IsHalting ∧
  c.state = .pre .backToOrigin ∧
  c.scanned = EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ∧
  (∃ e, c.leftRev =
    List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none)) ∧
  c.right =
    encodeSimCells (σ := σ) (simEncode (k := k) (encWord σ w)) ++
      [EncodeSimΓ.cell (σ := σ) (k := k) none]

theorem isEncodeReady_empty (tm : Turing.MultiTapeTM k Bool S) :
    IsEncodeReady tm ([] : List σ)
      (run (encodeSimTM (σ := σ) tm) ([] : List σ) 8) := by
  obtain ⟨hnh, hst, hleft, hright⟩ := run_empty_ready (σ := σ) (k := k) tm
  refine ⟨hnh, hst, scanned_eq_of_right_cons _ hright, ⟨1, hleft⟩, ?_⟩
  · rw [hright, encodeSimCells_simEncode_nil (σ := σ) (k := k)]
    rfl

/-- From a parked mid-encoding of a nonempty word after every official
symbol has been written, write the right mark and return onto the
origin, ready to simulate. -/
theorem runFrom_parked_all_to_ready (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (c : Config (encodeSimTM (σ := σ) tm))
    (hw : w ≠ []) (hpark : IsShuttleParked tm w w.length c) :
    ∃ t, IsEncodeReady tm w (runFrom c t) := by
  obtain ⟨hjpos, hjle, hnh, hst, e, head, rest, hsplit, hleft, hright⟩ := hpark
  have hsr :
      shuttleRight (k := k) w w.length =
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          bitCells (σ := σ) (k := k) (encWord σ w) := by
    have htake : w.take w.length = w := List.take_length
    simpa [htake] using shuttleRight_of_pos (k := k) w hjpos
  have hsl :
      shuttleLeftRev (k := k) w w.length =
        List.replicate w.length
          (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    simp [shuttleLeftRev, List.drop_length]
  have hsum :
      shuttleLeftRev (k := k) w w.length ++
        List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none) =
        List.replicate (w.length + e)
          (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    rw [hsl]
    exact (List.replicate_add (α := EncodeSimΓ σ k) w.length e
      (EncodeSimΓ.cell (σ := σ) (k := k) none)).symm
  have hheadrest :
      head :: rest =
        List.replicate (w.length + e)
          (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    refine hsplit.symm.trans ?_
    exact hsum
  have hpos : 0 < w.length + e := Nat.add_pos_left hjpos e
  have hrep :
      List.replicate (w.length + e)
        (EncodeSimΓ.cell (σ := σ) (k := k) none) =
        EncodeSimΓ.cell (σ := σ) (k := k) none ::
          List.replicate (w.length + e - 1)
            (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    have hn : w.length + e = (w.length + e - 1) + 1 := by omega
    rw [hn]
    exact List.replicate_succ
  have hhead : head = EncodeSimΓ.cell (σ := σ) (k := k) none :=
    (List.cons.inj (hheadrest.trans hrep)).1
  have hrest :
      rest =
        List.replicate (w.length + e - 1)
          (EncodeSimΓ.cell (σ := σ) (k := k) none) :=
    (List.cons.inj (hheadrest.trans hrep)).2
  have hright0 :
      c.right =
        EncodeSimΓ.cell (σ := σ) (k := k) none ::
          (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            bitCells (σ := σ) (k := k) (encWord σ w)) :=
    hright.trans
      ((congrArg (fun s => s :: shuttleRight (k := k) w w.length) hhead).trans
        (congrArg (List.cons _) hsr))
  have hencNe : encWord σ w ≠ [] := by
    intro h
    have hz : (encWord σ w).length = 0 := by simp [h]
    rw [length_encWord (σ := σ) w] at hz
    exact (Nat.mul_pos (List.length_pos_iff.mpr hw)
      (encWordWidth_pos σ)).ne' hz
  have hbits : bitCells (σ := σ) (k := k) (encWord σ w) ≠ [] :=
    bitCells_ne_nil hencNe
  have hinsp :=
    runFrom_seekLeft_on_blank (tm := tm) (c := c) false
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
        bitCells (σ := σ) (k := k) (encWord σ w))
      hnh hst hright0 (List.cons_ne_nil _ _)
  have hstep :=
    runFrom_inspect_origin (tm := tm) (c := runFrom c 1) false
      (EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      (bitCells (σ := σ) (k := k) (encWord σ w))
      hinsp.1 hinsp.2.1 hinsp.2.2.1
      (by rw [hinsp.2.2.2])
      hbits
  have hall :
      ∀ s ∈ bitCells (σ := σ) (k := k) (encWord σ w),
        s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none :=
    fun s hs => ne_cell_none_of_mem_bitCells _ hs
  have hskip :=
    runFrom_writeRightSeek_skip_end (tm := tm)
      (c := runFrom (runFrom c 1) 1) false
      (bitCells (σ := σ) (k := k) (encWord σ w))
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
        EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      hbits hstep.1 hstep.2.1 hstep.2.2.1
      (by rw [hstep.2.2.2]) hall
  have hwrite :=
    runFrom_writeRightSeek_write (tm := tm)
      (c := runFrom (runFrom (runFrom c 1) 1)
        (bitCells (σ := σ) (k := k) (encWord σ w)).length)
      false
      ((bitCells (σ := σ) (k := k) (encWord σ w)).reverse ++
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      hskip.1 hskip.2.1 hskip.2.2.1 hskip.2.2.2
  have hleftW :
      (runFrom (runFrom (runFrom (runFrom c 1) 1)
          (bitCells (σ := σ) (k := k) (encWord σ w)).length) 1).leftRev =
        EncodeSimΓ.cell (σ := σ) (k := k) (some (rightCell k false)) ::
          ((bitCells (σ := σ) (k := k) (encWord σ w)).reverse ++
            EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
              EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev) :=
    hwrite.2.2.1
  have hoff :=
    runFrom_backToOrigin_off_blank (tm := tm)
      (c := runFrom (runFrom (runFrom (runFrom c 1) 1)
        (bitCells (σ := σ) (k := k) (encWord σ w)).length) 1)
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (rightCell k false)))
      ((bitCells (σ := σ) (k := k) (encWord σ w)).reverse ++
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      hwrite.1 hwrite.2.1 hleftW hwrite.2.2.2
  have hallxs :
      ∀ t ∈ (bitCells (σ := σ) (k := k) (encWord σ w)).reverse,
        isOriginCell t = false := by
    intro t ht
    have : t ∈ bitCells (σ := σ) (k := k) (encWord σ w) := by
      simpa [List.mem_reverse] using ht
    exact isOriginCell_of_mem_bitCells _ this
  have honto :=
    runFrom_backToOrigin_onto_origin (tm := tm)
      (c := runFrom (runFrom (runFrom (runFrom (runFrom c 1) 1)
        (bitCells (σ := σ) (k := k) (encWord σ w)).length) 1) 1)
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (rightCell k false)))
      (bitCells (σ := σ) (k := k) (encWord σ w)).reverse
      (EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      [EncodeSimΓ.cell (σ := σ) (k := k) none]
      (isOriginCell_rightCell false) hallxs
      hoff.1 hoff.2.1
      hoff.2.2.1
      hoff.2.2.2
  let nBits := (bitCells (σ := σ) (k := k) (encWord σ w)).length
  have hnrev :
      (bitCells (σ := σ) (k := k) (encWord σ w)).reverse.length = nBits :=
    List.length_reverse
  let t := 1 + 1 + nBits + 1 + 1 + (nBits + 1)
  have hadd :
      runFrom c t =
        runFrom (runFrom (runFrom (runFrom (runFrom (runFrom c 1) 1)
            nBits) 1) 1)
          (nBits + 1) := by
    have h1 : runFrom c (1 + 1) = runFrom (runFrom c 1) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c 1 1
    have h2 : runFrom c (1 + 1 + nBits) =
        runFrom (runFrom c (1 + 1)) nBits :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c (1 + 1) nBits
    have h3 : runFrom c (1 + 1 + nBits + 1) =
        runFrom (runFrom c (1 + 1 + nBits)) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c (1 + 1 + nBits) 1
    have h4 : runFrom c (1 + 1 + nBits + 1 + 1) =
        runFrom (runFrom c (1 + 1 + nBits + 1)) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c (1 + 1 + nBits + 1) 1
    have h5 : runFrom c t =
        runFrom (runFrom c (1 + 1 + nBits + 1 + 1)) (nBits + 1) :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c
        (1 + 1 + nBits + 1 + 1) (nBits + 1)
    have hinner : runFrom c (1 + 1 + nBits + 1 + 1) =
        runFrom (runFrom (runFrom (runFrom (runFrom c 1) 1) nBits) 1) 1 := by
      rw [h4, h3, h2, h1]
    rw [h5, hinner]
  have hadd' :
      runFrom c t =
        runFrom (runFrom (runFrom (runFrom (runFrom (runFrom c 1) 1)
            (bitCells (σ := σ) (k := k) (encWord σ w)).length) 1) 1)
          ((bitCells (σ := σ) (k := k) (encWord σ w)).reverse.length + 1) := by
    rw [hnrev]
    exact hadd
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hadd']; exact honto.1
  · rw [hadd']; exact honto.2.1
  · rw [hadd']
    exact scanned_eq_of_right_cons _ honto.2.2.2
  · refine ⟨w.length + e - 1 + 1, ?_⟩
    have hL :
        (runFrom c t).leftRev =
          EncodeSimΓ.cell (σ := σ) (k := k) none ::
            List.replicate (w.length + e - 1)
              (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
      rw [hadd', honto.2.2.1, hleft, hrest]
    exact hL.trans (by rw [← List.replicate_succ])
  · have hwlen : (encWord σ w).length ≠ 0 := by
      intro h
      have hz : (encWord σ w).length = 0 := h
      rw [length_encWord (σ := σ) w] at hz
      exact (Nat.mul_pos (List.length_pos_iff.mpr hw)
        (encWordWidth_pos σ)).ne' hz
    have hdec : decide ((encWord σ w).length = 0) = false :=
      decide_eq_false hwlen
    have hr :
        (runFrom c t).right =
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            (bitCells (σ := σ) (k := k) (encWord σ w) ++
              [EncodeSimΓ.cell (σ := σ) (k := k)
                (some (rightCell k false)),
                EncodeSimΓ.cell (σ := σ) (k := k) none]) := by
      rw [hadd', honto.2.2.2, List.reverse_reverse]
    have hr' :
        encodeSimCells (σ := σ) (simEncode (k := k) (encWord σ w)) ++
            [EncodeSimΓ.cell (σ := σ) (k := k) none] =
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            (bitCells (σ := σ) (k := k) (encWord σ w) ++
              [EncodeSimΓ.cell (σ := σ) (k := k)
                (some (rightCell k false)),
                EncodeSimΓ.cell (σ := σ) (k := k) none]) := by
      rw [encodeSimCells_simEncode, hdec, List.cons_append, List.append_assoc]
      rfl
    exact hr.trans hr'.symm

/-- From the official start configuration, the shuttle writes
`simEncode (encWord σ w)` and sits on the origin in `backToOrigin`. -/
theorem runFrom_parked_all_to_ready_le (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (c : Config (encodeSimTM (σ := σ) tm))
    (hw : w ≠ []) (hpark : IsShuttleParked tm w w.length c) :
    ∃ t, t ≤ 2 * (w.length * encWordWidth σ) + 5 ∧
      IsEncodeReady tm w (runFrom c t) := by
  obtain ⟨hjpos, hjle, hnh, hst, e, head, rest, hsplit, hleft, hright⟩ := hpark
  have hsr :
      shuttleRight (k := k) w w.length =
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          bitCells (σ := σ) (k := k) (encWord σ w) := by
    have htake : w.take w.length = w := List.take_length
    simpa [htake] using shuttleRight_of_pos (k := k) w hjpos
  have hsl :
      shuttleLeftRev (k := k) w w.length =
        List.replicate w.length
          (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    simp [shuttleLeftRev, List.drop_length]
  have hsum :
      shuttleLeftRev (k := k) w w.length ++
        List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none) =
        List.replicate (w.length + e)
          (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    rw [hsl]
    exact (List.replicate_add (α := EncodeSimΓ σ k) w.length e
      (EncodeSimΓ.cell (σ := σ) (k := k) none)).symm
  have hheadrest :
      head :: rest =
        List.replicate (w.length + e)
          (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    refine hsplit.symm.trans ?_
    exact hsum
  have hpos : 0 < w.length + e := Nat.add_pos_left hjpos e
  have hrep :
      List.replicate (w.length + e)
        (EncodeSimΓ.cell (σ := σ) (k := k) none) =
        EncodeSimΓ.cell (σ := σ) (k := k) none ::
          List.replicate (w.length + e - 1)
            (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    have hn : w.length + e = (w.length + e - 1) + 1 := by omega
    rw [hn]
    exact List.replicate_succ
  have hhead : head = EncodeSimΓ.cell (σ := σ) (k := k) none :=
    (List.cons.inj (hheadrest.trans hrep)).1
  have hrest :
      rest =
        List.replicate (w.length + e - 1)
          (EncodeSimΓ.cell (σ := σ) (k := k) none) :=
    (List.cons.inj (hheadrest.trans hrep)).2
  have hright0 :
      c.right =
        EncodeSimΓ.cell (σ := σ) (k := k) none ::
          (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            bitCells (σ := σ) (k := k) (encWord σ w)) :=
    hright.trans
      ((congrArg (fun s => s :: shuttleRight (k := k) w w.length) hhead).trans
        (congrArg (List.cons _) hsr))
  have hencNe : encWord σ w ≠ [] := by
    intro h
    have hz : (encWord σ w).length = 0 := by simp [h]
    rw [length_encWord (σ := σ) w] at hz
    exact (Nat.mul_pos (List.length_pos_iff.mpr hw)
      (encWordWidth_pos σ)).ne' hz
  have hbits : bitCells (σ := σ) (k := k) (encWord σ w) ≠ [] :=
    bitCells_ne_nil hencNe
  have hinsp :=
    runFrom_seekLeft_on_blank (tm := tm) (c := c) false
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
        bitCells (σ := σ) (k := k) (encWord σ w))
      hnh hst hright0 (List.cons_ne_nil _ _)
  have hstep :=
    runFrom_inspect_origin (tm := tm) (c := runFrom c 1) false
      (EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      (bitCells (σ := σ) (k := k) (encWord σ w))
      hinsp.1 hinsp.2.1 hinsp.2.2.1
      (by rw [hinsp.2.2.2])
      hbits
  have hall :
      ∀ s ∈ bitCells (σ := σ) (k := k) (encWord σ w),
        s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none :=
    fun s hs => ne_cell_none_of_mem_bitCells _ hs
  have hskip :=
    runFrom_writeRightSeek_skip_end (tm := tm)
      (c := runFrom (runFrom c 1) 1) false
      (bitCells (σ := σ) (k := k) (encWord σ w))
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
        EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      hbits hstep.1 hstep.2.1 hstep.2.2.1
      (by rw [hstep.2.2.2]) hall
  have hwrite :=
    runFrom_writeRightSeek_write (tm := tm)
      (c := runFrom (runFrom (runFrom c 1) 1)
        (bitCells (σ := σ) (k := k) (encWord σ w)).length)
      false
      ((bitCells (σ := σ) (k := k) (encWord σ w)).reverse ++
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      hskip.1 hskip.2.1 hskip.2.2.1 hskip.2.2.2
  have hleftW :
      (runFrom (runFrom (runFrom (runFrom c 1) 1)
          (bitCells (σ := σ) (k := k) (encWord σ w)).length) 1).leftRev =
        EncodeSimΓ.cell (σ := σ) (k := k) (some (rightCell k false)) ::
          ((bitCells (σ := σ) (k := k) (encWord σ w)).reverse ++
            EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
              EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev) :=
    hwrite.2.2.1
  have hoff :=
    runFrom_backToOrigin_off_blank (tm := tm)
      (c := runFrom (runFrom (runFrom (runFrom c 1) 1)
        (bitCells (σ := σ) (k := k) (encWord σ w)).length) 1)
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (rightCell k false)))
      ((bitCells (σ := σ) (k := k) (encWord σ w)).reverse ++
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      hwrite.1 hwrite.2.1 hleftW hwrite.2.2.2
  have hallxs :
      ∀ t ∈ (bitCells (σ := σ) (k := k) (encWord σ w)).reverse,
        isOriginCell t = false := by
    intro t ht
    have : t ∈ bitCells (σ := σ) (k := k) (encWord σ w) := by
      simpa [List.mem_reverse] using ht
    exact isOriginCell_of_mem_bitCells _ this
  have honto :=
    runFrom_backToOrigin_onto_origin (tm := tm)
      (c := runFrom (runFrom (runFrom (runFrom (runFrom c 1) 1)
        (bitCells (σ := σ) (k := k) (encWord σ w)).length) 1) 1)
      (EncodeSimΓ.cell (σ := σ) (k := k) (some (rightCell k false)))
      (bitCells (σ := σ) (k := k) (encWord σ w)).reverse
      (EncodeSimΓ.cell (σ := σ) (k := k) none :: c.leftRev)
      [EncodeSimΓ.cell (σ := σ) (k := k) none]
      (isOriginCell_rightCell false) hallxs
      hoff.1 hoff.2.1
      hoff.2.2.1
      hoff.2.2.2
  let nBits := (bitCells (σ := σ) (k := k) (encWord σ w)).length
  have hnrev :
      (bitCells (σ := σ) (k := k) (encWord σ w)).reverse.length = nBits :=
    List.length_reverse
  let t := 1 + 1 + nBits + 1 + 1 + (nBits + 1)
  have hadd :
      runFrom c t =
        runFrom (runFrom (runFrom (runFrom (runFrom (runFrom c 1) 1)
            nBits) 1) 1)
          (nBits + 1) := by
    have h1 : runFrom c (1 + 1) = runFrom (runFrom c 1) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c 1 1
    have h2 : runFrom c (1 + 1 + nBits) =
        runFrom (runFrom c (1 + 1)) nBits :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c (1 + 1) nBits
    have h3 : runFrom c (1 + 1 + nBits + 1) =
        runFrom (runFrom c (1 + 1 + nBits)) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c (1 + 1 + nBits) 1
    have h4 : runFrom c (1 + 1 + nBits + 1 + 1) =
        runFrom (runFrom c (1 + 1 + nBits + 1)) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c (1 + 1 + nBits + 1) 1
    have h5 : runFrom c t =
        runFrom (runFrom c (1 + 1 + nBits + 1 + 1)) (nBits + 1) :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c
        (1 + 1 + nBits + 1 + 1) (nBits + 1)
    have hinner : runFrom c (1 + 1 + nBits + 1 + 1) =
        runFrom (runFrom (runFrom (runFrom (runFrom c 1) 1) nBits) 1) 1 := by
      rw [h4, h3, h2, h1]
    rw [h5, hinner]
  have hadd' :
      runFrom c t =
        runFrom (runFrom (runFrom (runFrom (runFrom (runFrom c 1) 1)
            (bitCells (σ := σ) (k := k) (encWord σ w)).length) 1) 1)
          ((bitCells (σ := σ) (k := k) (encWord σ w)).reverse.length + 1) := by
    rw [hnrev]
    exact hadd
  have htle : t ≤ 2 * (w.length * encWordWidth σ) + 5 := by
    have hn : nBits = w.length * encWordWidth σ := by
      change (bitCells (σ := σ) (k := k) (encWord σ w)).length =
        w.length * encWordWidth σ
      rw [length_bitCells, length_encWord]
    -- t = 2 * nBits + 5
    have ht' : t = 2 * nBits + 5 := by
      change 1 + 1 + nBits + 1 + 1 + (nBits + 1) = 2 * nBits + 5
      omega
    rw [ht', hn]
  refine ⟨t, htle, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hadd']; exact honto.1
  · rw [hadd']; exact honto.2.1
  · rw [hadd']
    exact scanned_eq_of_right_cons _ honto.2.2.2
  · refine ⟨w.length + e - 1 + 1, ?_⟩
    have hL :
        (runFrom c t).leftRev =
          EncodeSimΓ.cell (σ := σ) (k := k) none ::
            List.replicate (w.length + e - 1)
              (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
      rw [hadd', honto.2.2.1, hleft, hrest]
    exact hL.trans (by rw [← List.replicate_succ])
  · have hwlen : (encWord σ w).length ≠ 0 := by
      intro h
      have hz : (encWord σ w).length = 0 := h
      rw [length_encWord (σ := σ) w] at hz
      exact (Nat.mul_pos (List.length_pos_iff.mpr hw)
        (encWordWidth_pos σ)).ne' hz
    have hdec : decide ((encWord σ w).length = 0) = false :=
      decide_eq_false hwlen
    have hr :
        (runFrom c t).right =
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            (bitCells (σ := σ) (k := k) (encWord σ w) ++
              [EncodeSimΓ.cell (σ := σ) (k := k)
                (some (rightCell k false)),
                EncodeSimΓ.cell (σ := σ) (k := k) none]) := by
      rw [hadd', honto.2.2.2, List.reverse_reverse]
    have hr' :
        encodeSimCells (σ := σ) (simEncode (k := k) (encWord σ w)) ++
            [EncodeSimΓ.cell (σ := σ) (k := k) none] =
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            (bitCells (σ := σ) (k := k) (encWord σ w) ++
              [EncodeSimΓ.cell (σ := σ) (k := k)
                (some (rightCell k false)),
                EncodeSimΓ.cell (σ := σ) (k := k) none]) := by
      rw [encodeSimCells_simEncode, hdec, List.cons_append, List.append_assoc]
      rfl
    exact hr.trans hr'.symm

/-- From the official start configuration, the shuttle writes
`simEncode (encWord σ w)` and sits on the origin in `backToOrigin`. -/
theorem run_encode_ready (tm : Turing.MultiTapeTM k Bool S) (w : List σ) :
    ∃ t, IsEncodeReady tm w (run (encodeSimTM (σ := σ) tm) w t) := by
  if hw : w = [] then
    subst hw
    exact ⟨8, isEncodeReady_empty (σ := σ) (k := k) tm⟩
  else
    have hmid := isShuttleMid_zero (tm := tm) w
    obtain ⟨t0, hpark⟩ :=
      runFrom_mid_zero_encode_all (tm := tm) w
        (run (encodeSimTM (σ := σ) tm) w (w.length + 2)) hw hmid
    obtain ⟨t1, hready⟩ :=
      runFrom_parked_all_to_ready (tm := tm) w
        (runFrom (run (encodeSimTM (σ := σ) tm) w (w.length + 2)) t0)
        hw hpark
    refine ⟨w.length + 2 + t0 + t1, ?_⟩
    have hadd :
        run (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0 + t1) =
          runFrom (runFrom
            (run (encodeSimTM (σ := σ) tm) w (w.length + 2)) t0) t1 := by
      have h1 :
          run (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0) =
            runFrom (run (encodeSimTM (σ := σ) tm) w (w.length + 2)) t0 :=
        run_add (encodeSimTM (σ := σ) tm) w (w.length + 2) t0
      have h2 :
          run (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0 + t1) =
            runFrom (run (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0)) t1 :=
        run_add (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0) t1
      rw [h2, h1]
    rw [hadd]
    exact hready


/-- Numeric comparison used by `run_encode_ready_le`. -/
theorem encodeReadyBound_le (n W : ℕ) :
    2 * n ^ 2 * (W + 1) + n * (6 + 4 * W) + 7 ≤
      8 * (n + 1) ^ 2 * (W + 1) := by
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
    rw [Nat.pow_two, Nat.pow_two]
    ring
  have hextra :
      2 * n ^ 2 * (W + 1) + n * (6 + 4 * W) + 7 +
        (6 * n ^ 2 * (W + 1) + 12 * n * W + 10 * n + 8 * W + 1) =
        8 * (n + 1) ^ 2 * (W + 1) := by
    rw [hsq]
    ring
  have hle :
      2 * n ^ 2 * (W + 1) + n * (6 + 4 * W) + 7 ≤
        2 * n ^ 2 * (W + 1) + n * (6 + 4 * W) + 7 +
          (6 * n ^ 2 * (W + 1) + 12 * n * W + 10 * n + 8 * W + 1) :=
    Nat.le_add_right _ _
  exact hle.trans (le_of_eq hextra)

/-- A polynomial bound on the time to reach an encode-ready configuration. -/
theorem run_encode_ready_le (tm : Turing.MultiTapeTM k Bool S) (w : List σ) :
    ∃ t, t ≤ 8 * (w.length + 1) ^ 2 * (encWordWidth σ + 1) ∧
      IsEncodeReady tm w (run (encodeSimTM (σ := σ) tm) w t) := by
  if hw : w = [] then
    subst hw
    refine ⟨8, ?_, isEncodeReady_empty (σ := σ) (k := k) tm⟩
    have hlen : ([] : List σ).length = 0 := List.length_nil
    rw [hlen]
    have hpow : (0 + 1) ^ 2 = 1 := by
      rw [Nat.zero_add, Nat.pow_two, Nat.one_mul]
    rw [hpow]
    exact Nat.le_mul_of_pos_right 8 (Nat.succ_pos _)
  else
    have hmid := isShuttleMid_zero (tm := tm) w
    obtain ⟨t0, ht0, hpark⟩ :=
      runFrom_mid_zero_encode_all_le (tm := tm) w
        (run (encodeSimTM (σ := σ) tm) w (w.length + 2)) hw hmid
    obtain ⟨t1, ht1, hready⟩ :=
      runFrom_parked_all_to_ready_le (tm := tm) w
        (runFrom (run (encodeSimTM (σ := σ) tm) w (w.length + 2)) t0)
        hw hpark
    refine ⟨w.length + 2 + t0 + t1, ?_, ?_⟩
    · have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
      have hWpos : 0 < encWordWidth σ := encWordWidth_pos σ
      have hsum : w.length + 2 + t0 + t1 ≤
          w.length + 2 +
            w.length * shuttleCycleBound w.length (encWordWidth σ) +
            (2 * (w.length * encWordWidth σ) + 5) :=
        Nat.add_le_add (Nat.add_le_add_left ht0 (w.length + 2)) ht1
      have hexp :
          w.length + 2 +
              w.length * shuttleCycleBound w.length (encWordWidth σ) +
              (2 * (w.length * encWordWidth σ) + 5) =
            2 * w.length ^ 2 * (encWordWidth σ + 1) +
              w.length * (6 + 4 * encWordWidth σ) + 7 := by
        simp only [shuttleCycleBound]
        rw [Nat.pow_two]
        ring
      have hcmp :
          2 * w.length ^ 2 * (encWordWidth σ + 1) +
              w.length * (6 + 4 * encWordWidth σ) + 7 ≤
            8 * (w.length + 1) ^ 2 * (encWordWidth σ + 1) :=
        encodeReadyBound_le w.length (encWordWidth σ)
      exact hsum.trans (hexp.symm ▸ hcmp)
    · have hadd :
          run (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0 + t1) =
            runFrom (runFrom
              (run (encodeSimTM (σ := σ) tm) w (w.length + 2)) t0) t1 := by
        have h1 :
            run (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0) =
              runFrom (run (encodeSimTM (σ := σ) tm) w (w.length + 2)) t0 :=
          run_add (encodeSimTM (σ := σ) tm) w (w.length + 2) t0
        have h2 :
            run (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0 + t1) =
              runFrom (run (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0)) t1 :=
          run_add (encodeSimTM (σ := σ) tm) w (w.length + 2 + t0) t1
        rw [h2, h1]
      rw [hadd]
      exact hready

end Env
