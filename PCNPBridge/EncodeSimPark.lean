/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import PCNPBridge.EncodeSimShuttle

/-!
# Shuttle cycles: from mid-encoding to a parked prefix, then the right mark

This file composes the one-symbol write and `toOrigin` parking lemmas.
The lifted simulation, output-bit postamble, polynomial bound, and
membership transfer are not claimed here.
-/

namespace Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- Time from mid-encoding at `j = 0` to the first-symbol write start. -/
def midZeroWriteReadyTime (w : List σ) : ℕ :=
  w.length + 2 + 1 + (w.length - 1 + 1)

theorem midZeroWriteReadyTime_cons (a : σ) (xs : List σ) :
    midZeroWriteReadyTime (a :: xs) =
      (a :: xs).length + 2 + 1 + (xs.length + 1) := by
  simp [midZeroWriteReadyTime]

/-- After writing the first symbol and parking, the cells immediately
to the right of the parked head (skipping the parked left-cell and
starting at the origin) are `origin :: symbolCells a true`. -/
theorem shuttleRight_one_symbol (a : σ) (xs : List σ) :
    shuttleRight (k := k) (a :: xs) 1 =
      .cell (some (originCell k)) :: symbolCells (k := k) a true := by
  have hsr :=
    shuttleRight_succ_bitCells (σ := σ) (k := k) (a :: xs) 0 a xs (by simp)
  simp [List.take] at hsr
  rw [hsr, encWord_nil, bitCells_append_symbol]
  simp [symbolCells_eq_bitCells_of_first]

/-- From mid-encoding at `j = 0` of a nonempty word, one shuttle cycle
writes the first official symbol and parks immediately left of the
origin (`IsShuttleParked` at `j = 1`). -/
theorem runFrom_mid_zero_encode_first (tm : Turing.MultiTapeTM k Bool S)
    (a : σ) (xs : List σ)
    (c : Config (encodeSimTM (σ := σ) tm))
    (hmid : IsShuttleMid tm (a :: xs) 0 c) :
    ∃ t, t ≤ 2 * (a :: xs).length + 2 * encWordWidth σ + 5 ∧
      IsShuttleParked tm (a :: xs) 1 (runFrom c t) := by
  obtain ⟨e, hnh, hst, hleft, hright⟩ :=
    runFrom_mid_zero_to_write_ready (tm := tm) a xs c hmid
  let t0 := (a :: xs).length + 2 + 1 + (xs.length + 1)
  let Lwrite :=
    (xs.map (EncodeSimΓ.orig (k := k))).reverse ++
      EncodeSimΓ.cell (σ := σ) (k := k) none ::
        List.replicate (e - 1 + 1)
          (EncodeSimΓ.cell (σ := σ) (k := k) none)
  have hLne : Lwrite ≠ [] := by
    intro h
    simp [Lwrite, List.append_eq_nil_iff] at h
  have hleftW :
      (runFrom c t0).leftRev =
        .cell (some (originCell k)) :: Lwrite :=
    hleft
  if hW : 1 < encWordWidth σ then
    have hwrite :=
      runFrom_write_symbol_width_ge_two (tm := tm) (c := runFrom c t0)
        a true (.cell (some (originCell k))) Lwrite
        hW hnh hst hleftW hright
    have hpark :=
      runFrom_park_after_write_width_ge_two (tm := tm)
        (c := runFrom (runFrom c t0) (encWordWidth σ))
        a true Lwrite hW hLne
        hwrite.1 hwrite.2.1 hwrite.2.2.1 hwrite.2.2.2
    let t := t0 + encWordWidth σ + encWordWidth σ
    have hadd :
        runFrom c t =
          runFrom (runFrom (runFrom c t0) (encWordWidth σ))
            (encWordWidth σ) := by
      have h1 : runFrom c (t0 + encWordWidth σ) =
          runFrom (runFrom c t0) (encWordWidth σ) :=
        runFrom_add (M := encodeSimTM (σ := σ) tm) c t0 (encWordWidth σ)
      have h2 : runFrom c t =
          runFrom (runFrom c (t0 + encWordWidth σ)) (encWordWidth σ) := by
        simp [t]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c
          (t0 + encWordWidth σ) (encWordWidth σ)
      rw [h2, h1]
    refine ⟨t, ?_, ?_⟩
    · simp [t, t0]
      omega
    · obtain ⟨b, L', hsplit, hleftP, hrightP⟩ := hpark.2.2
      have hLw :
          Lwrite =
            shuttleLeftRev (k := k) (a :: xs) 1 ++
              List.replicate (e - 1 + 1)
                (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
        simp [Lwrite, shuttleLeftRev_one]
      refine ⟨Nat.succ_pos 0, by simp, ?_, ?_, ⟨e - 1 + 1, b, L', ?_, ?_, ?_⟩⟩
      · rw [hadd]; exact hpark.1
      · rw [hadd]; exact hpark.2.1
      · exact hLw.symm.trans hsplit
      · rw [hadd]; exact hleftP
      · rw [hadd, hrightP]
        exact congrArg (List.cons b) (shuttleRight_one_symbol (k := k) a xs).symm
  else
    have hW1 : encWordWidth σ = 1 := by
      have : 0 < encWordWidth σ := encWordWidth_pos σ
      omega
    have hwrite :=
      runFrom_write_symbol_width_one (tm := tm) (c := runFrom c t0)
        a true (.cell (some (originCell k))) Lwrite
        hW1 hnh hst hleftW hright
    obtain ⟨b, L', hsplit⟩ := List.exists_cons_of_ne_nil hLne
    have hpark :=
      runFrom_park_after_write_width_one (tm := tm)
        (c := runFrom (runFrom c t0) (encWordWidth σ))
        a true b L' hW1 hwrite.1 hwrite.2.1
        (by rw [hwrite.2.2.1, hsplit])
        (by rw [hwrite.2.2.2])
    let t := t0 + encWordWidth σ + 1
    have hadd :
        runFrom c t =
          runFrom (runFrom (runFrom c t0) (encWordWidth σ)) 1 := by
      have h1 : runFrom c (t0 + encWordWidth σ) =
          runFrom (runFrom c t0) (encWordWidth σ) :=
        runFrom_add (M := encodeSimTM (σ := σ) tm) c t0 (encWordWidth σ)
      have h2 : runFrom c t =
          runFrom (runFrom c (t0 + encWordWidth σ)) 1 := by
        simp [t]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c
          (t0 + encWordWidth σ) 1
      rw [h2, h1]
    refine ⟨t, ?_, ?_⟩
    · simp [t, t0]
      omega
    · have hLw :
          Lwrite =
            shuttleLeftRev (k := k) (a :: xs) 1 ++
              List.replicate (e - 1 + 1)
                (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
        simp [Lwrite, shuttleLeftRev_one]
      refine ⟨Nat.succ_pos 0, by simp, ?_, ?_, ⟨e - 1 + 1, b, L', ?_, ?_, ?_⟩⟩
      · rw [hadd]; exact hpark.1
      · rw [hadd]; exact hpark.2.1
      · exact hLw.symm.trans hsplit
      · rw [hadd]; exact hpark.2.2.1
      · rw [hadd, hpark.2.2.2]
        exact congrArg (List.cons b) (shuttleRight_one_symbol (k := k) a xs).symm



omit [DecidableEq σ] in
theorem shuttleLeftRev_succ (w : List σ) (j : ℕ) (a : σ) (xs : List σ)
    (hw : w.drop j = a :: xs) :
    shuttleLeftRev (k := k) w (j + 1) =
      (xs.map (EncodeSimΓ.orig (k := k))).reverse ++
        List.replicate (j + 1) (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
  unfold shuttleLeftRev
  have hdrop : w.drop (j + 1) = xs := by
    have h := (List.drop_drop (l := w) (i := 1) (j := j)).symm
    -- drop (1 + j) w = drop 1 (drop j w)
    simpa [hw, Nat.add_comm] using h
  rw [hdrop]

omit [DecidableEq σ] [Fintype σ] in
theorem length_bitCells (bits : List Bool) :
    (bitCells (σ := σ) (k := k) bits).length = bits.length := by
  simp [bitCells, List.length_mapIdx]

omit [DecidableEq σ] [Fintype σ] in
theorem bitCells_ne_nil {bits : List Bool} (h : bits ≠ []) :
    bitCells (σ := σ) (k := k) bits ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  simp [length_bitCells] at hlen
  exact h hlen

omit [DecidableEq σ] in
theorem encWord_take_ne_nil_of_le (w : List σ) {j : ℕ}
    (hj : 0 < j) (hle : j ≤ w.length) :
    encWord σ (w.take j) ≠ [] := by
  have hlen : (encWord σ (w.take j)).length =
      (w.take j).length * encWordWidth σ := length_encWord (w.take j)
  have htake : (w.take j).length = j := by
    simp [List.length_take, Nat.min_eq_left hle]
  intro h
  have hz : (encWord σ (w.take j)).length = 0 := by simp [h]
  rw [hlen, htake] at hz
  have hpos : 0 < j * encWordWidth σ :=
    Nat.mul_pos hj (encWordWidth_pos σ)
  omega

omit [DecidableEq σ] [Fintype σ] in
theorem parked_left_split (w : List σ) (j e : ℕ) (a : σ) (xs : List σ)
    (head : EncodeSimΓ σ k) (rest : List (EncodeSimΓ σ k))
    (hw : w.drop j = a :: xs)
    (hsplit :
      shuttleLeftRev (k := k) w j ++
        List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none) =
          head :: rest) :
    head = EncodeSimΓ.orig (k := k) ((a :: xs).getLast (by simp)) ∧
      rest =
        (((a :: xs).dropLast).map (EncodeSimΓ.orig (k := k))).reverse ++
          (List.replicate j (EncodeSimΓ.cell (σ := σ) (k := k) none) ++
            List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none)) := by
  have hdl : (a :: xs).dropLast = (a :: xs).take ((a :: xs).length - 1) :=
    List.dropLast_eq_take
  have hrev :
      ((a :: xs).map (EncodeSimΓ.orig (k := k))).reverse =
        EncodeSimΓ.orig (k := k) ((a :: xs).getLast (by simp)) ::
          (((a :: xs).dropLast).map (EncodeSimΓ.orig (k := k))).reverse := by
    rw [hdl]
    exact reverse_map_orig_getLast (a :: xs) (by simp)
  have hsl :
      shuttleLeftRev (k := k) w j =
        ((a :: xs).map (EncodeSimΓ.orig (k := k))).reverse ++
          List.replicate j (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    simp [shuttleLeftRev, hw]
  have hfull :
      head :: rest =
        EncodeSimΓ.orig (k := k) ((a :: xs).getLast (by simp)) ::
          ((((a :: xs).dropLast).map (EncodeSimΓ.orig (k := k))).reverse ++
            (List.replicate j (EncodeSimΓ.cell (σ := σ) (k := k) none) ++
              List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none))) := by
    calc
      head :: rest
          = shuttleLeftRev (k := k) w j ++
              List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none) :=
            hsplit.symm
      _ = ((a :: xs).map (EncodeSimΓ.orig (k := k))).reverse ++
              List.replicate j (EncodeSimΓ.cell (σ := σ) (k := k) none) ++
              List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none) :=
            by rw [hsl]
      _ = EncodeSimΓ.orig (k := k) ((a :: xs).getLast (by simp)) ::
              (((a :: xs).dropLast).map (EncodeSimΓ.orig (k := k))).reverse ++
              List.replicate j (EncodeSimΓ.cell (σ := σ) (k := k) none) ++
              List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none) :=
            by rw [hrev]
      _ = EncodeSimΓ.orig (k := k) ((a :: xs).getLast (by simp)) ::
              ((((a :: xs).dropLast).map (EncodeSimΓ.orig (k := k))).reverse ++
                (List.replicate j (EncodeSimΓ.cell (σ := σ) (k := k) none) ++
                  List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none))) :=
            by simp [List.append_assoc]
  exact List.cons.inj hfull

/-- From a parked mid-encoding with at least one official symbol still
to write, `seekLeft` walks off the rightmost remaining original, bounces
on the newest erasure blank, and re-enters `inspect` on the next official
symbol. -/
theorem runFrom_parked_to_inspect (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (j : ℕ) (a : σ) (xs : List σ)
    (c : Config (encodeSimTM (σ := σ) tm))
    (hj : 0 < j) (hw : w.drop j = a :: xs)
    (hpark : IsShuttleParked tm w j c) :
    ¬ (runFrom c ((a :: xs).length + 1)).IsHalting ∧
      (runFrom c ((a :: xs).length + 1)).state = .pre (.inspect false) ∧
      (∃ e,
        (runFrom c ((a :: xs).length + 1)).leftRev =
          List.replicate (j + e - 1 + 1)
            (EncodeSimΓ.cell (σ := σ) (k := k) none) ∧
        (runFrom c ((a :: xs).length + 1)).right =
          (a :: xs).map (EncodeSimΓ.orig (k := k)) ++
            shuttleRight (k := k) w j) := by
  obtain ⟨hjpos, hjle, hnh, hst, e, head, rest, hsplit, hleft, hright⟩ := hpark
  have ⟨hhead, hrest⟩ :=
    parked_left_split (k := k) w j e a xs head rest hw hsplit
  have hright0 :
      c.right =
        EncodeSimΓ.orig (k := k) ((a :: xs).getLast (by simp)) ::
          shuttleRight (k := k) w j :=
    hright.trans (congrArg (fun s => s :: shuttleRight (k := k) w j) hhead)
  have hleft0 :
      c.leftRev =
        (((a :: xs).dropLast).map (EncodeSimΓ.orig (k := k))).reverse ++
          (List.replicate j (EncodeSimΓ.cell (σ := σ) (k := k) none) ++
            List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none)) :=
    hleft.trans hrest
  have hwalk :=
    runFrom_seekLeft_walk_on_orig (tm := tm) (c := c) false
      (a :: xs).dropLast ((a :: xs).getLast (by simp))
      (List.replicate j (EncodeSimΓ.cell (σ := σ) (k := k) none) ++
        List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none))
      (shuttleRight (k := k) w j)
      hnh hst hleft0 hright0
  have hlenpre : (a :: xs).dropLast.length = (a :: xs).length - 1 :=
    List.length_dropLast
  have hn :
      List.replicate j (EncodeSimΓ.cell (σ := σ) (k := k) none) ++
        List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none) =
      List.replicate (j + e) (EncodeSimΓ.cell (σ := σ) (k := k) none) :=
    (List.replicate_add j e (EncodeSimΓ.cell (σ := σ) (k := k) none)).symm
  have hleftW :
      (runFrom c (a :: xs).dropLast.length).leftRev =
        List.replicate (j + e)
          (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    rw [hwalk.2.2.1, hn]
  have hrightW :
      (runFrom c (a :: xs).dropLast.length).right =
        (a :: xs).map (EncodeSimΓ.orig (k := k)) ++
          shuttleRight (k := k) w j :=
    hwalk.2.2.2.trans <|
      congrArg
        (fun l : List σ =>
          l.map (EncodeSimΓ.orig (k := k)) ++ shuttleRight (k := k) w j)
        (List.dropLast_append_getLast (l := a :: xs) (List.cons_ne_nil _ _))
  have hsr_cons :
      shuttleRight (k := k) w j =
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          (shuttleRight (k := k) w j).tail := by
    have : j ≠ 0 := hj.ne'
    simp [shuttleRight, this]
  have honto :=
    runFrom_seekLeft_step_onto_blank (tm := tm)
      (c := runFrom c (a :: xs).dropLast.length) false
      (a :: xs) (j + e) (shuttleRight (k := k) w j).tail
      hwalk.1 hwalk.2.1 hleftW
      (hrightW.trans (congrArg
        (fun t => (a :: xs).map (EncodeSimΓ.orig (k := k)) ++ t) hsr_cons))
  have hysne :
      ((a :: xs).map (EncodeSimΓ.orig (k := k)) ++
        shuttleRight (k := k) w j) ≠ [] := by
    rw [List.map_cons]
    exact List.cons_ne_nil _ _
  have hbounce :=
    runFrom_seekLeft_on_blank (tm := tm)
      (c := runFrom (runFrom c (a :: xs).dropLast.length) 1) false
      ((a :: xs).map (EncodeSimΓ.orig (k := k)) ++
        shuttleRight (k := k) w j)
      honto.1 honto.2.1
      (honto.2.2.2.trans (congrArg
        (fun t =>
          EncodeSimΓ.cell (σ := σ) (k := k) none ::
            ((a :: xs).map (EncodeSimΓ.orig (k := k)) ++ t))
        hsr_cons.symm))
      hysne
  have hadd :
      runFrom c ((a :: xs).length + 1) =
        runFrom (runFrom (runFrom c (a :: xs).dropLast.length) 1) 1 := by
    have hsum : (a :: xs).length + 1 = (a :: xs).dropLast.length + 1 + 1 := by
      simp [hlenpre]
    have h1 :
        runFrom c ((a :: xs).dropLast.length + 1) =
          runFrom (runFrom c (a :: xs).dropLast.length) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c
        (a :: xs).dropLast.length 1
    have h2 :
        runFrom c ((a :: xs).dropLast.length + 1 + 1) =
          runFrom (runFrom c ((a :: xs).dropLast.length + 1)) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c
        ((a :: xs).dropLast.length + 1) 1
    conv => lhs; rw [hsum]
    rw [h2, h1]
  refine ⟨?_, ?_, e, ?_, ?_⟩
  · rw [hadd]; exact hbounce.1
  · rw [hadd]; exact hbounce.2.1
  · rw [hadd, hbounce.2.2.1, honto.2.2.1]
    -- blank :: replicate (j+e-1) = replicate (j+e-1+1)
    have hrep :
        EncodeSimΓ.cell (σ := σ) (k := k) none ::
            List.replicate (j + e - 1)
              (EncodeSimΓ.cell (σ := σ) (k := k) none) =
          List.replicate (j + e - 1 + 1)
            (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
      rw [List.replicate_succ]
    exact hrep
  · rw [hadd, hbounce.2.2.2]


omit [DecidableEq σ] [Fintype σ] in
theorem reverse_eq_getLast_cons_dropLast {α : Type} {l : List α} (h : l ≠ []) :
    l.reverse = l.getLast h :: l.dropLast.reverse := by
  calc
    l.reverse
        = (l.dropLast ++ [l.getLast h]).reverse := by
          rw [List.dropLast_append_getLast (l := l) h]
    _ = [l.getLast h].reverse ++ l.dropLast.reverse := by rw [List.reverse_append]
    _ = l.getLast h :: l.dropLast.reverse := by simp

omit [DecidableEq σ] in
theorem shuttleRight_of_pos (w : List σ) {j : ℕ} (hj : 0 < j) :
    shuttleRight (k := k) w j =
      EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
        bitCells (σ := σ) (k := k) (encWord σ (w.take j)) := by
  simp [shuttleRight, hj.ne']

/-- From a parked mid-encoding with official symbols remaining, the
shuttle inspects the next symbol, walks to the first trailing blank
to the right of the already-written bits, and is ready to write. -/
theorem runFrom_parked_to_write_ready (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (j : ℕ) (a : σ) (xs : List σ)
    (c : Config (encodeSimTM (σ := σ) tm))
    (hj : 0 < j) (hw : w.drop j = a :: xs)
    (hpark : IsShuttleParked tm w j c) :
    ∃ t e,
      t =
        (a :: xs).length + 1 + 1 +
          (xs.length + 1 +
          (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length) ∧
      ¬ (runFrom c t).IsHalting ∧
      (runFrom c t).state = .pre (.toEnd a false) ∧
      (runFrom c t).leftRev =
        (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).reverse ++
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            ((xs.map (EncodeSimΓ.orig (k := k))).reverse ++
              EncodeSimΓ.cell (σ := σ) (k := k) none ::
                List.replicate (j + e - 1 + 1)
                  (EncodeSimΓ.cell (σ := σ) (k := k) none)) ∧
      (runFrom c t).right =
        [EncodeSimΓ.cell (σ := σ) (k := k) none] := by
  obtain ⟨hinsp_nh, hinsp_st, e, hinsp_left, hinsp_right⟩ :=
    runFrom_parked_to_inspect (tm := tm) w j a xs c hj hw hpark
  let t0 := (a :: xs).length + 1
  have hys' :
      xs.map (EncodeSimΓ.orig (k := k)) ++ shuttleRight (k := k) w j ≠ [] := by
    rw [shuttleRight_of_pos (k := k) w hj]
    simp
  have hstep :=
    runFrom_inspect_orig (tm := tm) (c := runFrom c t0) false a
      (List.replicate (j + e - 1 + 1)
        (EncodeSimΓ.cell (σ := σ) (k := k) none))
      (xs.map (EncodeSimΓ.orig (k := k)) ++ shuttleRight (k := k) w j)
      hinsp_nh hinsp_st hinsp_left
      (hinsp_right.trans (by rw [List.map_cons, List.cons_append]))
      hys'
  have hsr := shuttleRight_of_pos (k := k) w hj
  have hcs :
      xs.map (EncodeSimΓ.orig (k := k)) ++
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            bitCells (σ := σ) (k := k) (encWord σ (w.take j)) =
        xs.map (EncodeSimΓ.orig (k := k)) ++ shuttleRight (k := k) w j := by
    rw [hsr]
  have hall :
      ∀ s ∈ xs.map (EncodeSimΓ.orig (k := k)) ++
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            bitCells (σ := σ) (k := k) (encWord σ (w.take j)),
        s ≠ EncodeSimΓ.cell (σ := σ) (k := k) none := by
    intro s hs
    cases List.mem_append.mp hs with
    | inl h =>
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
        exact ne_cell_none_orig b
    | inr h =>
        cases (List.mem_cons.mp h) with
        | inl horig =>
            cases horig
            exact ne_cell_none_origin
        | inr hbit =>
            exact ne_cell_none_of_mem_bitCells _ hbit
  have hcsne :
      xs.map (EncodeSimΓ.orig (k := k)) ++
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            bitCells (σ := σ) (k := k) (encWord σ (w.take j)) ≠ [] := by
    simp
  have hskip :=
    runFrom_toEnd_skip_end (tm := tm) (c := runFrom (runFrom c t0) 1)
      a false
      (xs.map (EncodeSimΓ.orig (k := k)) ++
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          bitCells (σ := σ) (k := k) (encWord σ (w.take j)))
      (EncodeSimΓ.cell (σ := σ) (k := k) none ::
        List.replicate (j + e - 1 + 1)
          (EncodeSimΓ.cell (σ := σ) (k := k) none))
      hcsne hstep.1 hstep.2.1 hstep.2.2.1
      (hstep.2.2.2.trans hcs.symm) hall
  let t := t0 + 1 +
      (xs.length + 1 + (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length)
  have hlen :
      (xs.map (EncodeSimΓ.orig (k := k)) ++
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length =
        xs.length + 1 +
          (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length := by
    simp
    ac_rfl
  have hadd :
      runFrom c t = runFrom (runFrom (runFrom c t0) 1)
        (xs.length + 1 +
          (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length) := by
    have h1 : runFrom c (t0 + 1) = runFrom (runFrom c t0) 1 :=
      runFrom_add (M := encodeSimTM (σ := σ) tm) c t0 1
    have h2 :
        runFrom c t =
          runFrom (runFrom c (t0 + 1))
            (xs.length + 1 +
              (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length) := by
      simp [t]
      exact runFrom_add (M := encodeSimTM (σ := σ) tm) c (t0 + 1)
        (xs.length + 1 +
          (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length)
    rw [h2, h1]
  refine ⟨t, e, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hadd, ← hlen]; exact hskip.1
  · rw [hadd, ← hlen]; exact hskip.2.1
  · rw [hadd, ← hlen, hskip.2.2.1]
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
    rfl
  · rw [hadd, ← hlen]; exact hskip.2.2.2

/-- After writing a new symbol to the right of already-written `oldBits`,
walk back through the new bits and the old bits onto the origin and park. -/
theorem runFrom_park_after_write_with_old (tm : Turing.MultiTapeTM k Bool S)
    (c : Config (encodeSimTM (σ := σ) tm)) (a : σ) (first : Bool)
    (oldBits leftOfOrigin : List (EncodeSimΓ σ k))
    (hold : oldBits ≠ [])
    (hlo : leftOfOrigin ≠ [])
    (hallold : ∀ t ∈ oldBits, isOriginCell t = false)
    (hnh : ¬ c.IsHalting)
    (hst : c.state = .pre (.toEnd a first))
    (hleft : c.leftRev =
      oldBits.reverse ++
        EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
          leftOfOrigin)
    (hright : c.right = [EncodeSimΓ.cell (σ := σ) (k := k) none]) :
    ∃ t, t ≤ 2 * encWordWidth σ + oldBits.length ∧
      ¬ (runFrom c t).IsHalting ∧
      (runFrom c t).state = .pre (.seekLeft false) ∧
      (∃ b L', leftOfOrigin = b :: L' ∧
        (runFrom c t).leftRev = L' ∧
        (runFrom c t).right =
          b :: EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            (oldBits ++ symbolCells (k := k) a first)) := by
  have hrev := reverse_eq_getLast_cons_dropLast (l := oldBits) hold
  have hleft' :
      c.leftRev =
        (oldBits.getLast hold) ::
          (oldBits.dropLast.reverse ++
            EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
              leftOfOrigin) := by
    rw [hleft, hrev, List.cons_append]
  if hW : 1 < encWordWidth σ then
    have hwrite :=
      runFrom_write_symbol_width_ge_two (tm := tm) (c := c) a first
        (oldBits.getLast hold)
        (oldBits.dropLast.reverse ++
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            leftOfOrigin)
        hW hnh hst hleft' hright
    have hxs :
        (runFrom c (encWordWidth σ)).leftRev =
          ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
            (oldBits.reverse ++
              EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
                leftOfOrigin) := by
      rw [hwrite.2.2.1]
      exact congrArg
        (fun l =>
          ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
            l)
        (by
          rw [← List.cons_append, hrev.symm])
    have hallxs :
        ∀ t ∈ ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
            oldBits.reverse,
          isOriginCell t = false := by
      intro t ht
      cases List.mem_append.mp ht with
      | inl h =>
          have ht' : t ∈ (symbolCells (k := k) a first).take (encWordWidth σ - 2) := by
            simpa [List.mem_reverse] using h
          have ht'' : t ∈ symbolCells (k := k) a first :=
            List.mem_of_mem_take ht'
          exact isOriginCell_of_mem_symbolCells a first ht''
      | inr h =>
          have ht' : t ∈ oldBits := by simpa [List.mem_reverse] using h
          exact hallold t ht'
    have hdropne : (symbolCells (k := k) a first).drop (encWordWidth σ - 2) ≠ [] := by
      have hlen : (symbolCells (k := k) a first).length = encWordWidth σ :=
        length_symbolCells a first
      intro hnil
      have := congrArg List.length hnil
      simp [List.length_drop, hlen] at this
      omega
    obtain ⟨s, ys, hdrop⟩ :=
      List.exists_cons_of_ne_nil hdropne
    have hs : isOriginCell s = false := by
      have : s ∈ symbolCells (k := k) a first := by
        have : s ∈ (symbolCells (k := k) a first).drop (encWordWidth σ - 2) := by
          rw [hdrop]; simp
        exact List.mem_of_mem_drop this
      exact isOriginCell_of_mem_symbolCells a first this
    have hskip :=
      runFrom_toOrigin_skip_to_origin (tm := tm)
        (c := runFrom c (encWordWidth σ)) s
        (((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
          oldBits.reverse)
        leftOfOrigin ys hs hallxs hwrite.1 hwrite.2.1
        (hxs.trans (List.append_assoc _ _ _).symm)
        (by
          rw [hwrite.2.2.2, hdrop])
    obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hlo
    have hleave :=
      runFrom_toOrigin_leave_origin (tm := tm)
        (c := runFrom (runFrom c (encWordWidth σ))
          ((((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
            oldBits.reverse).length + 1))
        b L'
        (oldBits ++ symbolCells (k := k) a first)
        hskip.1 hskip.2.1
        (by rw [hskip.2.2.1])
        (by
          rw [hskip.2.2.2]
          -- origin :: (xs.reverse ++ s :: ys) = origin :: (oldBits ++ take ++ drop)
          -- xs = take.rev ++ oldBits.rev, xs.reverse = oldBits ++ take
          -- s::ys = drop
          have hx :
              (((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
                  oldBits.reverse).reverse ++ s :: ys =
                oldBits ++ symbolCells (k := k) a first := by
            simp [List.reverse_append, hdrop.symm,
              List.take_append_drop]
          exact congrArg
            (List.cons (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k))))
            hx)
    let t := encWordWidth σ +
        (((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
          oldBits.reverse).length + 1 + 1
    have hadd :
        runFrom c t =
          runFrom (runFrom (runFrom c (encWordWidth σ))
            ((((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
              oldBits.reverse).length + 1)) 1 := by
      have h1 :
          runFrom c (encWordWidth σ +
              (((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
                oldBits.reverse).length + 1) =
            runFrom (runFrom c (encWordWidth σ))
              ((((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
                oldBits.reverse).length + 1) := by
        have : encWordWidth σ +
            (((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
              oldBits.reverse).length + 1 =
            encWordWidth σ +
              ((((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
                oldBits.reverse).length + 1) := by
          ac_rfl
        rw [this]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c
          (encWordWidth σ)
          ((((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
            oldBits.reverse).length + 1)
      have h2 :
          runFrom c t =
            runFrom (runFrom c (encWordWidth σ +
                (((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
                  oldBits.reverse).length + 1)) 1 := by
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c
          (encWordWidth σ +
            (((symbolCells (k := k) a first).take (encWordWidth σ - 2)).reverse ++
              oldBits.reverse).length + 1) 1
      rw [h2, h1]
    refine ⟨t, ?_, ?_, ?_, b, L', rfl, ?_, ?_⟩
    · have htakelen :
          ((symbolCells (k := k) a first).take (encWordWidth σ - 2)).length ≤
            encWordWidth σ - 2 :=
        List.length_take_le _ _
      simp [t, List.length_append, List.length_reverse, length_symbolCells]
      omega
    · rw [hadd]; exact hleave.1
    · rw [hadd]; exact hleave.2.1
    · rw [hadd]; exact hleave.2.2.1
    · rw [hadd]; exact hleave.2.2.2
  else
    have hW1 : encWordWidth σ = 1 := by
      have : 0 < encWordWidth σ := encWordWidth_pos σ
      omega
    have hwrite :=
      runFrom_write_symbol_width_one (tm := tm) (c := c) a first
        (oldBits.getLast hold)
        (oldBits.dropLast.reverse ++
          EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
            leftOfOrigin)
        hW1 hnh hst hleft' hright
    have hs : isOriginCell (oldBits.getLast hold) = false := by
      have : (oldBits.getLast hold) ∈ oldBits.reverse := by simp [reverse_eq_getLast_cons_dropLast hold]
      have : (oldBits.getLast hold) ∈ oldBits := by simpa [List.mem_reverse] using this
      exact hallold _ this
    have hallxs :
        ∀ t ∈ oldBits.dropLast.reverse, isOriginCell t = false := by
      intro t ht
      have : t ∈ oldBits.dropLast := by simpa [List.mem_reverse] using ht
      exact hallold t (List.mem_of_mem_dropLast this)
    have hskip :=
      runFrom_toOrigin_skip_to_origin (tm := tm)
        (c := runFrom c (encWordWidth σ)) (oldBits.getLast hold)
        oldBits.dropLast.reverse leftOfOrigin
        (symbolCells (k := k) a first)
        hs hallxs hwrite.1 hwrite.2.1
        hwrite.2.2.1
        hwrite.2.2.2
    obtain ⟨b, L', rfl⟩ := List.exists_cons_of_ne_nil hlo
    have hleave :=
      runFrom_toOrigin_leave_origin (tm := tm)
        (c := runFrom (runFrom c (encWordWidth σ))
          (oldBits.dropLast.reverse.length + 1))
        b L' (oldBits ++ symbolCells (k := k) a first)
        hskip.1 hskip.2.1 (by rw [hskip.2.2.1])
        (by
          rw [hskip.2.2.2]
          have hx :
              oldBits.dropLast.reverse.reverse ++
                (oldBits.getLast hold) :: symbolCells (k := k) a first =
              oldBits ++ symbolCells (k := k) a first := by
            rw [List.reverse_reverse]
            -- dropLast ++ getLast :: cells = (dropLast ++ [getLast]) ++ cells
            rw [show (oldBits.getLast hold) :: symbolCells (k := k) a first =
                  [oldBits.getLast hold] ++ symbolCells (k := k) a first
                from rfl, ← List.append_assoc,
              List.dropLast_append_getLast (l := oldBits) hold]
          exact congrArg
            (List.cons (EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k))))
            hx)
    let t := encWordWidth σ + oldBits.dropLast.reverse.length + 1 + 1
    have hadd :
        runFrom c t =
          runFrom (runFrom (runFrom c (encWordWidth σ))
            (oldBits.dropLast.reverse.length + 1)) 1 := by
      have h1 :
          runFrom c (encWordWidth σ + oldBits.dropLast.reverse.length + 1) =
            runFrom (runFrom c (encWordWidth σ))
              (oldBits.dropLast.reverse.length + 1) := by
        have : encWordWidth σ + oldBits.dropLast.reverse.length + 1 =
            encWordWidth σ + (oldBits.dropLast.reverse.length + 1) := by
          ac_rfl
        rw [this]
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c
          (encWordWidth σ) (oldBits.dropLast.reverse.length + 1)
      have h2 :
          runFrom c t =
            runFrom (runFrom c
              (encWordWidth σ + oldBits.dropLast.reverse.length + 1)) 1 := by
        exact runFrom_add (M := encodeSimTM (σ := σ) tm) c
          (encWordWidth σ + oldBits.dropLast.reverse.length + 1) 1
      rw [h2, h1]
    refine ⟨t, ?_, ?_, ?_, b, L', rfl, ?_, ?_⟩
    · have hdl : oldBits.dropLast.length = oldBits.length - 1 :=
        List.length_dropLast
      have ht : t = 1 + (oldBits.length - 1) + 2 := by
        simp [t, hW1, List.length_reverse, hdl]
      have hpos : 0 < oldBits.length := List.length_pos_iff.mpr hold
      rw [ht]
      omega
    · rw [hadd]; exact hleave.1
    · rw [hadd]; exact hleave.2.1
    · rw [hadd]; exact hleave.2.2.1
    · rw [hadd]; exact hleave.2.2.2


omit [DecidableEq σ] in
theorem take_succ_eq_take_append (w : List σ) {j : ℕ} (a : σ) (xs : List σ)
    (hw : w.drop j = a :: xs) :
    w.take (j + 1) = w.take j ++ [a] := by
  have hj : j < w.length := by
    have : 0 < (w.drop j).length := by simp [hw]
    simpa using this
  have ha : w[j]'(hj) = a := by
    have hdrop := List.drop_eq_getElem_cons (l := w) hj
    rw [hw] at hdrop
    exact (List.cons.inj hdrop).1.symm
  rw [List.take_succ_eq_append_getElem hj, ha]

theorem shuttleRight_succ_of_pos (w : List σ) {j : ℕ} (a : σ) (xs : List σ)
    (hj : 0 < j) (hw : w.drop j = a :: xs) :
    shuttleRight (k := k) w (j + 1) =
      EncodeSimΓ.cell (σ := σ) (k := k) (some (originCell k)) ::
        (bitCells (σ := σ) (k := k) (encWord σ (w.take j)) ++
          symbolCells (k := k) a false) := by
  have hpos : 0 < j + 1 := Nat.succ_pos j
  have hprev : encWord σ (w.take j) ≠ [] :=
    encWord_take_ne_nil_of_le w hj (le_of_lt (by
      have : 0 < (w.drop j).length := by simp [hw]
      simpa using this))
  rw [shuttleRight_of_pos (k := k) w hpos, take_succ_eq_take_append w a xs hw,
    encWord_concat_singleton, bitCells_append_symbol]
  simp [hprev]

/-- One shuttle cycle from a parked mid-encoding at `j > 0` writes the
next official symbol and parks at `j + 1`. -/
theorem runFrom_parked_encode_next (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (j : ℕ) (a : σ) (xs : List σ)
    (c : Config (encodeSimTM (σ := σ) tm))
    (hj : 0 < j) (hw : w.drop j = a :: xs)
    (hpark : IsShuttleParked tm w j c) :
    ∃ t, IsShuttleParked tm w (j + 1) (runFrom c t) := by
  obtain ⟨t0, e, ht0, hnh, hst, hleft, hright⟩ :=
    runFrom_parked_to_write_ready (tm := tm) w j a xs c hj hw hpark
  have hjle : j ≤ w.length := hpark.2.1
  have hold :
      bitCells (σ := σ) (k := k) (encWord σ (w.take j)) ≠ [] :=
    bitCells_ne_nil (encWord_take_ne_nil_of_le w hj hjle)
  have hlo :
      (xs.map (EncodeSimΓ.orig (k := k))).reverse ++
          EncodeSimΓ.cell (σ := σ) (k := k) none ::
            List.replicate (j + e - 1 + 1)
              (EncodeSimΓ.cell (σ := σ) (k := k) none) ≠ [] := by
    cases xs with
    | nil => simp
    | cons _ _ => simp
  have hallold :
      ∀ t ∈ bitCells (σ := σ) (k := k) (encWord σ (w.take j)),
        isOriginCell t = false :=
    fun t ht => isOriginCell_of_mem_bitCells _ ht
  have hparkW :=
    runFrom_park_after_write_with_old (tm := tm) (c := runFrom c t0)
      a false
      (bitCells (σ := σ) (k := k) (encWord σ (w.take j)))
      ((xs.map (EncodeSimΓ.orig (k := k))).reverse ++
        EncodeSimΓ.cell (σ := σ) (k := k) none ::
          List.replicate (j + e - 1 + 1)
            (EncodeSimΓ.cell (σ := σ) (k := k) none))
      hold hlo hallold hnh hst hleft hright
  obtain ⟨t1, _, hnh1, hst1, b, L', hsplit, hleft1, hright1⟩ := hparkW
  let t := t0 + t1
  have hadd : runFrom c t = runFrom (runFrom c t0) t1 :=
    runFrom_add (M := encodeSimTM (σ := σ) tm) c t0 t1
  have hj1le : j + 1 ≤ w.length := by
    have : j < w.length := by
      have : 0 < (w.drop j).length := by simp [hw]
      simpa using this
    omega
  have hLw :
      (xs.map (EncodeSimΓ.orig (k := k))).reverse ++
          EncodeSimΓ.cell (σ := σ) (k := k) none ::
            List.replicate (j + e - 1 + 1)
              (EncodeSimΓ.cell (σ := σ) (k := k) none) =
        shuttleLeftRev (k := k) w (j + 1) ++
          List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    have hn : j + e - 1 + 1 = j + e := by
      have : 1 ≤ j + e := Nat.succ_le_of_lt (Nat.add_pos_left hj e)
      omega
    rw [shuttleLeftRev_succ (k := k) w j a xs hw, hn]
    have hrep :
        EncodeSimΓ.cell (σ := σ) (k := k) none ::
            List.replicate (j + e)
              (EncodeSimΓ.cell (σ := σ) (k := k) none) =
          List.replicate (j + 1 + e)
            (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
      have : j + 1 + e = (j + e) + 1 := by ac_rfl
      rw [this, List.replicate_succ]
    rw [hrep, List.replicate_add, List.append_assoc]
  refine ⟨t, Nat.add_pos_left hj 1, hj1le, ?_, ?_,
    e, b, L', ?_, ?_, ?_⟩
  · rw [hadd]; exact hnh1
  · rw [hadd]; exact hst1
  · exact hLw.symm.trans hsplit
  · rw [hadd]; exact hleft1
  · rw [hadd, hright1]
    exact congrArg (List.cons b)
      (shuttleRight_succ_of_pos (k := k) w a xs hj hw).symm


/-- One parked cycle with an explicit time bound. -/
theorem runFrom_parked_encode_next_le (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (j : ℕ) (a : σ) (xs : List σ)
    (c : Config (encodeSimTM (σ := σ) tm))
    (hj : 0 < j) (hw : w.drop j = a :: xs)
    (hpark : IsShuttleParked tm w j c) :
    ∃ t, t ≤ 2 * w.length + 2 * (j * encWordWidth σ) +
        2 * encWordWidth σ + 3 ∧
      IsShuttleParked tm w (j + 1) (runFrom c t) := by
  obtain ⟨t0, e, ht0, hnh, hst, hleft, hright⟩ :=
    runFrom_parked_to_write_ready (tm := tm) w j a xs c hj hw hpark
  have hjle : j ≤ w.length := hpark.2.1
  have hold :
      bitCells (σ := σ) (k := k) (encWord σ (w.take j)) ≠ [] :=
    bitCells_ne_nil (encWord_take_ne_nil_of_le w hj hjle)
  have hlo :
      (xs.map (EncodeSimΓ.orig (k := k))).reverse ++
          EncodeSimΓ.cell (σ := σ) (k := k) none ::
            List.replicate (j + e - 1 + 1)
              (EncodeSimΓ.cell (σ := σ) (k := k) none) ≠ [] := by
    cases xs with
    | nil => simp
    | cons _ _ => simp
  have hallold :
      ∀ t ∈ bitCells (σ := σ) (k := k) (encWord σ (w.take j)),
        isOriginCell t = false :=
    fun t ht => isOriginCell_of_mem_bitCells _ ht
  have hparkW :=
    runFrom_park_after_write_with_old (tm := tm) (c := runFrom c t0)
      a false
      (bitCells (σ := σ) (k := k) (encWord σ (w.take j)))
      ((xs.map (EncodeSimΓ.orig (k := k))).reverse ++
        EncodeSimΓ.cell (σ := σ) (k := k) none ::
          List.replicate (j + e - 1 + 1)
            (EncodeSimΓ.cell (σ := σ) (k := k) none))
      hold hlo hallold hnh hst hleft hright
  obtain ⟨t1, ht1, hnh1, hst1, b, L', hsplit, hleft1, hright1⟩ := hparkW
  let t := t0 + t1
  have hadd : runFrom c t = runFrom (runFrom c t0) t1 :=
    runFrom_add (M := encodeSimTM (σ := σ) tm) c t0 t1
  have hj1le : j + 1 ≤ w.length := by
    have : j < w.length := by
      have : 0 < (w.drop j).length := by simp [hw]
      simpa using this
    omega
  have holdlen :
      (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length =
        j * encWordWidth σ := by
    rw [length_bitCells, length_encWord]
    have : (w.take j).length = j := by
      simp [List.length_take, hjle]
    rw [this]
  have htle : t ≤ 2 * w.length + 2 * (j * encWordWidth σ) +
      2 * encWordWidth σ + 3 := by
    have hrem : (a :: xs).length + xs.length ≤ 2 * w.length := by
      have hdrop : (w.drop j).length = w.length - j :=
        List.length_drop (l := w) (i := j)
      have hlen : (a :: xs).length = w.length - j := by
        rw [← hw, hdrop]
      have hxs : xs.length = (a :: xs).length - 1 := by simp
      have hjle' : j ≤ w.length := hjle
      omega
    have ht0' : t0 = (a :: xs).length + xs.length + 3 +
        (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length := by
      -- ht0 : t0 = rem + 1 + 1 + (xs + 1 + old)
      rw [ht0]
      ac_rfl
    have ht01 : t0 + t1 ≤
        (a :: xs).length + xs.length + 3 +
          2 * (j * encWordWidth σ) + 2 * encWordWidth σ := by
      have : t0 + t1 ≤ t0 + (2 * encWordWidth σ +
          (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length) :=
        Nat.add_le_add_left ht1 t0
      have : t0 + t1 ≤
          (a :: xs).length + xs.length + 3 +
            (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length +
            2 * encWordWidth σ +
            (bitCells (σ := σ) (k := k) (encWord σ (w.take j))).length := by
        rw [ht0'] at this
        omega
      rw [holdlen] at this
      omega
    have ht_eq : t = t0 + t1 := rfl
    omega
  have hLw :
      (xs.map (EncodeSimΓ.orig (k := k))).reverse ++
          EncodeSimΓ.cell (σ := σ) (k := k) none ::
            List.replicate (j + e - 1 + 1)
              (EncodeSimΓ.cell (σ := σ) (k := k) none) =
        shuttleLeftRev (k := k) w (j + 1) ++
          List.replicate e (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
    have hn : j + e - 1 + 1 = j + e := by
      have : 1 ≤ j + e := Nat.succ_le_of_lt (Nat.add_pos_left hj e)
      omega
    rw [shuttleLeftRev_succ (k := k) w j a xs hw, hn]
    have hrep :
        EncodeSimΓ.cell (σ := σ) (k := k) none ::
            List.replicate (j + e)
              (EncodeSimΓ.cell (σ := σ) (k := k) none) =
          List.replicate (j + 1 + e)
            (EncodeSimΓ.cell (σ := σ) (k := k) none) := by
      have : j + 1 + e = (j + e) + 1 := by ac_rfl
      rw [this, List.replicate_succ]
    rw [hrep, List.replicate_add, List.append_assoc]
  refine ⟨t, htle, Nat.add_pos_left hj 1, hj1le, ?_, ?_,
    e, b, L', ?_, ?_, ?_⟩
  · rw [hadd]; exact hnh1
  · rw [hadd]; exact hst1
  · exact hLw.symm.trans hsplit
  · rw [hadd]; exact hleft1
  · rw [hadd, hright1]
    exact congrArg (List.cons b)
      (shuttleRight_succ_of_pos (k := k) w a xs hj hw).symm

/-- From mid-encoding at `j = 0`, the shuttle can park after any
positive number of official symbols, up to the full word length. -/
theorem runFrom_mid_zero_to_parked (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (c : Config (encodeSimTM (σ := σ) tm))
    (hmid : IsShuttleMid tm w 0 c) (j : ℕ)
    (hj : 0 < j) (hle : j ≤ w.length) :
    ∃ t, IsShuttleParked tm w j (runFrom c t) := by
  have hwne : w ≠ [] := by
    have : 0 < w.length := Nat.lt_of_lt_of_le hj hle
    exact List.length_pos_iff.mp this
  obtain ⟨a, xs, rfl⟩ := List.exists_cons_of_ne_nil hwne
  induction j with
  | zero =>
      cases hj
  | succ j ih =>
      if hj0 : j = 0 then
        subst hj0
        obtain ⟨t, _, hpark⟩ :=
          runFrom_mid_zero_encode_first (tm := tm) a xs c hmid
        exact ⟨t, hpark⟩
      else
        have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hjle : j ≤ (a :: xs).length := Nat.le_of_succ_le hle
        obtain ⟨t0, hpark0⟩ := ih hjpos hjle
        have hdropne : (a :: xs).drop j ≠ [] := by
          have : j < (a :: xs).length := Nat.lt_of_succ_le hle
          intro hnil
          have := (List.drop_eq_nil_iff.mp hnil)
          omega
        obtain ⟨b, ys, hw⟩ := List.exists_cons_of_ne_nil hdropne
        obtain ⟨t1, hpark1⟩ :=
          runFrom_parked_encode_next (tm := tm) (a :: xs) j b ys
            (runFrom c t0) hjpos hw hpark0
        refine ⟨t0 + t1, ?_⟩
        rw [runFrom_add (M := encodeSimTM (σ := σ) tm) c t0 t1]
        exact hpark1

/-- From mid-encoding at `j = 0` of a nonempty word, the shuttle
encodes every official symbol and parks at `j = w.length`. -/
theorem runFrom_mid_zero_encode_all (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (c : Config (encodeSimTM (σ := σ) tm))
    (hw : w ≠ []) (hmid : IsShuttleMid tm w 0 c) :
    ∃ t, IsShuttleParked tm w w.length (runFrom c t) :=
  runFrom_mid_zero_to_parked (tm := tm) w c hmid w.length
    (List.length_pos_iff.mpr hw) (le_rfl)


/-- Uniform per-cycle shuttle bound used to total the parked induction. -/
def shuttleCycleBound (n W : ℕ) : ℕ :=
  2 * n + 2 * (n * W) + 2 * W + 5

theorem le_shuttleCycleBound (n j W : ℕ) (hj : j ≤ n) :
    2 * n + 2 * (j * W) + 2 * W + 5 ≤ shuttleCycleBound n W := by
  simp [shuttleCycleBound]
  have : j * W ≤ n * W := Nat.mul_le_mul_right W hj
  omega

/-- From mid-encoding at `j = 0`, the shuttle parks at `j` in time
linear in `j` times the per-cycle bound. -/
theorem runFrom_mid_zero_to_parked_le (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (c : Config (encodeSimTM (σ := σ) tm))
    (hmid : IsShuttleMid tm w 0 c) (j : ℕ)
    (hj : 0 < j) (hle : j ≤ w.length) :
    ∃ t, t ≤ j * shuttleCycleBound w.length (encWordWidth σ) ∧
      IsShuttleParked tm w j (runFrom c t) := by
  have hwne : w ≠ [] := by
    have : 0 < w.length := Nat.lt_of_lt_of_le hj hle
    exact List.length_pos_iff.mp this
  obtain ⟨a, xs, rfl⟩ := List.exists_cons_of_ne_nil hwne
  induction j with
  | zero =>
      cases hj
  | succ j ih =>
      if hj0 : j = 0 then
        subst hj0
        obtain ⟨t, ht, hpark⟩ :=
          runFrom_mid_zero_encode_first (tm := tm) a xs c hmid
        refine ⟨t, ht.trans ?_, hpark⟩
        change 2 * (a :: xs).length + 2 * encWordWidth σ + 5 ≤
          (0 + 1) * shuttleCycleBound (a :: xs).length (encWordWidth σ)
        have hmul : (0 + 1) *
            shuttleCycleBound (a :: xs).length (encWordWidth σ) =
          shuttleCycleBound (a :: xs).length (encWordWidth σ) := by
          simp
        rw [hmul]
        change _ ≤ 2 * (a :: xs).length +
          2 * ((a :: xs).length * encWordWidth σ) +
          2 * encWordWidth σ + 5
        omega
      else
        have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hjle : j ≤ (a :: xs).length := Nat.le_of_succ_le hle
        obtain ⟨t0, ht0, hpark0⟩ := ih hjpos hjle
        have hdropne : (a :: xs).drop j ≠ [] := by
          have : j < (a :: xs).length := Nat.lt_of_succ_le hle
          intro hnil
          have := (List.drop_eq_nil_iff.mp hnil)
          omega
        obtain ⟨b, ys, hw⟩ := List.exists_cons_of_ne_nil hdropne
        obtain ⟨t1, ht1, hpark1⟩ :=
          runFrom_parked_encode_next_le (tm := tm) (a :: xs) j b ys
            (runFrom c t0) hjpos hw hpark0
        refine ⟨t0 + t1, ?_, ?_⟩
        · have ht1' : t1 ≤
              shuttleCycleBound (a :: xs).length (encWordWidth σ) := by
            have hpad : 2 * (a :: xs).length + 2 * (j * encWordWidth σ) +
                2 * encWordWidth σ + 3 ≤
              2 * (a :: xs).length + 2 * (j * encWordWidth σ) +
                2 * encWordWidth σ + 5 := by omega
            exact ht1.trans (hpad.trans (le_shuttleCycleBound
              (a :: xs).length j (encWordWidth σ) hjle))
          have hadd : t0 + t1 ≤
              j * shuttleCycleBound (a :: xs).length (encWordWidth σ) +
                shuttleCycleBound (a :: xs).length (encWordWidth σ) :=
            Nat.add_le_add ht0 ht1'
          have hsucc : j * shuttleCycleBound (a :: xs).length (encWordWidth σ) +
              shuttleCycleBound (a :: xs).length (encWordWidth σ) =
            (j + 1) * shuttleCycleBound (a :: xs).length (encWordWidth σ) := by
            rw [Nat.add_mul, Nat.one_mul]
          have hgoal : (j + 1) *
              shuttleCycleBound (a :: xs).length (encWordWidth σ) =
            Nat.succ j *
              shuttleCycleBound (a :: xs).length (encWordWidth σ) := by
            rw [Nat.succ_eq_add_one]
          exact hadd.trans (by rw [hsucc, hgoal])
        · rw [runFrom_add (M := encodeSimTM (σ := σ) tm) c t0 t1]
          exact hpark1

/-- Bounded form of `runFrom_mid_zero_encode_all`. -/
theorem runFrom_mid_zero_encode_all_le (tm : Turing.MultiTapeTM k Bool S)
    (w : List σ) (c : Config (encodeSimTM (σ := σ) tm))
    (hw : w ≠ []) (hmid : IsShuttleMid tm w 0 c) :
    ∃ t, t ≤ w.length * shuttleCycleBound w.length (encWordWidth σ) ∧
      IsShuttleParked tm w w.length (runFrom c t) :=
  runFrom_mid_zero_to_parked_le (tm := tm) w c hmid w.length
    (List.length_pos_iff.mpr hw) (le_rfl)

end Env
