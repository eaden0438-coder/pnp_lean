import Audit.PolNAE
/-! (task-level, per concrete datum): the second-compression amount A handed over at a concrete datum is a
  parameter. Rules 1.1–1.3 count it (one step per retained cell, within n^k+k); the rules alone do not fix A.
  With A f = 2^n (the number of assignments of n bits) the concrete threshold `taskThreshold k` follows; with
  A = the rule-1.1 reading (n cells) no threshold exists (`no_reading_threshold`). Not in the default build. -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL Filter

namespace PCNPStep2
section DatumTaskCount

-- `exists_poly_lt_two_pow` moved to Audit/RulesM.

/-- the concrete threshold determined by k alone: the least N from which n^k + k < 2^n. -/
noncomputable def taskThreshold (k : ℕ) : ℕ := by
  classical exact Nat.find (exists_poly_lt_two_pow k)

theorem past_taskThreshold {k n : ℕ} (h : taskThreshold k ≤ n) : n ^ k + k < 2 ^ n := by
  classical exact Nat.find_spec (exists_poly_lt_two_pow k) n h

theorem taskThreshold_least {k N : ℕ} (h : N < taskThreshold k) : ∃ n, N ≤ n ∧ 2 ^ n ≤ n ^ k + k := by
  classical
  have := Nat.find_min (exists_poly_lt_two_pow k) h
  push_neg at this; exact this

/-- the number of assignments of n bits is 2^n (official `Fintype.card`). -/
theorem assignments_card (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- per concrete datum: this step's own count plus one step per retained cell of the handed-over amount A f
  (rule 1.2: the fitting is a computation; rule 1.1: one step per cell). -/
noncomputable def fitCountD (Γ : LangS) (A c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) : ℕ :=
  c f + (retainedCells Γ (A f)).card

/-- rule 1.3 at the concrete datum f. -/
def FitAt (Γ : LangS) (xa kb A c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) : Prop := fitCountD Γ A c f ≤ stepU xa kb f

theorem fitCountD_notFolds {Γ : LangS} (hΓ : ¬ FoldsLoss Γ) (A c) (f) : fitCountD Γ A c f = c f + A f := by
  unfold fitCountD; rw [roundMap_copy hΓ]

theorem fitCountD_folds {Γ : LangS} (hΓ : FoldsLoss Γ) (A c) (f) : fitCountD Γ A c f = c f := by
  unfold fitCountD; rw [retainedCells_folds hΓ]; simp

/-- at a concrete datum whose n is past the concrete threshold of its fixed k, with the amount 2^n handed over in
  an environment that folds nothing back, the target's required second-compression count is not within n^k+k. -/
theorem datum_past_threshold {Γ : LangS} (hΓ : ¬ FoldsLoss Γ) (xa kb c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ)
    (h : taskThreshold (kb f) ≤ inputLen (xa f)) :
    ¬ FitAt Γ xa kb (fun g => 2 ^ inputLen (xa g)) c f := by
  unfold FitAt stepU polyBound; rw [fitCountD_notFolds hΓ]
  have := past_taskThreshold h; omega

/-- the same environment at a concrete datum: fitting holds iff c f + 2^n ≤ n^k + k (e.g. n = 1, k = 1, c f = 0). -/
theorem datum_fit_iff {Γ : LangS} (hΓ : ¬ FoldsLoss Γ) (xa kb c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) :
    FitAt Γ xa kb (fun g => 2 ^ inputLen (xa g)) c f ↔ c f + 2 ^ inputLen (xa f) ≤ inputLen (xa f) ^ kb f + kb f := by
  unfold FitAt stepU polyBound; rw [fitCountD_notFolds hΓ]

/-- in an environment that folds back the handed-over amount is absorbed: fitting is only this step's own count. -/
theorem datum_folds {Γ : LangS} (hΓ : FoldsLoss Γ) (xa kb A c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) :
    FitAt Γ xa kb A c f ↔ c f ≤ stepU xa kb f := by
  unfold FitAt; rw [fitCountD_folds hΓ]

/-- small n: at n = 1, k = 1 the count with the amount 2^n is within n^k+k when this step uses no own steps. -/
theorem small_datum_fits {xa kb c : (ℕ → ℕ) → ℕ} (f : ℕ → ℕ) (hn : inputLen (xa f) = 1) (hk : kb f = 1)
    (hc : c f = 0) : FitAt envOfSat xa kb (fun g => 2 ^ inputLen (xa g)) c f := by
  rw [datum_fit_iff envOfSat_notFolds, hn, hk, hc]; norm_num

/-- 2-SAT's sentence environment folds back: the handed-over amount is absorbed at every datum. -/
theorem twoSat_datum_folds (xa kb A c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) :
    FitAt envOf2Sat xa kb A c f ↔ c f ≤ stepU xa kb f := datum_folds envOf2Sat_folds xa kb A c f

/-! ### the fold-back construction belongs to the environment, not to a shortcut
  A round of a shortcut or of a delivery is an operation g on readings. The environment supplies g exactly when g
  is uniformly sound for envOfSat (`UniformlySound`, literally `ClosedS`). Nothing below quantifies over machines. -/

/-- a round that settles a reading outright or combines several readings (a fold-back construction). -/
def FoldBackRound {m : ℕ} (g : (Fin m → Bool) → Bool) : Prop :=
  (∃ b, g = fun _ => b) ∨ ¬ ∃ (i : Fin m) (h : Bool → Bool), g = fun t => h (t i)

/-- in envOfSat no environment-supplied round of any arity is a fold-back construction (from Pol = projections,
  `envOfSat_only` ← `pol_threeSAT_proj`; this is `envOfSat_notFolds` read round by round). -/
theorem envOfSat_no_foldBack_round {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : UniformlySound envOfSat g) :
    ¬ FoldBackRound g := fun hf => envOfSat_notFolds ⟨m, g, hg, hf⟩

/-- equivalently: a round carrying its own fold-back construction is not supplied by envOfSat's structure, i.e. it
  uses an operation beyond the projections and is no longer inside 3-SAT's environment. -/
theorem foldBack_round_outside {m : ℕ} (g : (Fin m → Bool) → Bool) (hf : FoldBackRound g) :
    ¬ UniformlySound envOfSat g := fun hg => envOfSat_no_foldBack_round g hg hf

/-- with `delivery_dichotomy`: every round is either supplied by envOfSat, and then it reads one coordinate
  unchanged and folds nothing back, or it is not supplied by envOfSat. -/
theorem envOfSat_round_dichotomy {m : ℕ} (g : (Fin m → Bool) → Bool) :
    (UniformlySound envOfSat g ∧ (∃ i : Fin m, g = fun t => t i) ∧ ¬ FoldBackRound g) ∨
      ¬ UniformlySound envOfSat g := by
  rcases delivery_dichotomy envOfSat g with hg | hg
  · exact Or.inl ⟨hg, envOfSat_only m g hg, envOfSat_no_foldBack_round g hg⟩
  · exact Or.inr hg

/-- cell by cell: no cell of any reading is folded back in envOfSat. -/
theorem envOfSat_no_cell_foldBack (n : ℕ) (j : Fin n) : ¬ CellFoldedBack envOfSat n j :=
  fun h => envOfSat_notFolds ((cellFoldedBack_iff j).1 h)

end DatumTaskCount
end PCNPStep2
