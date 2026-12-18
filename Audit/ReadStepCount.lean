import Audit.FoldDerived
/-! Earlier: loss (overhead) is defined from the target, the 1-bit computation the target
  requires, present in every environment and not zero.

  Same derivations as FoldDerived (`done`, `read`, `fold`; a fold's part must itself be derived as part of the original
  task), with one change: the `read` step no longer counts (m+1) cells per candidate (the count is not used
  anywhere here). It counts only the target's required 1-bit computation of each candidate read, as a step count on
  the official model:
  * the target's 1-bit result of candidate t is `verdict x t`, cslib's code of it is one cell (`verdictCells`,
    `verdictCells_eq_one`), so the required computation is never zero;
  * the step count is `fitSteps` on the official Env machines (the least t_M(w) over machines whose run has those
    cells); every counted step is kept, no step is omitted: every official machine whose run has those cells takes at
    least that many steps (`readSteps_le_tM`, from `cells_le_tM`), and the least is exactly one step per candidate
    (`readStepsG_eq`, from `fitSteps_eq`). A size only: it says nothing about what any machine writes or how.
  Then, with folds adding nothing (`foldDerivedG_iff_readDerivedG`, by induction), in 3-SAT the original task
  (`keptCands_envOfSat`: all 2^m candidates) needs 2^m ≤ n^k+k at every datum (`foldDerivedG_envOfSat_le`); as the
  number of distinct variables m grows (n at most polynomial in m) no k fixed once meets it
  (`ownKFitG_none_of_growing`), and both ends stay out of reach with only hCon (`chainG`). Controls: bounded input
  length, 2-SAT and the Schaefer classes are met; ⊤ is derivable.
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section ReadStepCount

/-- the target's required 1-bit computations of the candidates in R at datum x, as a step count on the official model
  (rule 1.1: every step counted). -/
noncomputable def readStepsG (x : ℕ) (R : Finset (Fin (varCount x) → Bool)) : ℕ∞ :=
  fitSteps Bool (envInput x) (∑ t ∈ R, verdictCells x t)

/-- the target's required computation of one candidate is not zero: at least one step on the official model. -/
theorem verdictStep_pos (x : ℕ) (t : Fin (varCount x) → Bool) :
    (1 : ℕ∞) ≤ fitSteps Bool (envInput x) (verdictCells x t) := by
  rw [fitSteps_eq, verdictCells_eq_one]; simp

/-- no step may be omitted: every official Env machine whose run on the datum's input has the cells of the required
  1-bit results of R takes at least |R| steps (`cells_le_tM`). -/
theorem readSteps_le_tM (x : ℕ) (R : Finset (Fin (varCount x) → Bool)) (M : Env.TuringMachine Bool)
    (h : ∃ n, tapeLen (Env.init M (envInput x)) + ∑ t ∈ R, verdictCells x t ≤ tapeLen (Env.run M (envInput x) n)) :
    (R.card : ℕ∞) ≤ Env.tM M (envInput x) := by
  have := cells_le_tM M (envInput x) _ h
  simpa [verdictCells_eq_one] using this

/-- the least such step count is exactly one step per candidate. -/
theorem readStepsG_eq (x : ℕ) (R : Finset (Fin (varCount x) → Bool)) : readStepsG x R = R.card := by
  simp [readStepsG, fitSteps_eq, verdictCells_eq_one]

theorem readCostG_iff (x : ℕ) (R : Finset (Fin (varCount x) → Bool)) (c d : ℕ) :
    readStepsG x R + (c : ℕ∞) ≤ (d : ℕ∞) ↔ R.card + c ≤ d := by
  rw [readStepsG_eq]; norm_cast

/-- derivation of the task G under the rules within the budget b, with folds; the read step counts the target's
  required 1-bit computations (`readStepsG`). -/
inductive FoldDerivedG (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : ((ℕ → ℕ) → ℕ) → TaskF xa → Prop
  | done {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} : (∀ f, G f = ∅) → FoldDerivedG Γ xa b G
  | read {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (R0 : ∀ f, Finset (Fin (varCount (xa f)) → Bool))
      (b' : (ℕ → ℕ) → ℕ) :
      (∀ f, readStepsG (xa f) (R0 f) + (b' f : ℕ∞) ≤ (b f : ℕ∞)) →
      FoldDerivedG Γ xa b' (fun f => G f \ envClosure Γ (↑(R0 f) : Set (Fin (varCount (xa f)) → Bool))) →
      FoldDerivedG Γ xa b G
  | fold {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (C : TaskF xa) (b1 b2 : (ℕ → ℕ) → ℕ) :
      (∀ f, b1 f + b2 f ≤ b f) →
      FoldDerivedG Γ xa b1 (fun f => G f ∩ C f) → FoldDerivedG Γ xa b2 (fun f => G f \ C f) →
      FoldDerivedG Γ xa b G

/-- the same derivations without the fold step. -/
inductive ReadDerivedG (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : ((ℕ → ℕ) → ℕ) → TaskF xa → Prop
  | done {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} : (∀ f, G f = ∅) → ReadDerivedG Γ xa b G
  | read {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (R0 : ∀ f, Finset (Fin (varCount (xa f)) → Bool))
      (b' : (ℕ → ℕ) → ℕ) :
      (∀ f, readStepsG (xa f) (R0 f) + (b' f : ℕ∞) ≤ (b f : ℕ∞)) →
      ReadDerivedG Γ xa b' (fun f => G f \ envClosure Γ (↑(R0 f) : Set (Fin (varCount (xa f)) → Bool))) →
      ReadDerivedG Γ xa b G

theorem readDerivedG_mono {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}
    (h : ReadDerivedG Γ xa b G) :
    ∀ {b2 : (ℕ → ℕ) → ℕ} {G2 : TaskF xa}, (∀ f, b f ≤ b2 f) → (∀ f, G2 f ⊆ G f) → ReadDerivedG Γ xa b2 G2 := by
  induction h with
  | done hG =>
    intro b2 G2 _ hsub
    exact ReadDerivedG.done fun f => Set.subset_empty_iff.1 (by simpa [hG f] using hsub f)
  | read R0 b' hcost _ ih =>
    intro b2 G2 hb hsub
    refine ReadDerivedG.read R0 b' (fun f => ?_)
      (ih (fun _ => le_rfl) (fun f => Set.diff_subset_diff_left (hsub f)))
    have := (readCostG_iff _ _ _ _).1 (hcost f); have := hb f
    exact (readCostG_iff _ _ _ _).2 (by omega)

theorem readDerivedG_union {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b1 b2 : (ℕ → ℕ) → ℕ} {H1 H2 : TaskF xa}
    (h1 : ReadDerivedG Γ xa b1 H1) (h2 : ReadDerivedG Γ xa b2 H2) :
    ReadDerivedG Γ xa (fun f => b1 f + b2 f) (fun f => H1 f ∪ H2 f) := by
  induction h1 with
  | done hG => exact readDerivedG_mono h2 (fun f => by omega) (fun f => by simp [hG f])
  | read R0 b' hcost _ ih =>
    refine ReadDerivedG.read R0 (fun f => b' f + b2 f) (fun f => ?_) ?_
    · have := (readCostG_iff _ _ _ _).1 (hcost f)
      exact (readCostG_iff _ _ _ _).2 (by omega)
    · exact readDerivedG_mono ih (fun _ => le_rfl) (fun f t ht => by
        obtain ⟨ht, hn⟩ := ht
        rcases ht with h | h
        · exact Or.inl ⟨h, hn⟩
        · exact Or.inr h)

/-- The loop as a theorem, with the count: a fold, however it is chosen,
  whose folded part must itself be derived as part of the original task, adds nothing beyond deriving the task. -/
theorem readDerivedG_of_foldDerivedG {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}
    (h : FoldDerivedG Γ xa b G) : ReadDerivedG Γ xa b G := by
  induction h with
  | done hG => exact ReadDerivedG.done hG
  | read R0 b' hcost _ ih => exact ReadDerivedG.read R0 b' hcost ih
  | fold C b1 b2 hb _ _ ih1 ih2 =>
    refine readDerivedG_mono (readDerivedG_union ih1 ih2) (fun f => hb f) (fun f t ht => ?_)
    by_cases hc : t ∈ C f
    · exact Or.inl ⟨ht, hc⟩
    · exact Or.inr ⟨ht, hc⟩

theorem foldDerivedG_of_readDerivedG {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}
    (h : ReadDerivedG Γ xa b G) : FoldDerivedG Γ xa b G := by
  induction h with
  | done hG => exact FoldDerivedG.done hG
  | read R0 b' hcost _ ih => exact FoldDerivedG.read R0 b' hcost ih

theorem foldDerivedG_iff_readDerivedG {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} :
    FoldDerivedG Γ xa b G ↔ ReadDerivedG Γ xa b G :=
  ⟨readDerivedG_of_foldDerivedG, foldDerivedG_of_readDerivedG⟩

/-- in 3-SAT's environment a derivation of G within b has |G| ≤ b at every datum. -/
theorem readDerivedG_envOfSat_bound {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}
    (h : ReadDerivedG envOfSat xa b G) : ∀ f, (G f).ncard ≤ b f := by
  induction h with
  | done hG => intro f; simp [hG f]
  | @read b G R0 b' hcost _ ih =>
    intro f
    have hsub : G f ⊆ (G f \ envClosure envOfSat (↑(R0 f) : Set (Fin (varCount (xa f)) → Bool))) ∪
        ↑(R0 f) := fun t ht => by
      by_cases h : t ∈ (↑(R0 f) : Set (Fin (varCount (xa f)) → Bool))
      · exact Or.inr h
      · exact Or.inl ⟨ht, by rw [envClosure_envOfSat]; exact h⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_union_le
      (G f \ envClosure envOfSat (↑(R0 f) : Set (Fin (varCount (xa f)) → Bool))) (↑(R0 f))
    rw [Set.ncard_coe_finset] at h2
    have h3 := ih f
    beta_reduce at h3
    have h4 := (readCostG_iff _ _ _ _).1 (hcost f)
    omega

/-- the rule with folds and the count: for a k fixed once, the original task (`keptCands`) is derived within
  n^k+k. -/
def OwnKFitG (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ k : ℕ, FoldDerivedG Γ xa (fun f => polyBound (xa f) k)
    (fun f => (↑(keptCands Γ (varCount (xa f))) : Set (Fin (varCount (xa f)) → Bool)))

theorem foldDerivedG_envOfSat_le {xa : (ℕ → ℕ) → ℕ} (k : ℕ)
    (h : FoldDerivedG envOfSat xa (fun f => polyBound (xa f) k)
      (fun f => (↑(keptCands envOfSat (varCount (xa f))) : Set (Fin (varCount (xa f)) → Bool)))) (f : ℕ → ℕ) :
    2 ^ varCount (xa f) ≤ polyBound (xa f) k := by
  have := readDerivedG_envOfSat_bound (readDerivedG_of_foldDerivedG h) f
  simpa [keptCands_envOfSat, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using this

/-- Computation completed, derived: in 3-SAT the rule holds exactly when 2^m is within n^k+k at every datum. -/
theorem ownKFitG_envOfSat_iff (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitG envOfSat xa ↔ ∃ k, ∀ f, 2 ^ varCount (xa f) ≤ polyBound (xa f) k := by
  constructor
  · rintro ⟨k, h⟩; exact ⟨k, foldDerivedG_envOfSat_le k h⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, FoldDerivedG.read (fun f => Finset.univ) (fun _ => 0) (fun f => ?_) (FoldDerivedG.done fun f => ?_)⟩
    · refine (readCostG_iff _ _ _ _).2 ?_
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact hk f
    · simp [keptCands_envOfSat, envClosure_envOfSat]

/-- arithmetic (my restatement, independent of LossCount): as m grows with n at most polynomial in m, 2^m passes
  n^k+k at some datum, for every k. -/
theorem datum_past_count_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ) :
    ∃ f, polyBound (xa f) k < 2 ^ varCount (xa f) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨N0, hN0⟩ := exists_poly_lt_two_pow ((d + 1) * k + 2)
  obtain ⟨f, hM, hn⟩ := hd (N0 + 1)
  refine ⟨f, ?_⟩
  set m := varCount (xa f)
  set E := (d + 1) * k
  have hm2 : 2 ≤ m + 1 := by omega
  have h1 : inputLen (xa f) ^ k ≤ (m + 1) ^ E := by
    calc inputLen (xa f) ^ k ≤ ((m + 1) ^ d) ^ k := Nat.pow_le_pow_left hn k
      _ = (m + 1) ^ (d * k) := by rw [← pow_mul]
      _ ≤ (m + 1) ^ E := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  have h3 := hN0 (m + 1) (by omega)
  have e1 : (m + 1) ^ (E + 2) = (m + 1) ^ E * ((m + 1) * (m + 1)) := by ring
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [e1, e2] at h3
  have h4 : (m + 1) ^ E * 4 ≤ (m + 1) ^ E * ((m + 1) * (m + 1)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hkE : k ≤ E := Nat.le_mul_of_pos_left k (by omega)
  have h5 : k < (m + 1) ^ E := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact lt_of_lt_of_le this (le_trans (Nat.pow_le_pow_right (by norm_num) hkE) (Nat.pow_le_pow_left hm2 E))
  unfold polyBound
  omega

/-- As the number of distinct variables m grows (n at most polynomial
  in m), no k fixed once meets the rule. -/
theorem ownKFitG_none_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) :
    ¬ OwnKFitG envOfSat xa := by
  rintro ⟨k, hk⟩
  obtain ⟨f, hf⟩ := datum_past_count_of_growing h k
  have := foldDerivedG_envOfSat_le k hk f
  omega

/-! ### controls -/

theorem ownKFitG_envOfSat_of_bounded {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N) :
    OwnKFitG envOfSat xa := by
  obtain ⟨N, hN⟩ := h
  refine (ownKFitG_envOfSat_iff xa).2 ⟨2 ^ N, fun f => ?_⟩
  have hm : varCount (xa f) ≤ N := le_trans (varCount_le_inputLen _) (hN f)
  have h1 : 2 ^ varCount (xa f) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hm
  unfold polyBound; omega

/-- environments that keep at most m + 2 candidates (2-SAT and the Schaefer classes): the rule is met with k = 2. -/
theorem ownKFitG_of_bound {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitG Γ xa := by
  refine ⟨2, FoldDerivedG.read (fun f => keptCands Γ (varCount (xa f))) (fun _ => 0) (fun f => ?_)
    (FoldDerivedG.done fun f => Set.diff_eq_empty.2 (subset_envClosure _ _))⟩
  refine (readCostG_iff _ _ _ _).2 ?_
  have h1 := hΓ (varCount (xa f))
  have h2 := varCount_le_inputLen (xa f)
  have h3 : inputLen (xa f) ≤ inputLen (xa f) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold polyBound; omega

/-! ### the two ends -/

def ClayStepsRuleG (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          OwnKFitG Γ (exsData &m (Rew.bShift (w 1)) τ).1) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → OwnKFitG Γ (targetData (w 0)).1)

def ClayDerivesRuleG (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRuleG envOfSat q.val

/-- Both ends stay out of reach under the rules with folds and the
   count; only hCon. -/
theorem chainG (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesRuleG σ_SAT ∧ ¬ ClayDerivesRuleG (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact ownKFitG_none_of_growing (exsData_growing m _ τ) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact ownKFitG_none_of_growing (targetData_growing (w 0)) (hT Δ w x d hd)

theorem verumG : ClayDerivesRuleG ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

end ReadStepCount
end PCNPStep2
