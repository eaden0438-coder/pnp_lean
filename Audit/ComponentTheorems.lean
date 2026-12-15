import Audit.SettlingSetMinimum
import Audit.ReadingOne
/-! No existing definition is changed and no new definition is introduced;
  every item below is a theorem about objects already in `Audit/RulesM.lean` and the files it builds on.
  (A) the structure layer: 3-SAT's environment has only projections and every candidate is the only solution of an
      instance, so every candidate of {0,1}^m remains and the target's count is (m+1)·2^m (also on cslib CNF data).
  (B) the count and the requirement do not depend on any machine: the count at a datum depends only on m; the window
      requirement of either ∃-step is one and the same proposition of Γ alone, whatever the step's k-term, t-term and
      machine-code term are; it is not met whether or not a given machine decides SAT within its own n^k+k.
  (C) every round is the same fit: round i's count equals round 0's count, so the window requirement at round i is
      `OwnKFit` itself; as the number of distinct variables m grows (n at most polynomial in m) no round fits, the
      second compression enters every round with the same nonempty loss (no last round), and both ends are blocked
      through the rounds (`chainM_rounds`, `chainM_loop`; `chainM` is untouched).
  (D) the clauses of `ClayStepsRuleM` on official objects: PA proof steps (cut-free LK), the official Env machine's
      step count, the Cook input length, n^k+k, cslib CNF satisfiability and Clay's statement.
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section ComponentTheorems

/-! ### (A) the structure layer -/

/-- In any environment whose operations are only projections and in
  which every candidate is the only solution of some instance, the target's count at every datum is (m+1)·2^m. -/
theorem count_of_structure {Γ : LangS} (hO : OnlyProjectionsS Γ) (hP : PointsSolvable Γ) (x : ℕ) :
    firstSteps Γ x = (varCount x + 1) * 2 ^ varCount x :=
  firstSteps_of_univ (keptCands_of_points hO hP) x

/-- the count on official cslib CNF data: the datum of a cslib CNF φ has count (m+1)·2^m with m = φ's distinct
  variables. -/
theorem count_cslib (φ : CNF ℕ) :
    firstSteps envOfSat (encode (encCNF φ)) = (varC φ + 1) * 2 ^ varC φ := by
  rw [firstSteps_envOfSat, varCount_encCNF]

/-- The structure layer collected: σ_SAT's environment has only
  projections, none of its operations merges candidates, every candidate is an instance's only solution; hence every
  candidate remains at every m, the least settling size is 2^m, and the count is (m+1)·2^m at every datum. -/
theorem structure_layer :
    OnlyProjectionsS envOfSat ∧ ¬ SpaceMerges envOfSat ∧ PointsSolvable envOfSat ∧
      (∀ m, keptCands envOfSat m = Finset.univ) ∧ (∀ m, settleCard envOfSat m = 2 ^ m) ∧
      (∀ x, firstSteps envOfSat x = (varCount x + 1) * 2 ^ varCount x) ∧
      (∀ φ : CNF ℕ, firstSteps envOfSat (encode (encCNF φ)) = (varC φ + 1) * 2 ^ varC φ) :=
  ⟨envOfSat_only, envOfSat_no_merge, envOfSat_points, keptCands_envOfSat, settleCard_envOfSat,
    firstSteps_envOfSat, count_cslib⟩

/-- the count follows the structure, not a uniform recipe: 2-SAT's environment has a merging operation, keeps at most
  m + 2 candidates, and its window requirement is met at one k for every family of data. -/
theorem structure_contrast_2sat :
    SpaceMerges envOf2Sat ∧ (∀ m, (keptCands envOf2Sat m).card ≤ m + 2) ∧
      ∀ xa : (ℕ → ℕ) → ℕ, OwnKFit envOf2Sat xa :=
  ⟨envOf2Sat_merge, envOf2Sat_kept, ownKFit_of_bound envOf2Sat_kept⟩

/-! ### (B) the count and the requirement do not depend on any machine -/

/-- in every environment the count at a datum depends only on the datum's m (two data with the same number of
  distinct variables have the same count). -/
theorem count_depends_on_m_only (Γ : LangS) {x y : ℕ} (h : varCount x = varCount y) :
    firstSteps Γ x = firstSteps Γ y := by
  rw [firstSteps_settle, firstSteps_settle, h]

/-- the environment, and so the count, depends only on the target's predicate: any formula with σ_SAT's predicate
  gives the same environment and the count (m+1)·2^m. -/
theorem count_from_predicate_only {ρ : ArithmeticSemisentence 1}
    (h : ∀ x : ℕ, ρ.Evalb ![x] ↔ satFormula.Evalb ![x]) (x : ℕ) :
    firstSteps (envOfFormula ρ) x = (varCount x + 1) * 2 ^ varCount x := by
  rw [envOfFormula_congr h]; exact firstSteps_envOfSat x

/-- the window requirement of both ∃-steps is one proposition of Γ alone: some k fixed once puts the count at every
  datum within n^k+k. -/
theorem req_one_proposition (Γ : LangS) (m : ℕ) (b : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ)
    (k0 : SyntacticTerm ℒₒᵣ) :
    (OwnKFit Γ (exsData &m b τ).1 ↔ ∃ k, ∀ x, firstSteps Γ x ≤ polyBound x k) ∧
      (OwnKFit Γ (targetData k0).1 ↔ ∃ k, ∀ x, firstSteps Γ x ≤ polyBound x k) :=
  ⟨ownKFit_onto_iff Γ (exsData_onto m b τ), ownKFit_onto_iff Γ (targetData_onto k0)⟩

/-- the requirement is the same for every term of the step (its variable, k-term and t-term) and the same at both
  ends. -/
theorem req_same_for_every_step_term (Γ : LangS) (m m' : ℕ) (b b' : SyntacticSemiterm ℒₒᵣ 1)
    (τ τ' : SyntacticTerm ℒₒᵣ) (k0 k0' : SyntacticTerm ℒₒᵣ) :
    (OwnKFit Γ (exsData &m b τ).1 ↔ OwnKFit Γ (exsData &m' b' τ').1) ∧
      (OwnKFit Γ (targetData k0).1 ↔ OwnKFit Γ (targetData k0').1) ∧
      (OwnKFit Γ (exsData &m b τ).1 ↔ OwnKFit Γ (targetData k0).1) := by
  obtain ⟨h1, h2⟩ := req_one_proposition Γ m b τ k0
  obtain ⟨h3, h4⟩ := req_one_proposition Γ m' b' τ' k0'
  exact ⟨h1.trans h3.symm, h2.trans h4.symm, h1.trans h2.symm⟩

/-- at the two ∃-steps of `ClayStepsRuleM` exactly as written there: whatever the step terms w, w' (the delivery step:
  w 0 the datum, w 1 the k-term, w 2 the machine-code term) and v, v' (the target-negating step: v 0 the k-term,
  v 1 the machine-code term) are, the requirement is the same. -/
theorem req_indep_machine_term (Γ : LangS) (w w' : Fin 3 → SyntacticTerm ℒₒᵣ) (m m' : ℕ)
    (τ τ' : SyntacticTerm ℒₒᵣ) (v v' : Fin 2 → SyntacticTerm ℒₒᵣ) :
    (OwnKFit Γ (exsData &m (Rew.bShift (w 1)) τ).1 ↔ OwnKFit Γ (exsData &m' (Rew.bShift (w' 1)) τ').1) ∧
      (OwnKFit Γ (targetData (v 0)).1 ↔ OwnKFit Γ (targetData (v' 0)).1) :=
  let h := req_same_for_every_step_term Γ m m' (Rew.bShift (w 1)) (Rew.bShift (w' 1)) τ τ' (v 0) (v' 0)
  ⟨h.1, h.2.1⟩

/-- whether or not a given machine e decides SAT within its own n^k+k, the 3-SAT requirement is not met: the
  requirement is not a report on what that machine does. -/
theorem req_indep_machine_run (k0 : SyntacticTerm ℒₒᵣ) (e k : ℕ) :
    ((∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) → ¬ OwnKFit envOfSat (targetData k0).1) ∧
      (¬ (∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) → ¬ OwnKFit envOfSat (targetData k0).1) :=
  ⟨fun _ => ownKFit_none envOfSat_expKept (targetData_onto k0),
    fun _ => ownKFit_none envOfSat_expKept (targetData_onto k0)⟩

/-! ### (C) every round is the same fit -/

/-- in every environment, the count of round i equals the count of round 0 (the first step). -/
theorem roundCells_eq_firstSteps (Γ : LangS) (x i : ℕ) : roundCells Γ x i = firstSteps Γ x := by
  rw [roundCells_settle, firstSteps_settle]

/-- in 3-SAT's environment every round faces (m+1)·2^m cells. -/
theorem roundCells_envOfSat (x i : ℕ) : roundCells envOfSat x i = (varCount x + 1) * 2 ^ varCount x := by
  rw [roundCells_eq_firstSteps, firstSteps_envOfSat]

/-- The window requirement at round i (some k fixed once puts
  round i's count within n^k+k at every datum) is exactly `OwnKFit`. -/
theorem roundFit_iff_ownKFit (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) (i : ℕ) :
    (∃ k, ∀ f, roundCells Γ (xa f) i ≤ polyBound (xa f) k) ↔ OwnKFit Γ xa := by
  rw [ownKFit_iff]; simp only [roundCells_eq_firstSteps]

/-- round i+1 is the same fit as round i. -/
theorem roundFit_succ_iff (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) (i : ℕ) :
    (∃ k, ∀ f, roundCells Γ (xa f) (i + 1) ≤ polyBound (xa f) k) ↔
      (∃ k, ∀ f, roundCells Γ (xa f) i ≤ polyBound (xa f) k) :=
  (roundFit_iff_ownKFit Γ xa (i + 1)).trans (roundFit_iff_ownKFit Γ xa i).symm

/-- a nonempty loss: every round of the second compression is entered and reads the same loss. -/
theorem rounds_read_same_loss {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ} (h : lossD Γ xa kb f ≠ 0) (i : ℕ) :
    (∀ j ≤ i, lossAt Γ xa kb f j ≠ 0) ∧ roundStepsM Γ xa kb f i = lossD Γ xa kb f := by
  have hall : ∀ j ≤ i, lossAt Γ xa kb f j ≠ 0 := fun j _ => by rw [lossAt_same]; exact h
  refine ⟨hall, ?_⟩
  unfold roundStepsM
  rw [if_pos hall, lossAt_same]

/-- arithmetic only: as m grows (n at most polynomial in m), at every k fixed once some datum has (m+1)·2^m past
  n^k+k. -/
theorem datum_past_window_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ) :
    ∃ f, polyBound (xa f) k < (varCount (xa f) + 1) * 2 ^ varCount (xa f) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨N0, hN0⟩ := exists_poly_lt_two_pow ((d + 1) * k)
  obtain ⟨f, hM, hn⟩ := hd (N0 + 1)
  refine ⟨f, ?_⟩
  set m := varCount (xa f)
  have ha : 1 ≤ m + 1 := by omega
  have h1 : inputLen (xa f) ^ k ≤ (m + 1) ^ ((d + 1) * k) := by
    calc inputLen (xa f) ^ k ≤ ((m + 1) ^ d) ^ k := Nat.pow_le_pow_left hn k
      _ = (m + 1) ^ (d * k) := by rw [← pow_mul]
      _ ≤ (m + 1) ^ ((d + 1) * k) := Nat.pow_le_pow_right ha (Nat.mul_le_mul_right _ (by omega))
  have h2 : k ≤ (d + 1) * k := Nat.le_mul_of_pos_left k (by omega)
  have h3 := hN0 (m + 1) (by omega)
  have h4 : 2 ^ (m + 1) ≤ (m + 1) * 2 ^ m := by
    have e : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [e]; exact Nat.mul_le_mul_right _ (by omega)
  unfold polyBound
  omega

/-- As m grows (n at most polynomial in m), no round's fit holds: at
  every round i, no k fixed once puts round i's count within n^k+k at every datum. -/
theorem no_round_fits_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (i : ℕ) :
    ¬ ∃ k, ∀ f, roundCells envOfSat (xa f) i ≤ polyBound (xa f) k := by
  rintro ⟨k, hk⟩
  obtain ⟨f, hf⟩ := datum_past_window_of_growing h k
  have := hk f
  rw [roundCells_envOfSat] at this
  omega

/-- As m grows (n at most polynomial in m), at every k fixed once there
  is a datum whose loss is nonempty; there every round of the second compression is entered and reads that same
  loss, and the fitting count is no natural number (no last round). -/
theorem rounds_unbounded_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ) :
    ∃ f, lossD envOfSat xa (fun _ => k) f ≠ 0 ∧
      (∀ i, (∀ j ≤ i, lossAt envOfSat xa (fun _ => k) f j ≠ 0) ∧
        roundStepsM envOfSat xa (fun _ => k) f i = lossD envOfSat xa (fun _ => k) f) ∧
      fitCountM envOfSat xa (fun _ => k) f = ⊤ := by
  obtain ⟨f, hf⟩ := datum_past_window_of_growing h k
  have hl : lossD envOfSat xa (fun _ => k) f ≠ 0 := by
    rw [lossD_envOfSat]; simp only [stepU]; omega
  exact ⟨f, hl, rounds_read_same_loss hl, fitCountM_top hl⟩

/-- the same blocking as `ownKFit_envOfSat_none_of_growing`, now obtained through the rounds: the window clause of
  `FitRuleM` asks the fitting count (first step plus every round entered) to be within n^k+k, and at the datum of
  `rounds_unbounded_of_growing` that count is ⊤. -/
theorem ownKFit_none_via_rounds {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) :
    ¬ OwnKFit envOfSat xa := by
  rintro ⟨k, hR⟩
  obtain ⟨f, -, -, htop⟩ := rounds_unbounded_of_growing h k
  have := (hR f).2
  rw [htop] at this
  exact absurd this (by simp)

/-- the target-negating step's data meet the growing-m hypothesis (unit-clause formulas, n ≤ (m+1)^5). -/
theorem targetData_growing (k0 : SyntacticTerm ℒₒᵣ) :
    ∃ d, ∀ M, ∃ f, M ≤ varCount ((targetData k0).1 f) ∧
      inputLen ((targetData k0).1 f) ≤ (varCount ((targetData k0).1 f) + 1) ^ d := by
  refine ⟨5, fun M => ?_⟩
  obtain ⟨f, hf⟩ := targetData_onto k0 (encode (encCNF (unitCNF M)))
  refine ⟨f, ?_, ?_⟩
  · rw [hf, varCount_encCNF, varC_unitCNF]
  · rw [hf]; exact unitCNF_poly M

/-- `ClayStepsRuleM` read round by round: each ∃-step's requirement is
  equivalent to the requirement at every round i (round i's count within n^k+k at a k fixed once). -/
theorem clayStepsRuleM_iff_rounds (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) :
    ClayStepsRuleM Γ p ↔
      ((∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
          ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
          StepOf (LK.Derivation.exs d) p.derivation →
            ∀ i, ∃ k, ∀ f, roundCells Γ ((exsData &m (Rew.bShift (w 1)) τ).1 f) i ≤
              polyBound ((exsData &m (Rew.bShift (w 1)) τ).1 f) k) ∧
        (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
          (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
          StepOf (LK.Derivation.exs d) p.derivation →
            ∀ i, ∃ k, ∀ f, roundCells Γ ((targetData (w 0)).1 f) i ≤ polyBound ((targetData (w 0)).1 f) k)) := by
  have e : ∀ xa : (ℕ → ℕ) → ℕ, OwnKFit Γ xa ↔ ∀ i, ∃ k, ∀ f, roundCells Γ (xa f) i ≤ polyBound (xa f) k :=
    fun xa => ⟨fun h i => (roundFit_iff_ownKFit Γ xa i).2 h, fun h => (roundFit_iff_ownKFit Γ xa 0).1 (h 0)⟩
  unfold ClayStepsRuleM
  simp only [e]

/-- The two ends, only hCon, through the rounds: each end's ∃-step
  requirement is the fit at every round (`clayStepsRuleM_iff_rounds`); round 1 (the first round of the second
  compression) faces the same count as round 0, and as m grows (n at most polynomial in m) no round fits. -/
theorem chainM_rounds (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hS⟩
    obtain ⟨hE, -⟩ := (clayStepsRuleM_iff_rounds envOfSat q.val).1 hS
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact no_round_fits_of_growing (exsData_growing m _ τ) 1 (hE Δ w m τ h0 d hd 1)
  · rintro ⟨p, q, hS⟩
    obtain ⟨-, hT⟩ := (clayStepsRuleM_iff_rounds envOfSat q.val).1 hS
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact no_round_fits_of_growing (targetData_growing (w 0)) 1 (hT Δ w x d hd 1)

/-- The two ends, only hCon, through the loop of the second compression:
  at the step's own k some datum has a nonempty loss, every round is entered and reads that same loss, the fitting
  count is ⊤, and the window clause of `FitRuleM` is not met. -/
theorem chainM_loop (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact ownKFit_none_via_rounds (exsData_growing m _ τ) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact ownKFit_none_via_rounds (targetData_growing (w 0)) (hT Δ w x d hd)

/-! ### (D) the clauses of `ClayStepsRuleM` on official objects -/

/-- the window n^k+k with the official machine model: some machine e and one k fixed once decide σ_SAT's predicate
  within n^k+k at every datum exactly when Clay's statement holds. -/
theorem window_clay_iff :
    (∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) ↔ Millennium.ClayPVersusNP :=
  SAT_mem_P_iff_exists_acceptsWithin_polyBound.symm.trans SAT_mem_P_iff_ClayPVersusNP

/-- under hCon the two kinds of ∃-step that `ClayStepsRuleM` speaks about occur in every cut-free PA proof of the
  respective end, so neither clause is empty. -/
theorem steps_occur (hCon : Entailment.Consistent 𝗣𝗔) :
    (∀ q : 𝗣𝗔.Proof σ_SAT, LK.Derivation.IsCutFree q.derivation →
      ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
        ∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
          StepOf (LK.Derivation.exs d) q.derivation) ∧
    (∀ q : 𝗣𝗔.Proof (∼σ_SAT), LK.Derivation.IsCutFree q.derivation →
      ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄), StepOf (LK.Derivation.exs d) q.derivation) := by
  refine ⟨fun q hq => ?_, fun q hq => descent_ne_target hCon q hq⟩
  obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q hq
  exact ⟨Δ, w, m, τ, h0, d, hd⟩

/-- `ClayStepsRuleM` on official objects: for a PA proof p, it holds exactly when, if p has a delivery ∃-step of
  σ_SAT's step formula (resp. a target-negating ∃-step), some k fixed once makes the official Env machine's step
  count for the count's cells, on the Cook input w of every datum, at most |w|^k + k. -/
theorem clayStepsRuleM_official (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) :
    ClayStepsRuleM Γ p ↔
      (((∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
          ∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
            StepOf (LK.Derivation.exs d) p.derivation) →
          ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps Γ x) ≤
            (((envInput x).length ^ k + k : ℕ) : ℕ∞)) ∧
       ((∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
          (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄), StepOf (LK.Derivation.exs d) p.derivation) →
          ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps Γ x) ≤
            (((envInput x).length ^ k + k : ℕ) : ℕ∞))) := by
  unfold ClayStepsRuleM
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨Δ, w, m, τ, hm, d, hd⟩
      exact (clauses_official Γ m (Rew.bShift (w 1)) τ (w 1)).1.1 (h1 Δ w m τ hm d hd)
    · rintro ⟨Δ, w, x, d, hd⟩
      exact (clauses_official Γ 0 (Rew.bShift (w 0)) (w 0) (w 0)).2.1 (h2 Δ w x d hd)
  · rintro ⟨h1, h2⟩
    exact ⟨fun Δ w m τ hm d hd =>
        (clauses_official Γ m (Rew.bShift (w 1)) τ (w 1)).1.2 (h1 ⟨Δ, w, m, τ, hm, d, hd⟩),
      fun Δ w x d hd => (clauses_official Γ 0 (Rew.bShift (w 0)) (w 0) (w 0)).2.2 (h2 ⟨Δ, w, x, d, hd⟩)⟩

/-- `ClayDerivesRuleM σ_SAT` on official objects (only hCon): PA proves σ_SAT and some k fixed once makes the official
  Env machine's step count for the 3-SAT count, on the Cook input w of every datum, at most |w|^k + k. -/
theorem clayDerives_sat_official (hCon : Entailment.Consistent 𝗣𝗔) :
    ClayDerivesRuleM σ_SAT ↔ (𝗣𝗔 ⊢ σ_SAT ∧ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps envOfSat x) ≤
      (((envInput x).length ^ k + k : ℕ) : ℕ∞)) := by
  constructor
  · rintro ⟨p, q, hS⟩
    exact ⟨⟨p⟩, ((clayStepsRuleM_official envOfSat q.val).1 hS).1 ((steps_occur hCon).1 q.val q.property.1)⟩
  · rintro ⟨⟨p⟩, hR⟩
    exact ⟨p, hauptsatzForm p, (clayStepsRuleM_official envOfSat _).2 ⟨fun _ => hR, fun _ => hR⟩⟩

/-- the same for ∼σ_SAT (only hCon). -/
theorem clayDerives_negSat_official (hCon : Entailment.Consistent 𝗣𝗔) :
    ClayDerivesRuleM (∼σ_SAT) ↔ (𝗣𝗔 ⊢ ∼σ_SAT ∧ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps envOfSat x) ≤
      (((envInput x).length ^ k + k : ℕ) : ℕ∞)) := by
  constructor
  · rintro ⟨p, q, hS⟩
    exact ⟨⟨p⟩, ((clayStepsRuleM_official envOfSat q.val).1 hS).2 ((steps_occur hCon).2 q.val q.property.1)⟩
  · rintro ⟨⟨p⟩, hR⟩
    exact ⟨p, hauptsatzForm p, (clayStepsRuleM_official envOfSat _).2 ⟨fun _ => hR, fun _ => hR⟩⟩

/-- the official-object window requirement for 3-SAT's count is not met at any k (from the structure layer and the
  arithmetic of (m+1)·2^m against |w|^k + k as m grows). -/
theorem official_window_none :
    ¬ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps envOfSat x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞) := by
  rintro ⟨k, hk⟩
  obtain ⟨x, -, hx⟩ := fitSteps_gt_envOfSat k 0
  exact absurd (hk x) (not_le.2 hx)

/-! ### (D, addition) the ∃-steps of a cut-free PA proof carry the official objects
  At every ∃-step that `ClayStepsRuleM` speaks about, the formula of the step is built literally from σ_SAT's three
  official components (`polyBoundGraph`: t = n^k+k; `acceptsWithinFormula`: the universal machine's run within t
  steps; `satFormula`: σ_SAT's predicate, cslib CNF satisfiability), with the step's own terms for the datum x, the k,
  the machine code e and the witness t. Evaluated at any assignment it says exactly: t = n^k+k and (machine e accepts
  x within n^k+k ↔ SatNat x) (delivery step), resp. ¬ (machine e accepts x within n^k+k ↔ SatNat x) (target-negating
  step). At the delivery step the k-term does not contain the datum variable, so k is fixed once over every datum. -/

/-- the delivery step's formula `accessForm polyBoundGraph acceptsWithinFormula satFormula w τ` evaluates as σ_SAT's
  matrix at (t, x, k, e) = (τ, w 0, w 1, w 2). -/
theorem accessForm_eval (w : Fin 3 → SyntacticTerm ℒₒᵣ) (τ : SyntacticTerm ℒₒᵣ) (f : ℕ → ℕ) :
    Semiformula.Evalf (M := ℕ) f (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔
      σ_SAT_matrix.Evalb (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ :>
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0) :>
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1) :>
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2) :> finZeroElim) := by
  unfold accessForm
  rw [← σ_SAT_matrix_access]
  simp only [Semiformula.eval_substs, Semiformula.eval_embSubsts]
  apply Iff.of_eq; congr 2
  funext i; fin_cases i <;> simp [Semiterm.val_bShift'] <;> (congr 1; funext j; exact j.elim0)

/-- the delivery step's formula on the official objects: with x, k, e, t the values of the step's terms, it holds
  exactly when t = n^k+k (n = |x|) and machine e accepts x within n^k+k steps iff x is a satisfiable cslib CNF. -/
theorem accessForm_official (w : Fin 3 → SyntacticTerm ℒₒᵣ) (τ : SyntacticTerm ℒₒᵣ) (f : ℕ → ℕ) :
    Semiformula.Evalf (M := ℕ) f (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔
      (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ =
          polyBound (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0))
            (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)) ∧
        (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2))
            (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0))
            (polyBound (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0))
              (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1))) ↔
          SatNat (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0)))) := by
  rw [accessForm_eval, formula_step_t_is_target]

/-- the target-negating step's formula `(negTargetBody w)/[x]` evaluates as ¬∃t of σ_SAT's matrix at
  (t, x, k, e) = (t, x, w 0, w 1). -/
theorem negTargetBody_eval (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (f : ℕ → ℕ) :
    Semiformula.Evalf (M := ℕ) f ((negTargetBody w)/[x]) ↔
      ¬ ∃ t, σ_SAT_matrix.Evalb (t :> Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x :>
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0) :>
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1) :> finZeroElim) := by
  unfold negTargetBody
  simp only [Semiformula.eval_substs, Semiformula.eval_embSubsts]
  simp only [LogicalConnective.HomClass.map_neg, Semiformula.eval_ex]
  apply not_congr; apply exists_congr; intro t
  apply Iff.of_eq; congr 2
  funext i; fin_cases i <;> simp [Semiterm.val_bShift']
  all_goals (congr 1; funext j; exact j.elim0)

/-- the target-negating step's formula on the official objects: with x, k, e the values of the step's terms, it holds
  exactly when it is not the case that machine e accepts x within n^k+k steps iff x is a satisfiable cslib CNF. -/
theorem negTargetBody_official (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (f : ℕ → ℕ) :
    Semiformula.Evalf (M := ℕ) f ((negTargetBody w)/[x]) ↔
      ¬ (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1))
          (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x)
          (polyBound (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x)
            (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0))) ↔
        SatNat (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x)) := by
  rw [negTargetBody_eval]
  simp only [formula_step_t_is_target]
  constructor
  · intro h hacc; exact h ⟨_, rfl, hacc⟩
  · rintro h ⟨t, rfl, hacc⟩; exact h hacc

/-- (only hCon) every cut-free PA proof of σ_SAT has a delivery ∃-step whose formula is built from σ_SAT's official
  components with the step's own terms; its datum is the variable m, its k-term does not contain m (k fixed once
  over every datum: the step's data reach every datum at one k), and at every assignment the formula says
  t = n^k+k ∧ (machine e accepts x within n^k+k ↔ SatNat x). σ_SAT's components are unique (`shape_unique`). -/
theorem deliveryStep_official (hCon : Entailment.Consistent 𝗣𝗔) (q : 𝗣𝗔.Proof σ_SAT)
    (hq : LK.Derivation.IsCutFree q.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
      m ∉ (w 1).freeVariables ∧
      (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
        StepOf (LK.Derivation.exs d) q.derivation) ∧
      FullRange (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1 ∧
      exsData &m (Rew.bShift (w 1)) τ = accessRead w τ ∧
      ∀ f : ℕ → ℕ,
        (Semiformula.Evalf (M := ℕ) f (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔
          ((exsData &m (Rew.bShift (w 1)) τ).2.2 f =
              polyBound ((exsData &m (Rew.bShift (w 1)) τ).1 f) ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) ∧
            (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2))
                ((exsData &m (Rew.bShift (w 1)) τ).1 f)
                (polyBound ((exsData &m (Rew.bShift (w 1)) τ).1 f) ((exsData &m (Rew.bShift (w 1)) τ).2.1 f)) ↔
              SatNat ((exsData &m (Rew.bShift (w 1)) τ).1 f)))) := by
  obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q hq
  have he := exsData_from_shape w m h0 τ
  refine ⟨Δ, w, m, τ, h0, hk, ⟨d, hd⟩, fullRange_exs m (w 1) τ hk, he, fun f => ?_⟩
  rw [accessForm_official, he]
  rfl

/-- (only hCon) every cut-free PA proof of ∼σ_SAT has a target-negating ∃-step whose formula is built from σ_SAT's
  official components with the step's own terms (k = w 0, machine e = w 1, datum x); at every assignment it says
  ¬ (machine e accepts x within n^k+k ↔ SatNat x); the target data at that k reach every datum. -/
theorem targetStep_official (hCon : Entailment.Consistent 𝗣𝗔) (q : 𝗣𝗔.Proof (∼σ_SAT))
    (hq : LK.Derivation.IsCutFree q.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ),
      (∃ d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄, StepOf (LK.Derivation.exs d) q.derivation) ∧
      FullRange (targetData (w 0)).1 (targetData (w 0)).2.1 ∧
      ∀ f : ℕ → ℕ,
        (Semiformula.Evalf (M := ℕ) f ((negTargetBody w)/[x]) ↔
          ¬ (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1))
              (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x)
              (polyBound (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x)
                (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0))) ↔
            SatNat (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x))) := by
  obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q hq
  exact ⟨Δ, w, x, ⟨d, hd⟩, fullRange_target (w 0), fun f => negTargetBody_official w x f⟩

/-- σ_SAT's three components are exactly the official ones, and each is what it is said to be: P(t,x,k) is
  t = |x|^k+k, S(x) is SatNat x (cslib CNF satisfiability on encodings), and σ_SAT's matrix is
  t = n^k+k ∧ (acceptsWithin e x t ↔ SatNat x). -/
theorem components_official :
    (∀ (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1),
        PrefixShape σ_SAT P A S ↔ (P = polyBoundGraph ∧ A = acceptsWithinFormula ∧ S = satFormula)) ∧
      (∀ x k : ℕ, readT polyBoundGraph x k = polyBound x k) ∧
      (∀ x : ℕ, satFormula.Evalb ![x] ↔ SatNat x) ∧
      (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.Satisfiable) ∧
      (∀ t x k e : ℕ, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
        t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) := by
  refine ⟨fun P A S => ⟨shape_unique, ?_⟩, readT_poly, satFormula_spec, SatNat_encCNF, formula_step_t_is_target⟩
  rintro ⟨rfl, rfl, rfl⟩; exact σ_SAT_shape

end ComponentTheorems
end PCNPStep2
