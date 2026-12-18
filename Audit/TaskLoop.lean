import Audit.ComponentTheorems
/-! The loop on task identity, with round counts arbitrary (chainL).
  
  The round's task is read off the target only (what the target requires and the environment's own operations have
  not yet given); it says nothing about how any shortcut works. Any shortcut, with or without a structure of its
  own, faces this same required compensation task; its round counts c are left arbitrary.
  The second compression amounts to attaching an external structure, which only a shortcut could supply; whether
  such a shortcut exists is exactly whether the task can be completed, and the rules do not decide it. Nothing here
  says that no shortcut supplies it.

  The loop of this file rests on TASK identity, not on round counts:
  * round i's task at a datum x is what the target requires (`keptCands`) and is not yet obtained, at round i, from
    what the first step put within the window, by the environment's own operations (`roundSet`);
  * the round counts c i are arbitrary (any sequence, each round at least one step under rule 1.1); they may differ
    from round to round and may or may not be within the window;
  * in 3-SAT's environment (only projections) every round carries the same task (`roundOpenL_same_envOfSat`, from
    `roundSet_of_among`), so once round 0's task is open there is no last round, whatever the round counts are;
  * round 0's task is open as soon as the target's count (m+1)·2^m is not within n^k+k, which happens at some datum
    for every k fixed once as the number of distinct variables m grows (n at most polynomial in m).
  The rule (`FitRuleL`) is rule 1.3 on the fitting count (first step plus every round entered); computation completion is derived
  (`fitRuleL_envOfSat_iff`), not written into the definition. No round count of the main chain is fixed by
  definition: `roundCells`, `roundCands`, `lossAt`, `roundCells_settle`, `roundCells_eq_firstSteps`, `lossAt_same`
  and `fitCountM_top` are not used by `chainL` (checked by `chainL_deps` in AUDIT_task_loop.md).

-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section TaskLoop

/-! ### the round's task and the fitting count with arbitrary round counts -/

/-- round i's task at datum x is open: some candidate the target requires is not obtained, at round i, from R0 (what
  the first step put within the window) by the environment's own operations. -/
def RoundOpenL (Γ : LangS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) : Prop :=
  ((↑(keptCands Γ (varCount x)) : Set (Fin (varCount x) → Bool)) \
    roundSet Γ (↑R0 : Set (Fin (varCount x) → Bool)) i).Nonempty

open Classical in
/-- rule 1.2's rounds at datum x: round i is entered while every round task so far is open; it takes c i steps, c
  being whatever the second compression takes (no value is fixed here). -/
noncomputable def roundStepsL (Γ : LangS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (c : ℕ → ℕ) (i : ℕ) :
    ℕ :=
  if (∀ j ≤ i, RoundOpenL Γ x R0 j) then c i else 0

/-- rule 1.1 on the fitting process at datum x: the first step's cells for R0 ((m+1) per candidate) plus every round
  entered. -/
noncomputable def fitCountL (Γ : LangS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (c : ℕ → ℕ) : ℕ∞ :=
  (((varCount x + 1) * R0.card : ℕ) : ℕ∞) + ⨆ M : ℕ, ((∑ i ∈ Finset.range M, roundStepsL Γ x R0 c i : ℕ) : ℕ∞)

/-- rule 1.3 at every datum (k = kb f): for some choice R0 of the first step and some round counts c (each round at
  least one step, rule 1.1), the fitting count is within n^k+k. -/
def FitRuleL (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ f, ∃ (R0 : Finset (Fin (varCount (xa f)) → Bool)) (c : ℕ → ℕ),
    (∀ i, 1 ≤ c i) ∧ fitCountL Γ (xa f) R0 c ≤ (stepU xa kb f : ℕ∞)

/-- Clay 1.3's ∃k, fixed once over every datum. -/
def OwnKFitL (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : Prop := ∃ k : ℕ, FitRuleL Γ xa (fun _ => k)

/-! ### task identity and the loop -/

/-- every environment whose operations return one of the candidates they are given: round i+1 carries the same task
  as round i. -/
theorem roundOpenL_same_of_among {Γ : LangS} (h : ImageAmong Γ) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool))
    (i : ℕ) : RoundOpenL Γ x R0 (i + 1) ↔ RoundOpenL Γ x R0 i := by
  unfold RoundOpenL; rw [roundSet_of_among h, roundSet_of_among h]

/-- In 3-SAT's environment every round carries the same task. -/
theorem roundOpenL_same_envOfSat (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) :
    RoundOpenL envOfSat x R0 (i + 1) ↔ RoundOpenL envOfSat x R0 i :=
  roundOpenL_same_of_among envOfSat_imageAmong x R0 i

/-- round 0's task open ⇒ every round's task open (no last round), in 3-SAT's environment. -/
theorem rounds_open_envOfSat {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} (h0 : RoundOpenL envOfSat x R0 0) :
    ∀ i, RoundOpenL envOfSat x R0 i := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih => exact (roundOpenL_same_envOfSat x R0 i).2 ih

/-- round 0's task in 3-SAT's environment is open exactly when the first step did not put every candidate within
  the window. -/
theorem roundOpenL_zero_envOfSat (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) :
    RoundOpenL envOfSat x R0 0 ↔ R0 ≠ Finset.univ := by
  unfold RoundOpenL
  rw [keptCands_envOfSat]
  show (↑(Finset.univ : Finset (Fin (varCount x) → Bool)) \ (↑R0 : Set (Fin (varCount x) → Bool))).Nonempty ↔ _
  constructor
  · rintro ⟨t, -, ht⟩ rfl; exact ht (by simp)
  · intro h
    obtain ⟨t, ht⟩ : ∃ t, t ∉ R0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h (Finset.eq_univ_of_forall hc)
    exact ⟨t, by simp, ht⟩

/-- every round entered, each at least one step: the fitting count is no natural number (no last round). -/
theorem fitCountL_top {Γ : LangS} {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} {c : ℕ → ℕ}
    (hall : ∀ i, RoundOpenL Γ x R0 i) (hc : ∀ i, 1 ≤ c i) : fitCountL Γ x R0 c = ⊤ := by
  have hs : ∀ i, roundStepsL Γ x R0 c i = c i := fun i => by
    unfold roundStepsL; rw [if_pos (fun j _ => hall j)]
  by_contra hne
  obtain ⟨B, hB⟩ := WithTop.ne_top_iff_exists.1 hne
  have h1 : ((∑ i ∈ Finset.range (B + 1), roundStepsL Γ x R0 c i : ℕ) : ℕ∞) ≤ fitCountL Γ x R0 c :=
    le_trans (le_iSup (fun M : ℕ => ((∑ i ∈ Finset.range M, roundStepsL Γ x R0 c i : ℕ) : ℕ∞)) (B + 1))
      le_add_self
  rw [← hB] at h1
  have h3 : ∑ i ∈ Finset.range (B + 1), roundStepsL Γ x R0 c i ≤ B := Nat.cast_le.1 h1
  have h2 : ∑ i ∈ Finset.range (B + 1), (1 : ℕ) ≤ ∑ i ∈ Finset.range (B + 1), roundStepsL Γ x R0 c i :=
    Finset.sum_le_sum fun i _ => by rw [hs]; exact hc i
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
  omega

/-- round 0's task closed: no round is entered and the count is the first step's cells. -/
theorem fitCountL_of_closed {Γ : LangS} {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} {c : ℕ → ℕ}
    (h0 : ¬ RoundOpenL Γ x R0 0) : fitCountL Γ x R0 c = (((varCount x + 1) * R0.card : ℕ) : ℕ∞) := by
  have hs : ∀ i, roundStepsL Γ x R0 c i = 0 := fun i => by
    unfold roundStepsL; rw [if_neg (fun hall => h0 (hall 0 (Nat.zero_le _)))]
  unfold fitCountL; simp [hs]

/-- Computation completed, derived (not in the definition), in 3-SAT's environment: the rule holds exactly when the target's count
  (m+1)·2^m is within n^k+k at every datum. -/
theorem fitRuleL_envOfSat_iff (xa kb : (ℕ → ℕ) → ℕ) :
    FitRuleL envOfSat xa kb ↔ ∀ f, (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ stepU xa kb f := by
  constructor
  · intro h f
    obtain ⟨R0, c, hc, hle⟩ := h f
    by_cases h0 : RoundOpenL envOfSat (xa f) R0 0
    · rw [fitCountL_top (rounds_open_envOfSat h0) hc] at hle; exact absurd hle (by simp)
    · rw [fitCountL_of_closed h0] at hle
      have hu : R0 = Finset.univ := by
        by_contra hne; exact h0 ((roundOpenL_zero_envOfSat _ _).2 hne)
      rw [hu] at hle
      have hle' := Nat.cast_le.1 hle
      simpa using hle'
  · intro h f
    refine ⟨Finset.univ, fun _ => 1, fun _ => le_rfl, ?_⟩
    rw [fitCountL_of_closed (fun h0 => (roundOpenL_zero_envOfSat _ _).1 h0 rfl)]
    have := h f
    exact_mod_cast (by simpa using this)

theorem ownKFitL_envOfSat_iff (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitL envOfSat xa ↔ ∃ k, ∀ f, (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ polyBound (xa f) k := by
  unfold OwnKFitL; simp only [fitRuleL_envOfSat_iff, stepU]

/-- At a datum where the target's count is not within U, for every first-step
  choice within U the loop is entered, and the fitting count is ⊤ for EVERY round-count sequence: rounds whose count
  is within the window (c = 1) and rounds whose count is past it (c = U+1) alike. The verdict does not depend on
  whether a round's count fits; it comes from the rounds carrying the same task. -/
theorem round_counts_do_not_decide (x U : ℕ) (hU : U < (varCount x + 1) * 2 ^ varCount x)
    (R0 : Finset (Fin (varCount x) → Bool)) (hR0 : (varCount x + 1) * R0.card ≤ U) :
    (∀ i, RoundOpenL envOfSat x R0 i) ∧
      (∀ c : ℕ → ℕ, (∀ i, 1 ≤ c i) → fitCountL envOfSat x R0 c = ⊤) ∧
      fitCountL envOfSat x R0 (fun _ => 1) = ⊤ ∧ fitCountL envOfSat x R0 (fun _ => U + 1) = ⊤ := by
  have h0 : RoundOpenL envOfSat x R0 0 := by
    rw [roundOpenL_zero_envOfSat]
    rintro rfl
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hR0
    omega
  have hall := rounds_open_envOfSat h0
  exact ⟨hall, fun c hc => fitCountL_top hall hc, fitCountL_top hall (fun _ => le_rfl),
    fitCountL_top hall (fun _ => by omega)⟩

/-- As the number of distinct variables m grows (n at most polynomial in
  m), the rule is not met at any k fixed once: at the datum of `datum_past_window_of_growing` the first step cannot
  hold every candidate within n^k+k, so round 0's task is open, every round carries the same task, and the loop has
  no last round whatever the round counts are. -/
theorem ownKFitL_none_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) :
    ¬ OwnKFitL envOfSat xa := by
  rintro ⟨k, hR⟩
  obtain ⟨f, hf⟩ := datum_past_window_of_growing h k
  obtain ⟨R0, c, hc, hle⟩ := hR f
  by_cases h0 : RoundOpenL envOfSat (xa f) R0 0
  · rw [fitCountL_top (rounds_open_envOfSat h0) hc] at hle; exact absurd hle (by simp)
  · rw [fitCountL_of_closed h0] at hle
    have hu : R0 = Finset.univ := by
      by_contra hne; exact h0 ((roundOpenL_zero_envOfSat _ _).2 hne)
    rw [hu] at hle
    have hle' := Nat.cast_le.1 hle
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, stepU] at hle'
    omega

/-- bounded input length: one k fixed once meets the rule (staging, as for `OwnKFit`). -/
theorem ownKFitL_envOfSat_of_bounded {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N) :
    OwnKFitL envOfSat xa := by
  obtain ⟨N, hN⟩ := h
  refine (ownKFitL_envOfSat_iff xa).2 ⟨(N + 1) * 2 ^ N, fun f => ?_⟩
  have hm : varCount (xa f) ≤ N := le_trans (varCount_le_inputLen _) (hN f)
  have h1 : (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ (N + 1) * 2 ^ N :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hm)
  unfold polyBound; omega

/-- environments that keep at most m + 2 candidates (2-SAT and the Schaefer classes): the rule is met at some k. -/
theorem ownKFitL_of_bound {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitL Γ xa := by
  obtain ⟨k₀, hk₀⟩ := firstSteps_fit hΓ
  refine ⟨k₀, fun f => ⟨keptCands Γ (varCount (xa f)), fun _ => 1, fun _ => le_rfl, ?_⟩⟩
  have h0 : ¬ RoundOpenL Γ (xa f) (keptCands Γ (varCount (xa f))) 0 := by
    rintro ⟨t, ht, hn⟩; exact hn ht
  rw [fitCountL_of_closed h0]
  have := hk₀ k₀ le_rfl (xa f)
  rw [firstSteps_eq_card] at this
  exact_mod_cast this

/-! ### the two ends -/

/-- the rules at both ends with the loop of this file: each ∃-step meets `OwnKFitL` on its own data (same step
  shapes as `ClayStepsRuleM`). -/
def ClayStepsRuleL (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          OwnKFitL Γ (exsData &m (Rew.bShift (w 1)) τ).1) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → OwnKFitL Γ (targetData (w 0)).1)

/-- derivable under the rules with the loop of this file, in the environment read off σ_SAT. -/
def ClayDerivesRuleL (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRuleL envOfSat q.val

/-- The two ends, only hCon: neither σ_SAT nor ∼σ_SAT. Each end's ∃-step
  enters the loop (round 0's task open as m grows, n at most polynomial in m) and every round carries the same
  task, so the derivation has no last round; no round count is fixed and nothing is said about whether a shortcut
  could supply the structure the second compression attaches. -/
theorem chainL (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesRuleL σ_SAT ∧ ¬ ClayDerivesRuleL (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact ownKFitL_none_of_growing (exsData_growing m _ τ) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact ownKFitL_none_of_growing (targetData_growing (w 0)) (hT Δ w x d hd)

/-- ⊤ is derivable under the same rules. -/
theorem verumL : ClayDerivesRuleL ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- the same verdict as the earlier rule at 3-SAT, reached by a different route (task identity instead of equal round
  counts); this comparison itself uses the earlier lemmas and is not part of `chainL`. -/
theorem ownKFitL_iff_ownKFit_envOfSat (xa : (ℕ → ℕ) → ℕ) : OwnKFitL envOfSat xa ↔ OwnKFit envOfSat xa := by
  rw [ownKFitL_envOfSat_iff, ownKFit_iff]; simp only [firstSteps_envOfSat]

end TaskLoop
end PCNPStep2
