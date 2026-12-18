import Audit.ReadStepCount
/-! The loss as a theorem, defined from the target.

  The loss as a theorem, about the target only (nothing about how any machine runs):
  1. target-sensitivity (`targetSensitive_envOfSat`): in 3-SAT, for every m ≥ 1 and every candidate t of {0,1}^m there
     are two instances built from 3-SAT's relations (`ptCons`, `offCons`) on which every other candidate's 1-bit
     verdict is 0 on both, while t's verdict is 1 on the first and 0 on the second, so the target's answer (∃x) flips
     with t's bit alone;
  2. the environment gives nothing (`notSupplied_envOfSat`): t is not obtained from all the other candidates by 3-SAT's
     own operations (only projections, `clo_only`, `envOfSat_only`);
  3. so a set of candidates from which the environment's operations settle the target in 3-SAT is all of {0,1}^m
     (`settlesAt_envOfSat_iff`), every candidate is required by the target (`targetRequires_envOfSat`), and keptCands
     coincides with the set of candidates the target requires (`keptCands_envOfSat_eq_required`; in every environment
     the required candidates are among keptCands, `required_subset_kept`).

  The new rule `OwnKFitH` no longer names keptCands: the task at each datum is some candidate set from which the
  environment's operations settle the target (`SettlesAt`, the target's own condition), derived under the rules with
  folds and the count (`FoldDerivedG`, unchanged from ReadStepCount). That this set is all 2^m candidates in 3-SAT is the
  loss theorem above, not a definition. Then 2^m ≤ n^k+k is needed (`ownKFitH_envOfSat_iff`), as the number of
  distinct variables m grows (n at most polynomial in m) no k fixed once meets it, and both ends stay out of reach
  with only hCon (`chainH`). Controls: bounded input length, 2-SAT and the Schaefer classes are met (few required
  candidates there: at most m+2, `required_card_le_of_bound`); ⊤ is derivable.
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section LossTheorem

/-! ### 1. target-sensitivity -/

/-- the instance x_j = t_j for each j, each as the 3-clause (x_j ∨ x_j ∨ x_j) or (¬x_j ∨ ¬x_j ∨ ¬x_j). -/
def ptCons {m : ℕ} (t : Fin m → Bool) : List (Cons m) :=
  (List.finRange m).map fun j => ⟨3, clauseRel (fun _ => t j), fun _ => j⟩

/-- the same instance with one more 3-clause, x_{j0} = ¬t_{j0}. -/
def offCons {m : ℕ} (t : Fin m → Bool) (j0 : Fin m) : List (Cons m) :=
  ptCons t ++ [⟨3, clauseRel (fun _ => !t j0), fun _ => j0⟩]

theorem ptCons_inst {m : ℕ} (t : Fin m → Bool) : InstOf envOfSat (ptCons t) := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact threeSAT_sub_envOfSat (cl3_mem (t j))

theorem offCons_inst {m : ℕ} (t : Fin m → Bool) (j0 : Fin m) : InstOf envOfSat (offCons t j0) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact ptCons_inst t c h
  · rw [List.mem_singleton.1 h]; exact threeSAT_sub_envOfSat (cl3_mem _)

theorem mem_solSet_ptCons {m : ℕ} (t u : Fin m → Bool) : u ∈ solSet (ptCons t) ↔ u = t := by
  constructor
  · intro hu
    funext j
    have := hu _ (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩)
    simpa [clauseRel3_const] using this
  · rintro rfl c hc
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
    simp [clauseRel3_const]

theorem not_mem_solSet_offCons {m : ℕ} (t : Fin m → Bool) (j0 : Fin m) (u : Fin m → Bool) :
    u ∉ solSet (offCons t j0) := by
  intro hu
  have h1 : u = t := (mem_solSet_ptCons t u).1 fun c hc => hu c (List.mem_append_left _ hc)
  have h2 := hu _ (List.mem_append_right _ (List.mem_singleton_self _))
  subst h1
  cases h : u j0 <;> simp [clauseRel3_const, h] at h2

/-- Target-sensitivity in 3-SAT: t's 1-bit verdict alone decides the
  target's answer on two instances built from 3-SAT's relations, every other candidate's verdict being 0 on both. -/
theorem targetSensitive_envOfSat {m : ℕ} (j0 : Fin m) (t : Fin m → Bool) :
    ∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧
      (∀ u, u ≠ t → u ∉ solSet cs ∧ u ∉ solSet cs') ∧ t ∈ solSet cs ∧ t ∉ solSet cs' ∧
      (∃ u, u ∈ solSet cs) ∧ ¬ (∃ u, u ∈ solSet cs') :=
  ⟨ptCons t, offCons t j0, ptCons_inst t, offCons_inst t j0,
    fun u hu => ⟨fun h => hu ((mem_solSet_ptCons t u).1 h), not_mem_solSet_offCons t j0 u⟩,
    (mem_solSet_ptCons t t).2 rfl, not_mem_solSet_offCons t j0 t, ⟨t, (mem_solSet_ptCons t t).2 rfl⟩,
    fun ⟨u, hu⟩ => not_mem_solSet_offCons t j0 u hu⟩

/-! ### 2. the environment gives nothing -/

/-- t is not obtained from all the other candidates by 3-SAT's own operations (only projections). -/
theorem notSupplied_envOfSat {m : ℕ} (t : Fin m → Bool) :
    ¬ Clo envOfSat ((Set.univ : Set (Fin m → Bool)) \ {t}) t := fun h =>
  (clo_only envOfSat_only h).2 rfl

/-! ### 3. the loss as a theorem -/

/-- In 3-SAT a candidate set from which the environment's operations
  settle the target is all of {0,1}^m: each candidate t is the only solution of `ptCons t`, and nothing but t itself
  gives t. -/
theorem settlesAt_envOfSat_iff {m : ℕ} (B : Finset (Fin m → Bool)) : SettlesAt envOfSat B ↔ B = Finset.univ := by
  constructor
  · intro hB
    refine Finset.eq_univ_of_forall fun t => ?_
    obtain ⟨u, hu, hus⟩ := hB (ptCons t) (ptCons_inst t) ⟨t, (mem_solSet_ptCons t t).2 rfl⟩
    rw [(mem_solSet_ptCons t u).1 hus] at hu
    exact Finset.mem_coe.1 (clo_only envOfSat_only hu)
  · rintro rfl cs _ ⟨t, ht⟩
    exact ⟨t, Clo.base (by simp), ht⟩

/-- a candidate the target requires in Γ: it is in every set from which Γ's operations settle the target. -/
def TargetRequires (Γ : LangS) {m : ℕ} (t : Fin m → Bool) : Prop :=
  ∀ B : Finset (Fin m → Bool), SettlesAt Γ B → t ∈ B

theorem targetRequires_envOfSat {m : ℕ} (t : Fin m → Bool) : TargetRequires envOfSat t := fun B hB => by
  rw [(settlesAt_envOfSat_iff B).1 hB]; exact Finset.mem_univ t

/-- in every environment the required candidates are among keptCands. -/
theorem required_subset_kept (Γ : LangS) {m : ℕ} {t : Fin m → Bool} (h : TargetRequires Γ t) :
    t ∈ keptCands Γ m :=
  h _ (kept_settlesAt Γ m)

open Classical in
/-- in 3-SAT keptCands is exactly the set of candidates the target requires. -/
theorem keptCands_envOfSat_eq_required (m : ℕ) :
    keptCands envOfSat m = Finset.univ.filter (fun t : Fin m → Bool => TargetRequires envOfSat t) := by
  ext t; simp [keptCands_envOfSat, targetRequires_envOfSat t]

/-- the per-candidate read is forced in 3-SAT: any set from which the target is settled has read cost exactly 2^m on
  the official model (one step per candidate, `readStepsG_eq`). -/
theorem settle_readSteps_envOfSat (x : ℕ) {R : Finset (Fin (varCount x) → Bool)} (h : SettlesAt envOfSat R) :
    readStepsG x R = 2 ^ varCount x := by
  rw [readStepsG_eq, (settlesAt_envOfSat_iff R).1 h]; simp

/-! ### the rule without keptCands -/

/-- the rule with folds and the count, the task named by the target: for a k fixed once, at each datum some
  candidate set from which the environment's operations settle the target is derived within n^k+k. -/
def OwnKFitH (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ k : ℕ, ∃ S : ∀ f, Finset (Fin (varCount (xa f)) → Bool), (∀ f, SettlesAt Γ (S f)) ∧
    FoldDerivedG Γ xa (fun f => polyBound (xa f) k) (fun f => (↑(S f) : Set (Fin (varCount (xa f)) → Bool)))

theorem foldDerivedH_envOfSat_le {xa : (ℕ → ℕ) → ℕ} (k : ℕ) (S : ∀ f, Finset (Fin (varCount (xa f)) → Bool))
    (hS : ∀ f, SettlesAt envOfSat (S f))
    (h : FoldDerivedG envOfSat xa (fun f => polyBound (xa f) k)
      (fun f => (↑(S f) : Set (Fin (varCount (xa f)) → Bool)))) (f : ℕ → ℕ) :
    2 ^ varCount (xa f) ≤ polyBound (xa f) k := by
  have h1 := readDerivedG_envOfSat_bound (readDerivedG_of_foldDerivedG h) f
  have h2 := (settlesAt_envOfSat_iff (S f)).1 (hS f)
  beta_reduce at h1
  rw [h2] at h1
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1

/-- Computation completed, derived: in 3-SAT the rule holds exactly when 2^m is within n^k+k at every datum. -/
theorem ownKFitH_envOfSat_iff (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitH envOfSat xa ↔ ∃ k, ∀ f, 2 ^ varCount (xa f) ≤ polyBound (xa f) k := by
  constructor
  · rintro ⟨k, S, hS, h⟩; exact ⟨k, foldDerivedH_envOfSat_le k S hS h⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, fun _ => Finset.univ, fun f => (settlesAt_envOfSat_iff _).2 rfl,
      FoldDerivedG.read (fun f => Finset.univ) (fun _ => 0) (fun f => ?_) (FoldDerivedG.done fun f => ?_)⟩
    · refine (readCostG_iff _ _ _ _).2 ?_
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact hk f
    · simp [envClosure_envOfSat]

/-- As the number of distinct variables m grows (n at most
  polynomial in m), no k fixed once meets the rule. -/
theorem ownKFitH_none_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) :
    ¬ OwnKFitH envOfSat xa := by
  rintro ⟨k, S, hS, hk⟩
  obtain ⟨f, hf⟩ := datum_past_count_of_growing h k
  have := foldDerivedH_envOfSat_le k S hS hk f
  omega

/-! ### controls -/

theorem ownKFitH_envOfSat_of_bounded {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N) :
    OwnKFitH envOfSat xa := by
  obtain ⟨N, hN⟩ := h
  refine (ownKFitH_envOfSat_iff xa).2 ⟨2 ^ N, fun f => ?_⟩
  have hm : varCount (xa f) ≤ N := le_trans (varCount_le_inputLen _) (hN f)
  have h1 : 2 ^ varCount (xa f) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hm
  unfold polyBound; omega

open Classical in
/-- environments that keep at most m + 2 candidates (2-SAT and the Schaefer classes): the target requires at most
  m + 2 candidates there (the structure folds the rest). -/
theorem required_card_le_of_bound {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (m : ℕ) :
    (Finset.univ.filter (fun t : Fin m → Bool => TargetRequires Γ t)).card ≤ m + 2 :=
  le_trans (Finset.card_le_card fun _ ht => required_subset_kept Γ (Finset.mem_filter.1 ht).2) (hΓ m)

/-- the same environments meet the rule with k = 2 (the settling set read is keptCands, `kept_settlesAt`). -/
theorem ownKFitH_of_bound {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitH Γ xa := by
  refine ⟨2, fun f => keptCands Γ (varCount (xa f)), fun f => kept_settlesAt Γ _,
    FoldDerivedG.read (fun f => keptCands Γ (varCount (xa f))) (fun _ => 0) (fun f => ?_)
    (FoldDerivedG.done fun f => Set.diff_eq_empty.2 (subset_envClosure _ _))⟩
  refine (readCostG_iff _ _ _ _).2 ?_
  have h1 := hΓ (varCount (xa f))
  have h2 := varCount_le_inputLen (xa f)
  have h3 : inputLen (xa f) ≤ inputLen (xa f) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold polyBound; omega

/-! ### the two ends -/

def ClayStepsRuleH (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          OwnKFitH Γ (exsData &m (Rew.bShift (w 1)) τ).1) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → OwnKFitH Γ (targetData (w 0)).1)

def ClayDerivesRuleH (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRuleH envOfSat q.val

/-- Both ends stay out of reach under the rule whose task
  is named by the target; only hCon. -/
theorem chainH (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesRuleH σ_SAT ∧ ¬ ClayDerivesRuleH (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact ownKFitH_none_of_growing (exsData_growing m _ τ) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact ownKFitH_none_of_growing (targetData_growing (w 0)) (hT Δ w x d hd)

theorem verumH : ClayDerivesRuleH ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

end LossTheorem
end PCNPStep2
