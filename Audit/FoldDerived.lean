import Audit.AttachedSlot
/-! Folds must be derived as part of the original task; the loop as a theorem (foldDerived_iff_readDerived); chainF.

  The argument:
  1. in 3-SAT the environment folds none of the loss: `envClosure_envOfSat` (from `roundSet_of_among`, only
     projections) and `keptCands_envOfSat` (from `envOfSat_only`, `envOfSat_points`);
  2. the next step only asks whether the loss can be folded, however; folding it is completing the original task
     (the compensation task is the same task, `rest_eq_compTask` with `compTask_envOfSat`, `compTask_indep`);
  3. so deriving "can fold" needs the original task itself; the derivation loops back on itself.

  `FoldDerived Γ xa b G` is derivation under the rules of the task G (at each datum, the candidates whose required
  1-bit computation is still to be carried) within the budget b (rule 1.3's n^k+k). It has three kinds of step:
  * `done`: nothing of the task remains (rule 1.2: a further round is entered while the task is open, as in
    `roundStepsL` of TaskLoop);
  * `read`: the first step reads R0 at (m+1) cells per candidate (rule 1.1, the count) and the environment's own
    operations act on it (`envClosure`); what remains is derived within the rest of the budget;
  * `fold`: any part C of the task, chosen however (nothing is assumed about how C is folded), is folded, and the
    folded part must itself be derived under the rules, as part of the original task; the rest is derived too.
  The fold is not supplied free by a slot (the `ownKFitW_all` point of AttachedSlot). The loop comes out as a theorem:
  `foldDerived_iff_readDerived` (by induction on derivations) shows a fold adds nothing beyond deriving the task
  itself. Then in 3-SAT a derivation of the task within the budget b needs (m+1)·2^m ≤ b
  (`foldDerived_envOfSat_le`); as the number of distinct variables m grows (n at most polynomial in m) no k fixed once
  meets it (`ownKFitF_none_of_growing`) and both ends stay out of reach with only hCon (`chainF`). The controls
  (bounded input length, 2-SAT and the Schaefer classes) are met, and ⊤ is derivable.
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section FoldDerived

/-- what the environment's own operations give from R, over all rounds. -/
def envClosure (Γ : LangS) {n : ℕ} (R : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {t | ∃ i, t ∈ roundSet Γ R i}

theorem subset_envClosure (Γ : LangS) {n : ℕ} (R : Set (Fin n → Bool)) : R ⊆ envClosure Γ R :=
  fun _ h => ⟨0, h⟩

/-- in 3-SAT's environment (only projections) the environment's operations give nothing beyond R. -/
theorem envClosure_envOfSat {n : ℕ} (R : Set (Fin n → Bool)) : envClosure envOfSat R = R := by
  ext t
  simp [envClosure, roundSet_of_among envOfSat_imageAmong]

/-- what remains of the original task after the first step in 3-SAT is the compensation task of AttachedSlot (the same at
  every round and whatever is attached, `compTask_indep`). -/
theorem rest_eq_compTask (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) :
    (↑(keptCands envOfSat (varCount x)) : Set (Fin (varCount x) → Bool)) \ envClosure envOfSat ↑R0 =
      compTask envOfSat x R0 i := by
  rw [envClosure_envOfSat, compTask_envOfSat, keptCands_envOfSat]; simp

/-- a task family: at each datum, the candidates whose required 1-bit computation is still to be carried. -/
abbrev TaskF (xa : (ℕ → ℕ) → ℕ) := ∀ f : ℕ → ℕ, Set (Fin (varCount (xa f)) → Bool)

/-- derivation of the task G under the rules within the budget b, with folds (see the header). -/
inductive FoldDerived (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : ((ℕ → ℕ) → ℕ) → TaskF xa → Prop
  | done {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} : (∀ f, G f = ∅) → FoldDerived Γ xa b G
  | read {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (R0 : ∀ f, Finset (Fin (varCount (xa f)) → Bool))
      (b' : (ℕ → ℕ) → ℕ) :
      (∀ f, (varCount (xa f) + 1) * (R0 f).card + b' f ≤ b f) →
      FoldDerived Γ xa b' (fun f => G f \ envClosure Γ (↑(R0 f) : Set (Fin (varCount (xa f)) → Bool))) →
      FoldDerived Γ xa b G
  | fold {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (C : TaskF xa) (b1 b2 : (ℕ → ℕ) → ℕ) :
      (∀ f, b1 f + b2 f ≤ b f) →
      FoldDerived Γ xa b1 (fun f => G f ∩ C f) → FoldDerived Γ xa b2 (fun f => G f \ C f) →
      FoldDerived Γ xa b G

/-- the same derivations without the fold step. -/
inductive ReadDerived (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : ((ℕ → ℕ) → ℕ) → TaskF xa → Prop
  | done {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} : (∀ f, G f = ∅) → ReadDerived Γ xa b G
  | read {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (R0 : ∀ f, Finset (Fin (varCount (xa f)) → Bool))
      (b' : (ℕ → ℕ) → ℕ) :
      (∀ f, (varCount (xa f) + 1) * (R0 f).card + b' f ≤ b f) →
      ReadDerived Γ xa b' (fun f => G f \ envClosure Γ (↑(R0 f) : Set (Fin (varCount (xa f)) → Bool))) →
      ReadDerived Γ xa b G

theorem readDerived_mono {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}
    (h : ReadDerived Γ xa b G) :
    ∀ {b2 : (ℕ → ℕ) → ℕ} {G2 : TaskF xa}, (∀ f, b f ≤ b2 f) → (∀ f, G2 f ⊆ G f) → ReadDerived Γ xa b2 G2 := by
  induction h with
  | done hG =>
    intro b2 G2 _ hsub
    exact ReadDerived.done fun f => Set.subset_empty_iff.1 (by simpa [hG f] using hsub f)
  | read R0 b' hcost _ ih =>
    intro b2 G2 hb hsub
    exact ReadDerived.read R0 b' (fun f => le_trans (hcost f) (hb f))
      (ih (fun _ => le_rfl) (fun f => Set.diff_subset_diff_left (hsub f)))

theorem readDerived_union {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b1 b2 : (ℕ → ℕ) → ℕ} {H1 H2 : TaskF xa}
    (h1 : ReadDerived Γ xa b1 H1) (h2 : ReadDerived Γ xa b2 H2) :
    ReadDerived Γ xa (fun f => b1 f + b2 f) (fun f => H1 f ∪ H2 f) := by
  induction h1 with
  | done hG => exact readDerived_mono h2 (fun f => by omega) (fun f => by simp [hG f])
  | read R0 b' hcost _ ih =>
    refine ReadDerived.read R0 (fun f => b' f + b2 f) (fun f => by have := hcost f; omega) ?_
    exact readDerived_mono ih (fun _ => le_rfl) (fun f t ht => by
      obtain ⟨ht, hn⟩ := ht
      rcases ht with h | h
      · exact Or.inl ⟨h, hn⟩
      · exact Or.inr h)

/-- The loop as a theorem: a fold, however it is chosen, whose folded part must
  itself be derived as part of the original task, adds nothing beyond deriving the task. -/
theorem readDerived_of_foldDerived {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}
    (h : FoldDerived Γ xa b G) : ReadDerived Γ xa b G := by
  induction h with
  | done hG => exact ReadDerived.done hG
  | read R0 b' hcost _ ih => exact ReadDerived.read R0 b' hcost ih
  | fold C b1 b2 hb _ _ ih1 ih2 =>
    refine readDerived_mono (readDerived_union ih1 ih2) (fun f => hb f) (fun f t ht => ?_)
    by_cases hc : t ∈ C f
    · exact Or.inl ⟨ht, hc⟩
    · exact Or.inr ⟨ht, hc⟩

theorem foldDerived_of_readDerived {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}
    (h : ReadDerived Γ xa b G) : FoldDerived Γ xa b G := by
  induction h with
  | done hG => exact FoldDerived.done hG
  | read R0 b' hcost _ ih => exact FoldDerived.read R0 b' hcost ih

theorem foldDerived_iff_readDerived {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} :
    FoldDerived Γ xa b G ↔ ReadDerived Γ xa b G :=
  ⟨readDerived_of_foldDerived, foldDerived_of_readDerived⟩

/-- in 3-SAT's environment a derivation of G within b has (m+1)·|G| ≤ b at every datum. -/
theorem readDerived_envOfSat_bound {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}
    (h : ReadDerived envOfSat xa b G) : ∀ f, (varCount (xa f) + 1) * (G f).ncard ≤ b f := by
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
    have h4 := hcost f
    nlinarith

/-- the rule with folds: for a k fixed once, the original task (every candidate whose required 1-bit computation
  remains, `keptCands`) is derived within n^k+k. -/
def OwnKFitF (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ k : ℕ, FoldDerived Γ xa (fun f => polyBound (xa f) k)
    (fun f => (↑(keptCands Γ (varCount (xa f))) : Set (Fin (varCount (xa f)) → Bool)))

theorem foldDerived_envOfSat_le {xa : (ℕ → ℕ) → ℕ} (k : ℕ)
    (h : FoldDerived envOfSat xa (fun f => polyBound (xa f) k)
      (fun f => (↑(keptCands envOfSat (varCount (xa f))) : Set (Fin (varCount (xa f)) → Bool)))) (f : ℕ → ℕ) :
    (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ polyBound (xa f) k := by
  have := readDerived_envOfSat_bound (readDerived_of_foldDerived h) f
  simpa [keptCands_envOfSat, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using this

/-- Computation completed, derived: in 3-SAT the rule with folds holds exactly when (m+1)·2^m is within n^k+k at every datum. -/
theorem ownKFitF_envOfSat_iff (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitF envOfSat xa ↔ ∃ k, ∀ f, (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ polyBound (xa f) k := by
  constructor
  · rintro ⟨k, h⟩; exact ⟨k, foldDerived_envOfSat_le k h⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, FoldDerived.read (fun f => Finset.univ) (fun _ => 0) (fun f => ?_) (FoldDerived.done fun f => ?_)⟩
    · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, add_zero]
      exact hk f
    · simp [keptCands_envOfSat, envClosure_envOfSat]

/-- As the number of distinct variables m grows (n at most polynomial in m),
  no k fixed once meets the rule with folds. -/
theorem ownKFitF_none_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) :
    ¬ OwnKFitF envOfSat xa := by
  rintro ⟨k, hk⟩
  obtain ⟨f, hf⟩ := datum_past_window_of_growing h k
  have := foldDerived_envOfSat_le k hk f
  omega

/-! ### controls -/

theorem ownKFitF_envOfSat_of_bounded {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N) :
    OwnKFitF envOfSat xa := by
  obtain ⟨N, hN⟩ := h
  refine (ownKFitF_envOfSat_iff xa).2 ⟨(N + 1) * 2 ^ N, fun f => ?_⟩
  have hm : varCount (xa f) ≤ N := le_trans (varCount_le_inputLen _) (hN f)
  have h1 : (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ (N + 1) * 2 ^ N :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hm)
  unfold polyBound; omega

/-- environments that keep at most m + 2 candidates (2-SAT and the Schaefer classes): the rule with folds is met. -/
theorem ownKFitF_of_bound {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitF Γ xa := by
  obtain ⟨k₀, hk₀⟩ := firstSteps_fit hΓ
  refine ⟨k₀, FoldDerived.read (fun f => keptCands Γ (varCount (xa f))) (fun _ => 0) (fun f => ?_)
    (FoldDerived.done fun f => Set.diff_eq_empty.2 (subset_envClosure _ _))⟩
  have := hk₀ k₀ le_rfl (xa f)
  rw [firstSteps_eq_card] at this
  omega

/-! ### the two ends -/

def ClayStepsRuleF (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          OwnKFitF Γ (exsData &m (Rew.bShift (w 1)) τ).1) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → OwnKFitF Γ (targetData (w 0)).1)

def ClayDerivesRuleF (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRuleF envOfSat q.val

/-- Both ends stay out of reach under the rules with folds; only hCon. -/
theorem chainF (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesRuleF σ_SAT ∧ ¬ ClayDerivesRuleF (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact ownKFitF_none_of_growing (exsData_growing m _ τ) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact ownKFitF_none_of_growing (targetData_growing (w 0)) (hT Δ w x d hd)

theorem verumF : ClayDerivesRuleF ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

end FoldDerived
end PCNPStep2
