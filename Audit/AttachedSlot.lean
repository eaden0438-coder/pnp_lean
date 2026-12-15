import Audit.TaskLoop
/-! A slot for an attached structure; the compensation task is read off the target.

  This file gives an attached structure a slot in the round state of `TaskLoop`: an arbitrary set A of Boolean operations
  (any arity, any operation at all), acting on candidates alongside the environment's own operations. A is not
  assumed to be a polymorphism of anything and nothing is said about how a shortcut would obtain or use it.

  What is proved:
  * attaching nothing gives back the loop of `TaskLoop` (`ownKFitW_empty`);
  * the task a round must discharge is read off the target only: in 3-SAT's environment it is the compensation task
    `compTask` = every candidate the target requires that the first step did not read, the same at every round
    (`compTask_envOfSat`), and for EVERY attached A the round is open exactly when A's rounds have not covered that
    same task (`roundOpenW_envOfSat_iff`); attaching structure does not change what the target requires;
  * attached operations that only carry one of their candidates over keep the loop, and both ends stay out of
    reach under the rules (`chainW_of_among`);
  * an attached A that does cover the compensation task closes the loop: with A = all Boolean operations, one round
    from the m unit candidates covers it (`roundSetW_all_units`), and the rule with this slot is then met at a k
    fixed once (`ownKFitW_all`). This is a statement about an operation set placed in the slot, not about any
    machine: the operation used for a candidate t writes t itself, so supplying the right one is what a shortcut
    would have to do. Whether a shortcut supplies such a structure is whether the task can be completed; the rules
    do not decide it, and nothing here says either way.
  Consequently the blocking of `chainL` carries over to an attached A exactly when A does not cover the compensation
  task within the window; for arbitrary A it does not go through without excluding the covering ones (see
  AUDIT_attached_slot.md).
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section AttachedSlot

/-- a set of Boolean operations of any arity: the slot for an attached structure. -/
abbrev OpsS := Set (Σ r : ℕ, (Fin r → Bool) → Bool)

variable {n : ℕ}

/-- one round of the environment's own operations together with the attached operations A. -/
def roundStepW (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {t | t ∈ S ∨ ∃ (r : ℕ) (f : (Fin r → Bool) → Bool) (ts : Fin r → Fin n → Bool),
      (ClosedS Γ f ∨ (⟨r, f⟩ : Σ r : ℕ, (Fin r → Bool) → Bool) ∈ A) ∧ (∀ i, ts i ∈ S) ∧
        t = fun j => f (fun i => ts i j)}

def roundSetW (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)) : ℕ → Set (Fin n → Bool)
  | 0 => S
  | i + 1 => roundStepW Γ A (roundSetW Γ A S i)

theorem roundStepW_empty (Γ : LangS) (S : Set (Fin n → Bool)) : roundStepW Γ ∅ S = roundStep Γ S := by
  ext t; simp [roundStepW, roundStep]

theorem roundSetW_empty (Γ : LangS) (S : Set (Fin n → Bool)) (i : ℕ) : roundSetW Γ ∅ S i = roundSet Γ S i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [roundSetW, roundSet, ih, roundStepW_empty]

theorem subset_roundSetW (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)) (i : ℕ) : S ⊆ roundSetW Γ A S i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact fun t ht => Or.inl (ih ht)

/-! ### the round state with an attached structure -/

/-- round i's task at datum x with A attached is open: some candidate the target requires is not obtained, at round
  i, from R0 by the environment's operations and A. -/
def RoundOpenW (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) : Prop :=
  ((↑(keptCands Γ (varCount x)) : Set (Fin (varCount x) → Bool)) \
    roundSetW Γ A (↑R0 : Set (Fin (varCount x) → Bool)) i).Nonempty

open Classical in
noncomputable def roundStepsW (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool))
    (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if (∀ j ≤ i, RoundOpenW Γ A x R0 j) then c i else 0

noncomputable def fitCountW (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (c : ℕ → ℕ) :
    ℕ∞ :=
  (((varCount x + 1) * R0.card : ℕ) : ℕ∞) + ⨆ M : ℕ, ((∑ i ∈ Finset.range M, roundStepsW Γ A x R0 c i : ℕ) : ℕ∞)

/-- rule 1.3 with A attached (same shape as `FitRuleL`). -/
def FitRuleW (Γ : LangS) (A : OpsS) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ f, ∃ (R0 : Finset (Fin (varCount (xa f)) → Bool)) (c : ℕ → ℕ),
    (∀ i, 1 ≤ c i) ∧ fitCountW Γ A (xa f) R0 c ≤ (stepU xa kb f : ℕ∞)

def OwnKFitW (Γ : LangS) (A : OpsS) (xa : (ℕ → ℕ) → ℕ) : Prop := ∃ k : ℕ, FitRuleW Γ A xa (fun _ => k)

/-- the round counts agree whenever the round tasks agree. -/
theorem roundStepsW_congr {Γ : LangS} {A : OpsS} {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} {c : ℕ → ℕ}
    {Γ' : LangS} (h : ∀ j, RoundOpenW Γ A x R0 j ↔ RoundOpenL Γ' x R0 j) (i : ℕ) :
    roundStepsW Γ A x R0 c i = roundStepsL Γ' x R0 c i := by
  unfold roundStepsW roundStepsL
  by_cases hi : ∀ j ≤ i, RoundOpenL Γ' x R0 j
  · rw [if_pos (fun j hj => (h j).2 (hi j hj)), if_pos hi]
  · rw [if_neg (fun hw => hi fun j hj => (h j).1 (hw j hj)), if_neg hi]

theorem roundOpenW_empty (Γ : LangS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) :
    RoundOpenW Γ ∅ x R0 i ↔ RoundOpenL Γ x R0 i := by
  unfold RoundOpenW RoundOpenL; rw [roundSetW_empty]

theorem fitCountW_empty (Γ : LangS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (c : ℕ → ℕ) :
    fitCountW Γ ∅ x R0 c = fitCountL Γ x R0 c := by
  have : ∀ i, roundStepsW Γ ∅ x R0 c i = roundStepsL Γ x R0 c i :=
    roundStepsW_congr fun j => roundOpenW_empty Γ x R0 j
  unfold fitCountW fitCountL; simp only [this]

/-- attaching nothing is the loop of `TaskLoop`. -/
theorem ownKFitW_empty (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : OwnKFitW Γ ∅ xa ↔ OwnKFitL Γ xa := by
  unfold OwnKFitW OwnKFitL FitRuleW FitRuleL; simp only [fitCountW_empty]

/-! ### the compensation task is read off the target, whatever is attached -/

/-- the compensation task at round i: what the target requires and the environment's own operations have not
  given from R0. -/
noncomputable def compTask (Γ : LangS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) : Set (Fin (varCount x) → Bool) :=
  (↑(keptCands Γ (varCount x)) : Set (Fin (varCount x) → Bool)) \ roundSet Γ (↑R0 : Set (Fin (varCount x) → Bool)) i

/-- In 3-SAT's environment the compensation task is every candidate the first
  step did not read, the same at every round. -/
theorem compTask_envOfSat (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) :
    compTask envOfSat x R0 i = (↑(Finset.univ \ R0) : Set (Fin (varCount x) → Bool)) := by
  unfold compTask; rw [keptCands_envOfSat, roundSet_of_among envOfSat_imageAmong]; simp

/-- For EVERY attached A, round i's task in 3-SAT's environment is open
  exactly when A's rounds have not covered the same compensation task (that of round 0). -/
theorem roundOpenW_envOfSat_iff (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) :
    RoundOpenW envOfSat A x R0 i ↔ ¬ compTask envOfSat x R0 0 ⊆ roundSetW envOfSat A ↑R0 i := by
  rw [compTask_envOfSat]
  unfold RoundOpenW; rw [keptCands_envOfSat]
  constructor
  · rintro ⟨t, -, ht⟩ hsub
    by_cases h : t ∈ R0
    · exact ht (subset_roundSetW _ _ _ _ h)
    · exact ht (hsub (by simp [h]))
  · intro h
    obtain ⟨t, -, ht2⟩ := Set.not_subset.1 h
    exact ⟨t, by simp, ht2⟩

/-- the same, for any attached structure and any two rounds: what is to be discharged is one set. -/
theorem compTask_indep (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i i' : ℕ) :
    RoundOpenW envOfSat A x R0 i ↔ ¬ compTask envOfSat x R0 i' ⊆ roundSetW envOfSat A ↑R0 i := by
  rw [roundOpenW_envOfSat_iff, compTask_envOfSat, compTask_envOfSat]

/-! ### attached operations that carry one candidate over keep the loop -/

/-- every attached operation, acting on candidates, returns one of the candidates it is given. -/
def AmongOps (A : OpsS) : Prop :=
  ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), (⟨r, f⟩ : Σ r : ℕ, (Fin r → Bool) → Bool) ∈ A →
    ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i

theorem amongOps_empty : AmongOps ∅ := fun _ _ h => h.elim

theorem roundStepW_envOfSat_of_among {A : OpsS} (hA : AmongOps A) (S : Set (Fin n → Bool)) :
    roundStepW envOfSat A S = S := by
  ext t; constructor
  · rintro (h1 | ⟨r, f, ts, hf, hts, rfl⟩)
    · exact h1
    · obtain ⟨i, hi⟩ : ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i := by
        rcases hf with hf | hf
        · exact envOfSat_imageAmong r f hf
        · exact hA r f hf
      rw [show (fun j => f (fun i => ts i j)) = colApply f ts from rfl, hi n ts]; exact hts i
  · exact Or.inl

theorem roundSetW_envOfSat_of_among {A : OpsS} (hA : AmongOps A) (S : Set (Fin n → Bool)) (i : ℕ) :
    roundSetW envOfSat A S i = S := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [roundSetW, ih, roundStepW_envOfSat_of_among hA]

theorem roundOpenW_envOfSat_of_among {A : OpsS} (hA : AmongOps A) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool))
    (i : ℕ) : RoundOpenW envOfSat A x R0 i ↔ RoundOpenL envOfSat x R0 i := by
  unfold RoundOpenW RoundOpenL; rw [roundSetW_envOfSat_of_among hA, roundSet_of_among envOfSat_imageAmong]

theorem ownKFitW_envOfSat_of_among {A : OpsS} (hA : AmongOps A) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitW envOfSat A xa ↔ OwnKFitL envOfSat xa := by
  have hs : ∀ x R0 c i, roundStepsW envOfSat A x R0 c i = roundStepsL envOfSat x R0 c i := fun x R0 c i =>
    roundStepsW_congr (fun j => roundOpenW_envOfSat_of_among hA x R0 j) i
  have hc : ∀ x R0 c, fitCountW envOfSat A x R0 c = fitCountL envOfSat x R0 c := fun x R0 c => by
    unfold fitCountW fitCountL; simp only [hs]
  unfold OwnKFitW OwnKFitL FitRuleW FitRuleL; simp only [hc]

/-- the rules at both ends with A attached (same step shapes as `ClayStepsRuleL`). -/
def ClayStepsRuleW (Γ : LangS) (A : OpsS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          OwnKFitW Γ A (exsData &m (Rew.bShift (w 1)) τ).1) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → OwnKFitW Γ A (targetData (w 0)).1)

def ClayDerivesRuleW (A : OpsS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRuleW envOfSat A q.val

/-- With any attached A whose operations carry one candidate over,
  both ends stay out of reach (only hCon); `chainL` is the case A = ∅. -/
theorem chainW_of_among (hCon : Entailment.Consistent 𝗣𝗔) {A : OpsS} (hA : AmongOps A) :
    ¬ ClayDerivesRuleW A σ_SAT ∧ ¬ ClayDerivesRuleW A (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact ownKFitL_none_of_growing (exsData_growing m _ τ)
      ((ownKFitW_envOfSat_of_among hA _).1 (hE Δ w m τ h0 d hd))
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact ownKFitL_none_of_growing (targetData_growing (w 0))
      ((ownKFitW_envOfSat_of_among hA _).1 (hT Δ w x d hd))

/-! ### an attached structure that covers the compensation task closes the loop -/

/-- the m unit candidates. -/
def unitCand {m : ℕ} (j : Fin m) : Fin m → Bool := fun i => decide (i = j)

theorem unitCand_injective {m : ℕ} : Function.Injective (unitCand (m := m)) := by
  intro j j' h
  have := congrFun h j
  simp [unitCand] at this
  exact this

/-- with every Boolean operation attached, one round from the unit candidates gives every candidate (the operation
  used for a candidate t writes t itself). -/
theorem roundSetW_all_units (Γ : LangS) (m : ℕ) :
    roundSetW Γ Set.univ (Set.range (unitCand (m := m))) 1 = Set.univ := by
  classical
  ext t
  simp only [Set.mem_univ, iff_true]
  refine Or.inr ⟨m, fun v => decide (∃ j, unitCand j = v ∧ t j = true), unitCand, Or.inr trivial,
    fun i => ⟨i, rfl⟩, ?_⟩
  funext j
  have hcol : (fun i => unitCand i j) = unitCand j := by
    funext i; unfold unitCand
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  simp only [hcol]
  cases h : t j
  · simp only [Bool.false_eq, decide_eq_false_iff_not, not_exists, not_and]
    intro j' hj' ht; rw [unitCand_injective hj'] at ht; rw [h] at ht; exact Bool.false_ne_true ht
  · exact (decide_eq_true ⟨j, rfl, h⟩).symm

/-- the same as a statement on the round state: with every Boolean operation attached and R0 the unit candidates,
  round 1's task is closed in any environment. -/
theorem roundOpenW_all_units_one (Γ : LangS) (x : ℕ) :
    ¬ RoundOpenW Γ Set.univ x (Finset.univ.image (unitCand (m := varCount x))) 1 := by
  rintro ⟨t, -, ht⟩
  apply ht
  have : (↑(Finset.univ.image (unitCand (m := varCount x))) : Set (Fin (varCount x) → Bool)) =
      Set.range unitCand := by ext; simp
  rw [this, roundSetW_all_units]; trivial

/-- with every Boolean operation placed in the slot, the rule is met at a k fixed once, for every datum family.
  This is about the slot, not about machines: it shows the slot cannot be left free if the blocking is to carry
  over (see AUDIT_attached_slot.md). -/
theorem ownKFitW_all (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : OwnKFitW Γ Set.univ xa := by
  refine ⟨3, fun f => ⟨Finset.univ.image (unitCand (m := varCount (xa f))), fun _ => 1, fun _ => le_rfl, ?_⟩⟩
  set x := xa f
  set R0 := Finset.univ.image (unitCand (m := varCount x))
  have hcard : R0.card = varCount x := by
    rw [Finset.card_image_of_injective _ unitCand_injective]; simp
  have hz : ∀ i, 1 ≤ i → roundStepsW Γ Set.univ x R0 (fun _ => 1) i = 0 := fun i hi => by
    unfold roundStepsW
    rw [if_neg (fun hall => roundOpenW_all_units_one Γ x (hall 1 hi))]
  have hsum : ∀ M, ∑ i ∈ Finset.range M, roundStepsW Γ Set.univ x R0 (fun _ => 1) i ≤ 1 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        unfold roundStepsW; split_ifs <;> simp
      · rw [hz M hM]; simpa using ih
  have hsup : (⨆ M : ℕ, ((∑ i ∈ Finset.range M, roundStepsW Γ Set.univ x R0 (fun _ => 1) i : ℕ) : ℕ∞)) ≤ 1 :=
    iSup_le fun M => by exact_mod_cast hsum M
  have hm : varCount x ≤ inputLen x := varCount_le_inputLen x
  have hpoly : (varCount x + 1) * varCount x + 1 ≤ inputLen x ^ 3 + 3 := by
    have h1 : (varCount x + 1) * varCount x ≤ (inputLen x + 1) * inputLen x := Nat.mul_le_mul (by omega) hm
    have h2 : (inputLen x + 1) * inputLen x ≤ inputLen x ^ 3 + 2 := by
      rcases Nat.lt_or_ge (inputLen x) 2 with h | h
      · interval_cases (inputLen x) <;> norm_num
      · have h3 : inputLen x ^ 3 = inputLen x * inputLen x * inputLen x := by ring
        rw [h3]; nlinarith [Nat.mul_le_mul_left (inputLen x * inputLen x) h]
    omega
  unfold fitCountW
  rw [hcard]
  calc (((varCount x + 1) * varCount x : ℕ) : ℕ∞) +
        ⨆ M : ℕ, ((∑ i ∈ Finset.range M, roundStepsW Γ Set.univ x R0 (fun _ => 1) i : ℕ) : ℕ∞)
      ≤ (((varCount x + 1) * varCount x : ℕ) : ℕ∞) + 1 := add_le_add le_rfl hsup
    _ ≤ (stepU xa (fun _ => 3) f : ℕ∞) := by
        unfold stepU polyBound; exact_mod_cast hpoly

/-- where the blocking of `chainL` stops carrying over: at exactly the growing data its two ends use, the step
  `¬ OwnKFitW envOfSat A _` (the generalisation of `ownKFitL_none_of_growing`) does not hold for A = every Boolean
  operation. So a successor of `chainL` for arbitrary A needs a hypothesis on A (as `AmongOps` in
  `chainW_of_among`) that excludes structures covering the compensation task within the window. This is not a
  statement that any machine supplies such a structure. -/
theorem blocking_needs_exclusion (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ k1 : SyntacticTerm ℒₒᵣ) :
    ((∃ d, ∀ M, ∃ f, M ≤ varCount ((exsData &m k0 τ).1 f) ∧
        inputLen ((exsData &m k0 τ).1 f) ≤ (varCount ((exsData &m k0 τ).1 f) + 1) ^ d) ∧
      ¬ OwnKFitW envOfSat ∅ (exsData &m k0 τ).1 ∧ OwnKFitW envOfSat Set.univ (exsData &m k0 τ).1) ∧
    ((∃ d, ∀ M, ∃ f, M ≤ varCount ((targetData k1).1 f) ∧
        inputLen ((targetData k1).1 f) ≤ (varCount ((targetData k1).1 f) + 1) ^ d) ∧
      ¬ OwnKFitW envOfSat ∅ (targetData k1).1 ∧ OwnKFitW envOfSat Set.univ (targetData k1).1) :=
  ⟨⟨exsData_growing m k0 τ, fun h => ownKFitL_none_of_growing (exsData_growing m k0 τ) ((ownKFitW_empty _ _).1 h),
      ownKFitW_all _ _⟩,
    ⟨targetData_growing k1, fun h => ownKFitL_none_of_growing (targetData_growing k1) ((ownKFitW_empty _ _).1 h),
      ownKFitW_all _ _⟩⟩

end AttachedSlot
end PCNPStep2
