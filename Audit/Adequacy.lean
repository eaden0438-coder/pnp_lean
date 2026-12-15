import Audit.RunPremiseRemoved
/-! stage B: adequacy of the
  definitional choices.
  (B1, B5) the window clauses of `ClayStepsRuleM` are, on official objects, Clay 1.3's ∃k (fixed once) over the step
  count of rule 1.1/1.2 (`fitSteps`, `Env.tM`) against n^k + k (`polyBound`), at every datum of ℕ.
  (B2) `Clo` is the standard closure (least superset closed under the environment's operations); `keptCands` is a
  least settling set: every settling set is at least as large, all least ones have the same size, and the first
  step's count depends only on that size; at 3-SAT the settling set is unique (all of {0,1}^m).
  (B3) the clauses depend on the step's data only through their range, and both data take every natural number.
  (B4) the candidate encoding: any injective fixed-width bit encoding of {0,1}^m has width ≥ m, and cslib's
  `encFintype` has width m. Not in the default build. -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section Adequacy

/-! ### B2: Clo, settling sets, keptCands -/

theorem clo_closedSet (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) : ClosedSet Γ {t | Clo Γ B t} :=
  fun _ f s hf hs => Clo.op f s hf hs

/-- `Clo` is the standard closure: the least set containing B and closed under every operation of Γ. -/
theorem clo_iff_closure (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) (t : Fin m → Bool) :
    Clo Γ B t ↔ ∀ S : Set (Fin m → Bool), B ⊆ S → ClosedSet Γ S → t ∈ S := by
  constructor
  · intro h S hB hS
    induction h with
    | base ht => exact hB ht
    | op f s hf _ ih => exact hS _ f s hf ih
  · intro h; exact h {t | Clo Γ B t} (fun _ ht => Clo.base ht) (clo_closedSet Γ B)

/-! (`SettlesAt` and `coversSet_univ_iff` moved to Audit/RulesM.lean, where the task's cell count is
  defined from them; `kept_settlesAt` likewise.) -/

/-- keptCands is a least settling set. -/
theorem kept_least (Γ : LangS) {m : ℕ} {B : Finset (Fin m → Bool)} (h : SettlesAt Γ B) :
    (keptCands Γ m).card ≤ B.card :=
  coverCard_le Γ ((coversSet_univ_iff Γ B).2 h)

/-- invariance under the choice: every least settling set has keptCands' size. -/
theorem least_settling_card (Γ : LangS) {m : ℕ} (B : Finset (Fin m → Bool)) (hB : SettlesAt Γ B)
    (hmin : ∀ B' : Finset (Fin m → Bool), SettlesAt Γ B' → B.card ≤ B'.card) :
    B.card = (keptCands Γ m).card :=
  le_antisymm (hmin _ (kept_settlesAt Γ m)) (kept_least Γ hB)

/-- the first step's count depends on keptCands only through its size, which is the least settling size. -/
theorem firstSteps_least (Γ : LangS) (x : ℕ) (B : Finset (Fin (varCount x) → Bool)) (hB : SettlesAt Γ B)
    (hmin : ∀ B' : Finset (Fin (varCount x) → Bool), SettlesAt Γ B' → B.card ≤ B'.card) :
    firstSteps Γ x = (varCount x + 1) * B.card := by
  rw [firstSteps_eq_card, least_settling_card Γ B hB hmin]

/-- at 3-SAT's environment the settling set is unique: only all of {0,1}^m settles. -/
theorem envOfSat_settles_unique {m : ℕ} (B : Finset (Fin m → Bool)) (h : SettlesAt envOfSat B) :
    B = Finset.univ := by
  have := kept_least envOfSat h
  rw [keptCands_envOfSat] at this
  exact Finset.eq_univ_of_card B (le_antisymm (Finset.card_le_univ B) this)

/-! ### B3: the step's data -/

theorem ownKFit_onto_iff (Γ : LangS) {xa : (ℕ → ℕ) → ℕ} (h : ∀ x, ∃ f, xa f = x) :
    OwnKFit Γ xa ↔ ∃ k : ℕ, ∀ x, firstSteps Γ x ≤ polyBound x k := by
  rw [ownKFit_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, fun x => ?_⟩; obtain ⟨f, rfl⟩ := h x; exact hk f
  · rintro ⟨k, hk⟩; exact ⟨k, fun f => hk _⟩

/-- the clauses depend on the data only through their range. -/
theorem ownKFit_range (Γ : LangS) {xa xa' : (ℕ → ℕ) → ℕ} (h : Set.range xa = Set.range xa') :
    OwnKFit Γ xa ↔ OwnKFit Γ xa' := by
  simp only [ownKFit_iff]
  have e : ∀ k, (∀ f, firstSteps Γ (xa f) ≤ polyBound (xa f) k) ↔
      (∀ f, firstSteps Γ (xa' f) ≤ polyBound (xa' f) k) := by
    intro k
    constructor
    · intro hk f; obtain ⟨g, hg⟩ := (h.symm ▸ Set.mem_range_self f : xa' f ∈ Set.range xa); rw [← hg]; exact hk g
    · intro hk f; obtain ⟨g, hg⟩ := (h ▸ Set.mem_range_self f : xa f ∈ Set.range xa'); rw [← hg]; exact hk g
  simp only [e]

/-- the delivery step's datum is the value of its variable m; the target step's datum is the value of the bound
  variable; both take every natural number. -/
theorem stepData_values (m : ℕ) (b : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) (k0 : SyntacticTerm ℒₒᵣ) :
    (∀ f, (exsData &m b τ).1 f = f m) ∧ (∀ f, (targetData k0).1 f = f 0) ∧
      Set.range (exsData &m b τ).1 = Set.univ ∧ Set.range (targetData k0).1 = Set.univ := by
  refine ⟨fun f => by simp [exsData], fun f => rfl, ?_, ?_⟩
  · exact Set.eq_univ_of_forall fun x => exsData_onto m b τ x
  · exact Set.eq_univ_of_forall fun x => targetData_onto k0 x

/-! ### B1, B5: the clauses of ClayStepsRuleM on official objects -/

/-- each window clause of `ClayStepsRuleM` (delivery step and target step) is Clay 1.3's ∃k, fixed once, over every
  datum x: the fitting computation's step count (rules 1.2, 1.1 on `Env.TuringMachine`) on x's Cook input is at most
  |w|^k + k. -/
theorem clauses_official (Γ : LangS) (m : ℕ) (b : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ)
    (k0 : SyntacticTerm ℒₒᵣ) :
    (OwnKFit Γ (exsData &m b τ).1 ↔ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps Γ x) ≤
      (((envInput x).length ^ k + k : ℕ) : ℕ∞)) ∧
    (OwnKFit Γ (targetData k0).1 ↔ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps Γ x) ≤
      (((envInput x).length ^ k + k : ℕ) : ℕ∞)) := by
  have e : (∃ k : ℕ, ∀ x, firstSteps Γ x ≤ polyBound x k) ↔ ∃ k : ℕ, ∀ x,
      fitSteps Bool (envInput x) (firstSteps Γ x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞) := by
    simp only [fitSteps_eq, polyBound, inputLen_eq_envInput, Nat.cast_le]
  exact ⟨(ownKFit_onto_iff Γ (exsData_onto m b τ)).trans e, (ownKFit_onto_iff Γ (targetData_onto k0)).trans e⟩

/-! ### B4: the candidate encoding -/

/-- any injective encoding of {0,1}^m into bit strings of one fixed width L has L ≥ m. -/
theorem fixed_width_ge {m L : ℕ} (e : (Fin m → Bool) → List Bool) (he : Function.Injective e)
    (hL : ∀ t, (e t).length = L) : m ≤ L := by
  let g : (Fin m → Bool) → List.Vector Bool L := fun t => ⟨e t, hL t⟩
  have hinj : Function.Injective g := fun a b h => he (congrArg Subtype.val h)
  have := Fintype.card_le_of_injective g hinj
  rw [card_vector] at this
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this

/-- cslib's encoding of a candidate has width exactly m, the least possible. -/
theorem encFintype_width_least (m : ℕ) :
    (∀ t : Fin m → Bool, (Encoding.encFintype (Fin m → Bool) t).length = m) ∧
    ∀ (L : ℕ) (e : (Fin m → Bool) → List Bool), Function.Injective e → (∀ t, (e t).length = L) → m ≤ L :=
  ⟨fun t => encFintype_cand_length t, fun _ e he hL => fixed_width_ge e he hL⟩

end Adequacy
end PCNPStep2
