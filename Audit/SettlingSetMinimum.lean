import Audit.Adequacy
/-! The task's cells as a minimum over settling sets; the new definitions, displayed.
  
  
  
  The direction is: reaching the target ⇒ the task is completed. The cell counts here (firstSteps, taskCells, fitSteps)
  are the task's size only; writing those cells is not reaching the end (in 3-SAT each round hands the same task to the
  next round). Nothing here says what a machine writes.
  (1) the task's cells: the minimum over settling sets of (m+1)·|R| (`firstSteps` is now defined so, in RulesM).
  (2) keptCands without `Classical.choose` (RulesM: the first least set in a fixed order); every count depends only on
      the least settling size `settleCard`; at 3-SAT the settling set is unique.
  (3) σ_SAT's syntax: the prefix shape ∃e ∃k ∀x ∃t (P ⋏ (A 🡘 S)) and its components are unique; targetData and exsData
      are what the shape yields.
  reaching the target ⇒ the task read from the shape is completed at the machine's own k; premise-free, it
      says only what the end is, not whether it can be reached.
  (4) any injective bit encoding of {0,1}^m has a code of length ≥ m; cslib's encFintype attains max length m.
  (a) rule 1.1 on cslib's single-tape TM (official `output_length_le_input_length_add_time`).
  (b) the cut-free PA framework: sound (gives PA ⊢ φ), ranges over every cut-free PA proof, every PA proof has one;
      NO equivalence with PA provability is claimed. Not in the default build. -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section SettlingSetMinimum

/-! ### (1) the task's cells, (2) only the least settling size -/

theorem firstSteps_min (Γ : LangS) (x : ℕ) :
    firstSteps Γ x = sInf {c | ∃ R : Finset (Fin (varCount x) → Bool), SettlesAt Γ R ∧ c = (varCount x + 1) * R.card} := by
  simp only [firstSteps, taskCells, sum_candTotalCells]

theorem firstSteps_settle (Γ : LangS) (x : ℕ) : firstSteps Γ x = (varCount x + 1) * settleCard Γ (varCount x) :=
  taskCells_eq Γ x

theorem lossAt_settle (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ) :
    lossAt Γ xa kb f i = (varCount (xa f) + 1) * settleCard Γ (varCount (xa f)) - stepU xa kb f := by
  unfold lossAt; rw [roundCells_settle]

theorem settleCard_envOfSat (m : ℕ) : settleCard envOfSat m = 2 ^ m := by
  rw [settleCard_eq, keptCands_envOfSat]; simp

theorem settleCard_le_settling (Γ : LangS) {m : ℕ} {B : Finset (Fin m → Bool)} (h : SettlesAt Γ B) :
    settleCard Γ m ≤ B.card := by
  rw [settleCard_eq]; exact kept_card_le_settling Γ h

/-- keptCands is a least settling set, and the first one in the fixed order `candKey` (so it is determined; no choice
  function is used). -/
theorem keptCands_canonical (Γ : LangS) (m : ℕ) :
    SettlesAt Γ (keptCands Γ m) ∧ (keptCands Γ m).card = settleCard Γ m ∧
      ∀ B ∈ leastSets Γ (Finset.univ : Finset (Fin m → Bool)), candKey (keptCands Γ m) ≤ candKey B := by
  refine ⟨kept_settlesAt Γ m, (settleCard_eq Γ m).symm, fun B hB => ?_⟩
  have e : candKey (keptCands Γ m) = ((leastSets Γ (Finset.univ : Finset (Fin m → Bool))).image candKey).min'
      ((leastSets_nonempty Γ _).image _) := by
    have key : ∀ M : Colex (Finset (Lex (Fin m → Bool))), candKey ((ofColex M).map ofLex.toEmbedding) = M := by
      intro M
      unfold candKey
      rw [Finset.map_map]
      have : (ofLex.toEmbedding.trans toLex.toEmbedding : Lex (Fin m → Bool) ↪ Lex (Fin m → Bool)) =
          Function.Embedding.refl _ := by ext; rfl
      rw [this, Finset.map_refl]; rfl
    exact key _
  rw [e]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hB)

/-! ### (3) σ_SAT's prefix shape -/

theorem subst_inj_of_inv {n k : ℕ} {φ ψ : Semiformula ℒₒᵣ Empty n} (v : Fin n → Semiterm ℒₒᵣ Empty k)
    (w : Fin k → Semiterm ℒₒᵣ Empty n) (hw : ∀ i, Rew.subst w (v i) = #i)
    (h : (Rew.subst v ▹ φ) = (Rew.subst v ▹ ψ)) : φ = ψ := by
  have e : ∀ χ : Semiformula ℒₒᵣ Empty n, Rew.subst w ▹ (Rew.subst v ▹ χ) = χ := by
    intro χ
    rw [← TransitiveRewriting.comp_app, Rew.subst_comp_subst]
    have : (Rew.subst w ∘ v) = Semiterm.bvar := funext hw
    rw [this, Rew.subst_eq_id]; simp
  rw [← e φ, ← e ψ, h]

/-- the prefix shape of an arithmetic sentence: ∃e ∃k ∀x ∃t (P(t,x,k) ⋏ (A(e,x,t) 🡘 S(x))). -/
def PrefixShape (φ : ArithmeticSentence) (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1) : Prop :=
  φ = ∃¹ ∃¹ ∀¹ ∃¹ accessMatrix P A S

theorem σ_SAT_shape : PrefixShape σ_SAT polyBoundGraph acceptsWithinFormula satFormula := rfl

theorem shape_unique {P A : ArithmeticSemisentence 3} {S : ArithmeticSemisentence 1}
    (h : PrefixShape σ_SAT P A S) : P = polyBoundGraph ∧ A = acceptsWithinFormula ∧ S = satFormula := by
  unfold PrefixShape σ_SAT at h
  simp only [σ_SAT_matrix_access, accessMatrix] at h
  injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h
  injection h with _ hP hR
  unfold LogicalConnective.iff at hR
  injection hR with _ h1 h2
  rw [Semiformula.imp_inj] at h1
  obtain ⟨h1a, h1b⟩ := h1
  refine ⟨?_, ?_, ?_⟩
  · exact (subst_inj_of_inv ![#0, #1, #2] ![#0, #1, #2, #0] (by intro i; fin_cases i <;> rfl) hP).symm
  · exact (subst_inj_of_inv ![#3, #1, #0] ![#2, #1, #0, #0] (by intro i; fin_cases i <;> rfl) h1a).symm
  · exact (subst_inj_of_inv ![#1] ![#0, #0, #0, #0] (by intro i; fin_cases i <;> rfl) h1b).symm

/-- the t that the shape's P assigns to (x, k): the least t with P(t, x, k). -/
noncomputable def readT (P : ArithmeticSemisentence 3) (x k : ℕ) : ℕ := sInf {t | P.Evalb (t :> ![x, k])}

theorem readT_poly (x k : ℕ) : readT polyBoundGraph x k = polyBound x k := by
  unfold readT
  have : {t | polyBoundGraph.Evalb (t :> ![x, k])} = {polyBound x k} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, polyBoundGraph_eq]
  rw [this, csInf_singleton]

/-- the target step's data read off the shape: the datum is the ∀x variable, k the step's k term, t what P assigns. -/
noncomputable def shapeTargetData (P : ArithmeticSemisentence 3) (k0 : SyntacticTerm ℒₒᵣ) :
    ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) :=
  let kb := fun f : ℕ → ℕ => Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (fun i => f (i + 1)) k0
  (fun f => f 0, kb, fun f => readT P (f 0) (kb f))

theorem targetData_from_shape {P A : ArithmeticSemisentence 3} {S : ArithmeticSemisentence 1}
    (hs : PrefixShape σ_SAT P A S) (k0 : SyntacticTerm ℒₒᵣ) : targetData k0 = shapeTargetData P k0 := by
  obtain ⟨rfl, -, -⟩ := shape_unique hs
  simp only [targetData, shapeTargetData, readT_poly]

/-- the delivery step's data read off the shape's step formula `accessForm P A S w τ`: x is w 0, k is w 1, t is τ. -/
noncomputable def accessRead (w : Fin 3 → SyntacticTerm ℒₒᵣ) (τ : SyntacticTerm ℒₒᵣ) :
    ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) :=
  (fun f => Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0),
   fun f => Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1),
   fun f => Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ)

theorem exsData_from_shape (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (hm : w 0 = &m) (τ : SyntacticTerm ℒₒᵣ) :
    exsData &m (Rew.bShift (w 1)) τ = accessRead w τ := by
  simp only [exsData, accessRead, hm]
  refine Prod.ext (funext fun f => by simp) (Prod.ext (funext fun f => ?_) rfl)
  show Semiterm.val (s := Arithmetic.standardModel ℕ) _ f (Rew.bShift (w 1)) =
    Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)
  rw [Semiterm.val_bShift']
  rw [show (fun x : Fin 0 => ![Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ] x.succ) = ![] from funext fun i => i.elim0]

/-! ### reaching the target ⇒ the task is completed -/

/-- the task read off a prefix shape (P, A, S) at machine e and its own k (k fixed once, Clay 1.3): at every datum x
  the shape's matrix holds at the t that P assigns. -/
def ShapeTaskDone (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1) (e k : ℕ) : Prop :=
  ∀ x, (accessMatrix P A S).Evalb (readT P x k :> x :> k :> e :> finZeroElim)

/-- σ_SAT's task at (e, k) is completed exactly when e decides SatNat within |x|^k + k at every datum. -/
theorem shapeTaskDone_iff (e k : ℕ) {P A : ArithmeticSemisentence 3} {S : ArithmeticSemisentence 1}
    (hs : PrefixShape σ_SAT P A S) :
    ShapeTaskDone P A S e k ↔ ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x := by
  obtain ⟨rfl, rfl, rfl⟩ := shape_unique hs
  unfold ShapeTaskDone
  simp only [← σ_SAT_matrix_access, readT_poly, σ_SAT_matrix_spec, true_and]

/-- premise-free: reaching the target at machine e and its own k ⇒ the task read from σ_SAT's syntax is
  completed at that k. It says what the end is, not whether it can be reached. -/
theorem reach_target_done (e k : ℕ) (h : ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x)
    {P A : ArithmeticSemisentence 3} {S : ArithmeticSemisentence 1} (hs : PrefixShape σ_SAT P A S) :
    ShapeTaskDone P A S e k :=
  (shapeTaskDone_iff e k hs).2 h

/-- the same from Clay's statement: if ClayPVersusNP, some machine and its own k complete the task. -/
theorem clay_reach_done (h : Millennium.ClayPVersusNP) : ∃ e k : ℕ, ∀ (P A : ArithmeticSemisentence 3)
    (S : ArithmeticSemisentence 1), PrefixShape σ_SAT P A S → ShapeTaskDone P A S e k := by
  obtain ⟨e, k, hk⟩ := SAT_mem_P_iff_exists_acceptsWithin_polyBound.1 (SAT_mem_P_iff_ClayPVersusNP.2 h)
  exact ⟨e, k, fun _ _ _ hs => reach_target_done e k hk hs⟩

/-! ### (4) variable-width encodings -/

theorem sum_two_pow_lt (m : ℕ) : ∑ i : Fin m, 2 ^ (i : ℕ) < 2 ^ m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) m]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- pigeonhole: any injective map {0,1}^m → bit strings has a code of length ≥ m. -/
theorem exists_long_code {m : ℕ} (e : (Fin m → Bool) → List Bool) (he : Function.Injective e) :
    ∃ t, m ≤ (e t).length := by
  by_contra hc
  push Not at hc
  let g : (Fin m → Bool) → Σ i : Fin m, List.Vector Bool i := fun t => ⟨⟨(e t).length, hc t⟩, ⟨e t, rfl⟩⟩
  have hg : Function.Injective g := fun a b h => he (congrArg (fun p : Σ i : Fin m, List.Vector Bool i => p.2.1) h)
  have := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_sigma, card_vector, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin] at this
  have := sum_two_pow_lt m
  omega

/-- cslib's encoding attains the least possible maximum length m. -/
theorem encFintype_minmax (m : ℕ) :
    (∀ t : Fin m → Bool, (Encoding.encFintype (Fin m → Bool) t).length = m) ∧
    ∀ e : (Fin m → Bool) → List Bool, Function.Injective e → ∃ t, m ≤ (e t).length :=
  ⟨fun t => encFintype_cand_length t, fun e he => exists_long_code e he⟩

/-! ### (a) rule 1.1 on cslib's official single-tape TM -/

/-- cslib's official bound: output length ≤ max 1 |input| + steps. -/
theorem cslib_cells_le_time {Symbol : Type} [Inhabited Symbol] [Fintype Symbol] (tm : Turing.SingleTapeTM Symbol)
    (l l' : List Symbol) (t C : ℕ) (h : tm.OutputsWithinTime l l' t) (hC : max 1 l.length + C ≤ l'.length) :
    C ≤ t := by
  have := Turing.SingleTapeTM.output_length_le_input_length_add_time tm l l' t h
  omega

/-- the task's size on cslib's TM: the least step bound of a cslib computation whose output has C cells beyond its
  input (⊤ if none). -/
noncomputable def fitStepsCslib (Symbol : Type) [Inhabited Symbol] [Fintype Symbol] (l : List Symbol) (C : ℕ) : ℕ∞ :=
  sInf {s | ∃ (tm : Turing.SingleTapeTM Symbol) (l' : List Symbol) (t : ℕ), max 1 l.length + C ≤ l'.length ∧
    tm.OutputsWithinTime l l' t ∧ s = t}

theorem fitStepsCslib_ge {Symbol : Type} [Inhabited Symbol] [Fintype Symbol] (l : List Symbol) (C : ℕ) :
    (C : ℕ∞) ≤ fitStepsCslib Symbol l C := by
  apply le_sInf
  rintro _ ⟨tm, l', t, hC, h, rfl⟩
  exact_mod_cast cslib_cells_le_time tm l l' t C h hC

/-! ### (b) the cut-free PA framework (no equivalence with PA provability is claimed) -/

theorem clayDerivesRuleM_sound {φ : Sentence ℒₒᵣ} (h : ClayDerivesRuleM φ) : 𝗣𝗔 ⊢ φ := by
  obtain ⟨p, -, -⟩ := h; exact ⟨p⟩

theorem clayDerivesRuleM_iff_cutFree (φ : Sentence ℒₒᵣ) :
    ClayDerivesRuleM φ ↔ ∃ q : 𝗣𝗔.Proof φ, LK.Derivation.IsCutFree q.derivation ∧ ClayStepsRuleM envOfSat q := by
  constructor
  · rintro ⟨p, q, hq⟩; exact ⟨q.val, q.property.1, hq⟩
  · rintro ⟨q, hc, hq⟩; exact ⟨q, ⟨q, hc, rfl⟩, hq⟩

theorem provable_cutFree {φ : Sentence ℒₒᵣ} (h : 𝗣𝗔 ⊢ φ) :
    ∃ q : 𝗣𝗔.Proof φ, LK.Derivation.IsCutFree q.derivation := by
  obtain ⟨p⟩ := h; exact ⟨(hauptsatzForm p).val, (hauptsatzForm p).property.1⟩

end SettlingSetMinimum
end PCNPStep2
