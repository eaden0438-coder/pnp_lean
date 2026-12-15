import Audit.RulesM
/-! does the blocking track the ENDPOINT SHAPE or the ENVIRONMENT read off the sentence?
  The rule `ClayDerivesRuleM` (Audit/RulesM, the one rule set of the main line since) is written for σ_SAT
  (its window formulas carry satFormula; its environment is envOfSat). Here the same rule is read off an arbitrary predicate formula ρ (window `accessForm … ρ`, target step
  `negTargetBodyOf ρ`, environment `E ρ`), and tested on the time-hierarchy shape
  ∼σOf ρ = ∀e ∀k ∃x ∀t ¬(t = |x|^k+k ∧ (acceptsWithin e x t ↔ ρ x)). -/
open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Semiformula

namespace PCNPStep2

section Diag

/-- the window matrix with predicate ρ (σ_SAT: ρ = satFormula). -/
noncomputable def matOf (ρ : ArithmeticSemisentence 1) : ArithmeticSemisentence 4 :=
  accessMatrix polyBoundGraph acceptsWithinFormula ρ

/-- ∃e ∃k ∀x ∃t (t = |x|^k+k ∧ (acceptsWithin e x t ↔ ρ x)). -/
noncomputable def σOf (ρ : ArithmeticSemisentence 1) : ArithmeticSentence := ∃¹ ∃¹ ∀¹ ∃¹ matOf ρ

theorem σOf_sat : σOf satFormula = σ_SAT := rfl

lemma σOf_unfold (ρ : ArithmeticSemisentence 1) :
    (σOf ρ : ArithmeticSemisentence 0) = ∃¹ (∃¹ ∀¹ ∃¹ matOf ρ : ArithmeticSemisentence 1) := rfl

noncomputable def negTargetBodyOf (ρ : ArithmeticSemisentence 1) (w : Fin 2 → SyntacticTerm ℒₒᵣ) :
    Semiproposition ℒₒᵣ 1 :=
  (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ (∼(∃¹ matOf ρ) : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 1)

/-- ClayStepsRuleM with the window predicate ρ as a parameter (verbatim otherwise; the same `FitRuleM`). -/
def ClayStepsOf (Γ : LangS) (ρ : ArithmeticSemisentence 1) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula ρ w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          OwnKFit Γ (exsData &m (Rew.bShift (w 1)) τ).1) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBodyOf ρ w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → OwnKFit Γ (targetData (w 0)).1)

/-- ClayDerivesRuleM with the environment read off ρ by the read-off map E. -/
def ClayDerivesOf (E : ArithmeticSemisentence 1 → LangS) (ρ : ArithmeticSemisentence 1) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsOf (E ρ) ρ q.val

/-- faithful generalisation: at ρ = satFormula with E = envOfFormula it IS the main-line rule. -/
theorem clayDerivesOf_sat (φ : Sentence ℒₒᵣ) : ClayDerivesOf envOfFormula satFormula φ ↔ ClayDerivesRuleM φ :=
  Iff.rfl

/-! ### descent for ∼σOf ρ (copy of descent_ne_target with ρ a parameter) -/

def AncNeXOf (ρ : ArithmeticSemisentence 1) (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (∼σOf ρ : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∃¹ ∀¹ ∃¹ matOf ρ) : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∀¹ ∃¹ matOf ρ) : ArithmeticSemisentence 2) : Proposition ℒₒᵣ))

def StopNeXOf (ρ : ArithmeticSemisentence 1) (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ w : Fin 2 → SyntacticTerm ℒₒᵣ, ψ = negTargetBodyOf ρ w

theorem ancNeXOf_moves (ρ : ArithmeticSemisentence 1) :
    (∀ θ, AncNeXOf ρ θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncNeXOf ρ θ → AncNeXOf ρ (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNeXOf ρ (∃¹ ψ) → StopNeXOf ρ ψ ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncNeXOf ρ (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNeXOf ρ (∀¹ ψ) → False ∨ AncNeXOf ρ (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · right; rw [σOf_unfold, embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_neg_all]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr ⟨_, app_embSubsts Rew.shift w _⟩)
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σOf_unfold, embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_all] at h
      injection h with h0 h'
      left; subst h'
      exact ⟨w, rfl⟩
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σOf_unfold, embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.free _ _⟩)
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inr ⟨_, app_embSubsts Rew.free _ _⟩)
    · rw [embSubsts_neg_all] at h; simp at h

/-- every cut-free proof of ∼σOf ρ has the ∃x step negating the target (hCon). -/
theorem descent_ne_targetOf (ρ : ArithmeticSemisentence 1) (hCon : Entailment.Consistent 𝗣𝗔)
    (p : 𝗣𝗔.Proof (∼σOf ρ)) (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
      (d : ⊢ᴸᴷ¹ Γ + ⦃(negTargetBodyOf ρ w)/[x]⦄), StepOf (LK.Derivation.exs d) p.derivation := by
  classical
  obtain ⟨hq, hsh, hex, hal⟩ := ancNeXOf_moves ρ
  rcases family_or_drop (AncNeXOf ρ) (StopNeXOf ρ) (fun _ => False) hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃∼σOf ρ⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, ⟨w, rfl⟩, hs⟩ | ⟨Δ, ψ, s, hF, hs⟩ | ⟨e⟩
  · exact ⟨Δ, w, t, s, hs⟩
  · exact hF.elim
  · exact (not_drop_family hCon p (AncNeXOf ρ) (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim

/-! ### the diagonal predicate (time-hierarchy shape) -/

/-- D(x): machine x does not accept its own code within |x|^x + x steps (superpolynomial clock). -/
noncomputable def ρDiag : ArithmeticSemisentence 1 :=
  ∃¹ (polyBoundGraph /[#0, #1, #1] ⋏ ∼(acceptsWithinFormula /[#1, #1, #0]))

theorem decode7 : decode (α := List Bool) 7 = none := by
  show Encodable.decodeList 7 = none
  rw [show (7:ℕ) = Nat.pair 2 0 + 1 by simp [Nat.pair], Encodable.decodeList]
  have h2 : decode (α := Bool) 2 = none := rfl
  simp [Nat.unpair_pair, h2]; rfl

lemma ρDiag_spec (x : ℕ) : ρDiag.Evalb ![x] ↔ ¬ acceptsWithin x x (polyBound x x) := by
  unfold ρDiag
  have hb : ∀ t : ℕ, (polyBoundGraph /[#0, #1, #1]).Evalb (t :> ![x]) ↔ t = polyBound x x := by
    intro t
    rw [← polyBoundGraph_eq]
    simp [Semiformula.eval_substs]
  have ha : ∀ t : ℕ, (acceptsWithinFormula /[#1, #1, #0]).Evalb (t :> ![x]) ↔ acceptsWithin x x t := by
    intro t
    rw [← acceptsWithinFormula_spec]
    simp [Semiformula.eval_substs]
  simp [hb, ha]

/-- the window matrix read in ℕ. -/
lemma matOf_spec (ρ : ArithmeticSemisentence 1) (t x k e : ℕ) :
    (matOf ρ).Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x t ↔ ρ.Evalb ![x]) := by
  unfold matOf accessMatrix
  simp [Semiformula.eval_substs]
  exact and_congr (polyBoundGraph_eq t x k) (iff_congr (acceptsWithinFormula_spec e x t) Iff.rfl)

/-- σOf ρ says: some machine e and degree k decide ρ within |x|^k+k (Clay 1.3 shape); ∼σOf ρ is the
  time-hierarchy endpoint “ρ is not accepted by any TM with T_M(n) ≤ n^k+k”. -/
theorem models_σOf (ρ : ArithmeticSemisentence 1) :
    ℕ↓[ℒₒᵣ] ⊧ σOf ρ ↔ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ ρ.Evalb ![x] := by
  rw [models_iff]
  unfold σOf
  simp only [eval_ex, eval_all]
  refine exists_congr fun e => exists_congr fun k => forall_congr' fun x => ?_
  constructor
  · rintro ⟨t, ht⟩
    have h := (matOf_spec ρ t x k e).mp ht
    exact h.1 ▸ h.2
  · intro h
    exact ⟨polyBound x k, (matOf_spec ρ (polyBound x k) x k e).mpr ⟨rfl, h⟩⟩

/-- D is not a CSP predicate: no SAT(Γ) presents it (at x = 7, which decodes to no bit string). -/
theorem ρDiag_unpresented : ∀ Γ : LangS, ¬ ∀ x, ρDiag.Evalb ![x] ↔ SATΓ Γ x := by
  intro Γ h
  have hD : ρDiag.Evalb ![7] := by
    rw [ρDiag_spec]
    unfold acceptsWithin
    rw [decode7]
    cases decode (α := Turing.MultiTapeTM.Universal.Desc) 7 <;> simp
  obtain ⟨w, hw, -⟩ := (h 7).1 hD
  rw [decode7] at hw
  cases hw

/-! ### (1) with the Defs read-off `envOfFormula`: an unpresented predicate reads off the FULL language -/

theorem envOfFormula_unpresented {ρ : ArithmeticSemisentence 1} (h : ∀ Γ : LangS, ¬ ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) :
    envOfFormula ρ = Set.univ :=
  Set.eq_univ_of_forall fun _ Γ hΓ => (h Γ hΓ).elim

theorem univ_onlyProjections : OnlyProjectionsS (Set.univ : LangS) :=
  onlyProjectionsS_mono (Set.subset_univ _) envOfSat_only

/-- the full language merges no candidates (its operations are projections). -/
theorem univ_no_merge : ¬ SpaceMerges (Set.univ : LangS) := by
  rintro ⟨r, f, hf, hm⟩
  obtain ⟨i, hi⟩ := image_among_of_only univ_onlyProjections f hf
  exact hm ⟨i, id, by decide, fun M s => hi M s⟩

/-- ENCODING GAP (honest): with the Defs read-off envOfFormula, every unpresented predicate gets the full language,
  which is projection-only, so the ≠-end of its time-hierarchy sentence is blocked over the unbounded n-range, PA-provable or not. -/
theorem ne_blocked_unpresented (hCon : Entailment.Consistent 𝗣𝗔) {ρ : ArithmeticSemisentence 1}
    (h : ∀ Γ : LangS, ¬ ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) : ¬ ClayDerivesOf envOfFormula ρ (∼σOf ρ) := by
  rintro ⟨p, q, -, hT⟩
  obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_targetOf ρ hCon q.val q.property.1
  have hF : ExpKept (envOfFormula ρ) := by
    rw [envOfFormula_unpresented h]; exact expKept_of_univ (keptCands_of_points univ_onlyProjections univ_points)
  exact ownKFit_none hF (targetData_onto (w 0)) (hT Δ w x d hd)

theorem diag_blocked_gap (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesOf envOfFormula ρDiag (∼σOf ρDiag) :=
  ne_blocked_unpresented hCon ρDiag_unpresented

/-! ### minimal fix: the environment is read off only when the sentence actually presents a CSP window -/

/-- envOfFormula applied only to presented predicates (one added conjunct; otherwise verbatim). -/
def envOfFormulaP (ρ : ArithmeticSemisentence 1) : LangS :=
  {R | (∃ Γ : LangS, ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) ∧ ∀ Γ : LangS, (∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) → R ∈ Γ}

theorem envOfFormulaP_presented {ρ : ArithmeticSemisentence 1} (h : ∃ Γ : LangS, ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) :
    envOfFormulaP ρ = envOfFormula ρ :=
  Set.ext fun _ => ⟨fun hR => hR.2, fun hR => ⟨h, hR⟩⟩

theorem envOfFormulaP_sat : envOfFormulaP satFormula = envOfSat :=
  envOfFormulaP_presented ⟨cnfLangS, presentsSat_cnf⟩

theorem clayDerivesOfP_sat (φ : Sentence ℒₒᵣ) : ClayDerivesOf envOfFormulaP satFormula φ ↔ ClayDerivesRuleM φ := by
  unfold ClayDerivesOf; rw [envOfFormulaP_sat]; rfl

/-- the 3-SAT chain is unchanged under the fix. Only hCon. -/
theorem chain_fixed (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesOf envOfFormulaP satFormula σ_SAT ∧ ¬ ClayDerivesOf envOfFormulaP satFormula (∼σ_SAT) := by
  simp only [clayDerivesOfP_sat]; exact chainM hCon

/-- DEFINITIONAL CHOICE (not a derived property): `envOfFormulaP` reads ∅ off a predicate that no CSP language
  presents, by its added conjunct; the alternative (`envOfFormula`) reads the full language there (`gap_diag`). -/
theorem envOfFormulaP_unpresented {ρ : ArithmeticSemisentence 1}
    (h : ∀ Γ : LangS, ¬ ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) : envOfFormulaP ρ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hR => (hR.1.elim fun Γ hΓ => h Γ hΓ)

theorem empty_absorbs : AbsorbsLoss (∅ : LangS) := fun h => h.1 (fun _ hR => hR.elim)

/-- ∅ imposes no relation, so every operation is closed under it; the constant operation settles every cell. -/
theorem empty_folds : FoldsLoss (∅ : LangS) := ⟨1, op0, fun _ hR => hR.elim, Or.inl ⟨false, rfl⟩⟩

/-- ∅ merges candidates (through the same constant operation). -/
theorem empty_merges : SpaceMerges (∅ : LangS) :=
  (spaceMerges_iff_foldsBack _).2 ((foldsBack_iff_foldsLoss _).2 empty_folds)

theorem empty_not_only : ¬ OnlyProjectionsS (∅ : LangS) := by
  intro h
  obtain ⟨i, hi⟩ := h 1 op0 (fun _ hR => hR.elim)
  obtain ⟨t, ht⟩ := op0_np i
  exact ht (congrFun hi t)

/-- D's read-off environment is not projection-only (it reads no 3-SAT window). -/
theorem diag_env_not_only : ¬ OnlyProjectionsS (envOfFormulaP ρDiag) := by
  rw [envOfFormulaP_unpresented ρDiag_unpresented]; exact empty_not_only

/-- ∅ imposes no relation, so majority is closed under it: at most m + 2 candidates remain (`kept_maj`). -/
theorem empty_kept (m : ℕ) : (keptCands (∅ : LangS) m).card ≤ m + 2 :=
  kept_maj (fun R (hR : R ∈ (∅ : LangS)) => absurd hR (Set.notMem_empty R)) m

/-- the target-negating step meets the rules, at a k fixed once, in an environment leaving at most m + 2 candidates. -/
theorem target_fitRule {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (k0 : SyntacticTerm ℒₒᵣ) :
    OwnKFit Γ (targetData k0).1 :=
  ownKFit_of_bound hΓ _

/-- record of the obstruction under the earlier evaluation (every value of the step's k term, 0 included; no longer
  the clause): a target-negating step whose k takes the value 0 at some assignment is blocked in every
  environment without a constant operation (the target's data reach a datum with m ≥ 2 at that k; one remaining candidate is m + 1 > 1 cells). -/
theorem target_k_zero_blocked {Γ : LangS} (hΓ : ∀ f : (Fin 0 → Bool) → Bool, ¬ ClosedS Γ f)
    (k0 : SyntacticTerm ℒₒᵣ) (c : (ℕ → ℕ) → ℕ)
    (h : ∃ g, (targetData k0).2.1 g = 0) : ¬ FitRuleM Γ (targetData k0).1 (targetData k0).2.1 c := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨x, hx, -⟩ := exists_datum_past 0 2
  obtain ⟨f, hk, hxf⟩ := fullRange_target k0 g x
  exact fitRuleM_k_zero_blocked hΓ ⟨f, hk.trans hg, hxf ▸ hx⟩

/-- a k written as a free variable (as the eigenvariable of ∀k is) takes the value 0 at some assignment. -/
theorem targetData_fvar_zero (a : ℕ) : ∃ g, (targetData (&a : SyntacticTerm ℒₒᵣ)).2.1 g = 0 :=
  ⟨fun _ => 0, by simp [targetData]⟩

/-- contrast, same fixed rule, same endpoint shape: the blocking is the environment's, not the shape's. -/
theorem shape_vs_env (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesOf envOfFormulaP satFormula (∼σOf satFormula) ∧ ¬ OnlyProjectionsS (envOfFormulaP ρDiag) ∧
      OnlyProjectionsS (envOfFormulaP satFormula) :=
  ⟨(chain_fixed hCon).2, diag_env_not_only, envOfFormulaP_sat ▸ envOfSat_only⟩

end Diag

end PCNPStep2
