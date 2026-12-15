/- STATUS: STOPPED, NOT SHIPPED. No clause here meets N1–N4 together: clayD_eq_end / clayD_ne_end are sorry.
   = end: cell_eq_k0_ends — at k ≡ 0 the clock is constant (U = 1) and the clause holds, so clock data cannot refute
   a σ_SAT proof that picks k = 0. ≠ end: cell_ne_no_end fails by U ≥ k (unbounded eigen k), not by 命题 I.
     draft (not in build): data-dependent completion clause; descent copied unchanged.
   Copies the definitions (ClayDerives unchanged) and HasTCellExs/HasTCellAll.
   family_or_drop generalises principal_or_drop (DeliveryProof.lean) from one closed formula to the
   ancestral line of the end-formula (bookkeeping on Foundation's LK trees, not a Clay notion). -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section Gen
variable {L : Language.{u}} [DecidableEq (Proposition L)]

/-- bookkeeping (not a Clay notion): dropping a shift-closed family from a shifted sequent. -/
lemma filter_shifts_le (M : Proposition L → Prop) [DecidablePred M]
    (hshift : ∀ θ, M θ → M (Rewriting.shift θ)) (Γ : LK.Sequent L) :
    (Γ⁺).filter (fun φ => ¬ M φ) ≤ (Γ.filter (fun φ => ¬ M φ))⁺ := by
  simp only [Rewriting.shifts, Multiset.filter_map]
  exact Multiset.map_le_map (Multiset.monotone_filter_right _ (fun x hx hM => hx (hshift x hM)))

/-- from ⊢ Δ⁺ get ⊢ Δ (all-introduce ∀⊥, then cut against ∃⊤). Bookkeeping. -/
def unshiftDeriv {Δ : LK.Sequent L} (e : ⊢ᴸᴷ¹ Δ⁺) : ⊢ᴸᴷ¹ Δ := by
  have e1 : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free (⊥ : Semiproposition L 1)⦄ := LK.Derivation.weakening e
  have e2 : ⊢ᴸᴷ¹ Δ + ⦃∀¹ (⊥ : Semiproposition L 1)⦄ := LK.Derivation.all e1
  have v : ⊢ᴸᴷ¹ (0 : LK.Sequent L) + ⦃((⊤ : Semiproposition L 1))/[(&0 : SyntacticTerm L)]⦄ :=
    LK.Derivation.cast LK.Derivation.verum (by simp)
  have e3 : ⊢ᴸᴷ¹ (0 : LK.Sequent L) + ⦃∼(∀¹ (⊥ : Semiproposition L 1))⦄ :=
    LK.Derivation.cast (LK.Derivation.exs v) (by simp)
  exact LK.Derivation.cast (LK.Derivation.cut e2 e3) (by simp)

/-- Ancestry form of principal_or_drop (bookkeeping on Foundation's LK trees, not a Clay notion).
  `M` is the set of ancestral instances of one end-formula: it is closed under the moves an LK rule makes on
  an occurrence (side copy under shift; exs instance ψ/[t]; all eigen-instance free ψ), until a stop level.
  In a cut-free derivation, either some exs/all step introduces a stop-level ancestor, or every ancestor can be
  dropped from the conclusion. -/
theorem family_or_drop (M : Proposition L → Prop) [DecidablePred M]
    (StopE StopA : Semiproposition L 1 → Prop)
    (hq : ∀ θ, M θ → (∃ ψ : Semiproposition L 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition L 1, θ = ∀¹ ψ))
    (hshift : ∀ θ, M θ → M (Rewriting.shift θ))
    (hexs : ∀ ψ : Semiproposition L 1, M (∃¹ ψ) → StopE ψ ∨ ∀ t : SyntacticTerm L, M (ψ/[t]))
    (hall : ∀ ψ : Semiproposition L 1, M (∀¹ ψ) → StopA ψ ∨ M (Rewriting.free ψ))
    {Γ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ) (hd : LK.Derivation.IsCutFree d) :
    (∃ (Δ : LK.Sequent L) (ψ : Semiproposition L 1) (t : SyntacticTerm L)
        (s : ⊢ᴸᴷ¹ Δ + ⦃ψ/[t]⦄), StopE ψ ∧ StepOf (LK.Derivation.exs s) d) ∨
    (∃ (Δ : LK.Sequent L) (ψ : Semiproposition L 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free ψ⦄), StopA ψ ∧ StepOf (LK.Derivation.all s) d) ∨
    Nonempty (⊢ᴸᴷ¹ Γ.filter (fun φ => ¬ M φ)) := by
  have hne_rel : ∀ {k} (r : L.Rel k) v, ¬ M (Semiformula.rel r v : Proposition L) := by
    intro k r v h; rcases hq _ h with ⟨ψ, h'⟩ | ⟨ψ, h'⟩ <;> simp at h'
  have hne_nrel : ∀ {k} (r : L.Rel k) v, ¬ M (Semiformula.nrel r v : Proposition L) := by
    intro k r v h; rcases hq _ h with ⟨ψ, h'⟩ | ⟨ψ, h'⟩ <;> simp at h'
  have hne_top : ¬ M (⊤ : Proposition L) := by
    intro h; rcases hq _ h with ⟨ψ, h'⟩ | ⟨ψ, h'⟩ <;> simp at h'
  have hne_or : ∀ φ ψ : Proposition L, ¬ M (φ ⋎ ψ) := by
    intro φ ψ h; rcases hq _ h with ⟨χ, h'⟩ | ⟨χ, h'⟩ <;> simp at h'
  have hne_and : ∀ φ ψ : Proposition L, ¬ M (φ ⋏ ψ) := by
    intro φ ψ h; rcases hq _ h with ⟨χ, h'⟩ | ⟨χ, h'⟩ <;> simp at h'
  induction hd with
  | identity r v =>
    right; right
    refine ⟨(LK.Derivation.identity r v).cast (Multiset.filter_eq_self.mpr ?_).symm⟩
    intro a ha
    rw [seq_two, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hne_rel r v
    · exact hne_nrel r v
  | verum =>
    right; right
    refine ⟨LK.Derivation.verum.cast (Multiset.filter_eq_self.mpr ?_).symm⟩
    intro a ha
    rw [seq_one, Multiset.mem_singleton] at ha
    exact ha ▸ hne_top
  | @or Γ φ ψ d _ ih =>
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.or d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.or d hs⟩)
    · right; right
      have hle : (Γ + ⦃φ, ψ⦄).filter (fun φ => ¬ M φ) ≤ Γ.filter (fun φ => ¬ M φ) + ⦃φ, ψ⦄ := by
        rw [Multiset.filter_add]; exact add_le_add le_rfl (Multiset.filter_le _ _)
      obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
      refine ⟨(LK.Derivation.or e').cast ?_⟩
      simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hne_or φ ψ]
  | @and Γ φ ψ dφ dψ _ _ ihφ ihψ =>
    rcases ihφ with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨eφ⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.andL dφ dψ hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.andL dφ dψ hs⟩)
    rcases ihψ with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨eψ⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.andR dφ dψ hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.andR dφ dψ hs⟩)
    right; right
    have hle : ∀ χ, (Γ + ⦃χ⦄).filter (fun φ => ¬ M φ) ≤ Γ.filter (fun φ => ¬ M φ) + ⦃χ⦄ := by
      intro χ; rw [Multiset.filter_add]; exact add_le_add le_rfl (Multiset.filter_le _ _)
    obtain ⟨eφ'⟩ := nonempty_derivation_of_le (hle φ) eφ
    obtain ⟨eψ'⟩ := nonempty_derivation_of_le (hle ψ) eψ
    refine ⟨(LK.Derivation.and eφ' eψ').cast ?_⟩
    simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hne_and φ ψ]
  | @all Γ φ d _ ih =>
    by_cases hM : M (∀¹ φ)
    · rcases hall φ hM with hS | hM'
      · exact Or.inr (Or.inl ⟨Γ, φ, d, hS, StepOf.refl⟩)
      rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
      · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.all d hs⟩
      · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.all d hs⟩)
      · right; right
        have hle : (Γ⁺ + ⦃Rewriting.free φ⦄).filter (fun φ => ¬ M φ) ≤
            (Γ.filter (fun φ => ¬ M φ))⁺ := by
          rw [Multiset.filter_add]
          have h0 : (⦃Rewriting.free φ⦄ : LK.Sequent L).filter (fun φ => ¬ M φ) = 0 := by
            simp [seq_one, Multiset.filter_singleton, hM']
          rw [h0]; simpa using filter_shifts_le M hshift Γ
        obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
        refine ⟨(unshiftDeriv e').cast ?_⟩
        simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hM]
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.all d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.all d hs⟩)
    · right; right
      have hle : (Γ⁺ + ⦃Rewriting.free φ⦄).filter (fun φ => ¬ M φ) ≤
          (Γ.filter (fun φ => ¬ M φ))⁺ + ⦃Rewriting.free φ⦄ := by
        rw [Multiset.filter_add]
        exact add_le_add (filter_shifts_le M hshift Γ) (Multiset.filter_le _ _)
      obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
      refine ⟨(LK.Derivation.all e').cast ?_⟩
      simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hM]
  | @exs Γ φ t d _ ih =>
    by_cases hM : M (∃¹ φ)
    · rcases hexs φ hM with hS | hM'
      · exact Or.inl ⟨Γ, φ, t, d, hS, StepOf.refl⟩
      rcases ih with ⟨Δ, χ, t', s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
      · exact Or.inl ⟨Δ, χ, t', s, h, StepOf.exs d hs⟩
      · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.exs d hs⟩)
      · right; right
        obtain ⟨e⟩ := e
        refine ⟨e.cast ?_⟩
        simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hM, hM' t]
    rcases ih with ⟨Δ, χ, t', s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t', s, h, StepOf.exs d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.exs d hs⟩)
    · right; right
      have hle : (Γ + ⦃φ/[t]⦄).filter (fun φ => ¬ M φ) ≤ Γ.filter (fun φ => ¬ M φ) + ⦃φ/[t]⦄ := by
        rw [Multiset.filter_add]; exact add_le_add le_rfl (Multiset.filter_le _ _)
      obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
      refine ⟨(LK.Derivation.exs e').cast ?_⟩
      simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hM]
  | @contraction Γ φ d _ ih =>
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.contraction d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.contraction d hs⟩)
    · right; right
      by_cases hφ : M φ
      · obtain ⟨e⟩ := e
        refine ⟨e.cast ?_⟩
        simp [Multiset.filter_add, seq_one, seq_two, Multiset.filter_singleton, Multiset.filter_cons, hφ]
      · obtain ⟨e⟩ := e
        refine ⟨(LK.Derivation.contraction (Γ := Γ.filter (fun φ => ¬ M φ)) (φ := φ) (e.cast ?_)).cast ?_⟩
        · simp [Multiset.filter_add, seq_one, seq_two, Multiset.filter_cons, Multiset.filter_singleton, hφ]
        · simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hφ]
  | @weakening Γ φ d _ ih =>
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.weakening d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.weakening d hs⟩)
    · right; right
      refine nonempty_derivation_of_le ?_ e
      rw [Multiset.filter_add]
      exact le_add_right le_rfl

end Gen
/-! ### completion clause (replaces ClayReading/lastReading, which the audit found empty by shape). -/

/-- Value of the clock U = |x|^k + k (Clay 1.3, paper L849 “仍要求不超过 U”) at the cell's instance terms
    a (input x) and b (degree k), under an assignment of the bound t-slot `e` and the free variables `f`.
    Term evaluation in ℕ only; no model of a theory. -/
def cellClock (a b : SyntacticSemiterm ℒₒᵣ 1) (e : Fin 1 → ℕ) (f : ℕ → ℕ) : ℕ :=
  polyBound (Semiterm.val (M := ℕ) e f a) (Semiterm.val (M := ℕ) e f b)

/-- “t 那一格算完” for the cell with data (a, b) (8.2 L821 “交出最后的 T_M”, 8.3 L825 “最后判定”):
    1.1 the cell is read 1 bit per step, and its reading needs U steps (formula_step_t_is_target: t = U);
    命题 F L51 “计算环节没有最后一次”: the reading has a last round iff one written-out count T covers the
    cell's U at every instance the cell ranges over (every value of its free variables).
    The witness τ (exs) / eigenvariable (all) is the slot being filled/judged; it is NOT used by the clause
    (see report: using τ either lets a term in x pass, or needs a closedness rule the paper does not state). -/
def cellReadingEnds (a b : SyntacticSemiterm ℒₒᵣ 1) : Prop :=
  ∃ T : ℕ, ∀ (e : Fin 1 → ℕ) (f : ℕ → ℕ), cellClock a b e f ≤ T

/-- Clay-rule derivability,: as but the completion clause takes the step's data. -/
def ClayDerivesD (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ,
    -- math base rules: a derivation from 𝗣𝗔's axioms; cut-free (Hauptsatz normal form, L817–819)
    LK.Derivation.IsCutFree p.derivation ∧
    -- Clay 1.3 + 1.1 (8.2 L821–823; 命题 F L51): an exs step filling a t cell completes only if that cell's reading ends
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → cellReadingEnds a b) ∧
    -- Clay 1.3 + 1.1 (8.3 L825–827; 命题 F L51): an all step judging a t cell completes only if that cell's reading ends
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation → cellReadingEnds a b)

/-! ### N2: a closed cell completes (no loop lemma used). -/

/-- N2 data: the cell at closed instance x = 0, k = 1 has U = 2 at every assignment, so its reading ends. -/
theorem cellReadingEnds_closed : cellReadingEnds (‘0’ : SyntacticSemiterm ℒₒᵣ 1) (‘1’ : SyntacticSemiterm ℒₒᵣ 1) :=
  ⟨polyBound 0 1, fun e f => by simp [cellClock]⟩

/-- N2: a concrete finite cut-free derivation whose last step is an exs step filling a t cell
    (body U(t,0,1) ⋏ ⊤), and the completion clause holds for that step's data. -/
theorem tCellCompleted_witness :
    ∃ (d : ⊢ᴸᴷ¹ ⦃(⊤ : Proposition ℒₒᵣ)⦄ + ⦃((((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
          Semiproposition ℒₒᵣ 3) ⇜ ![#0, (‘0’ : SyntacticSemiterm ℒₒᵣ 1), (‘1’ : SyntacticSemiterm ℒₒᵣ 1)]) ⋏ ⊤)
          /[(&0 : SyntacticTerm ℒₒᵣ)])⦄),
      LK.Derivation.IsCutFree (LK.Derivation.exs d) ∧
      cellReadingEnds (‘0’ : SyntacticSemiterm ℒₒᵣ 1) (‘1’ : SyntacticSemiterm ℒₒᵣ 1) :=
  ⟨LK.Derivation.weakening LK.Derivation.verum,
    LK.Derivation.IsCutFree.exs _ (LK.Derivation.IsCutFree.weakening LK.Derivation.IsCutFree.verum),
    cellReadingEnds_closed⟩

/-! ### N3 per-step: where the reading of a cell has no last round. -/

/-- = end data (x is the eigenvariable &j, k a term not containing &j with value ≥ 1 somewhere):
    the reading has no last round. Goes through m3_no_last_delivery (= step_t_not_written_out part 3). -/
theorem cell_eq_no_end (j : ℕ) (b : SyntacticSemiterm ℒₒᵣ 1) (e : Fin 1 → ℕ) (f : ℕ → ℕ)
    (hb : ∀ n, Semiterm.val (M := ℕ) e (Function.update f j n) b = Semiterm.val (M := ℕ) e f b)
    (hk : 1 ≤ Semiterm.val (M := ℕ) e f b) :
    ¬ cellReadingEnds (&j) b := by
  rintro ⟨T, hT⟩
  obtain ⟨x, hx⟩ := (step_t_not_written_out (Semiterm.val (M := ℕ) e f b) 0).2.2 hk T
  have := hT e (Function.update f j x)
  simp [cellClock, hb] at this
  omega

/-- ≠ end data (k is the eigenvariable &j): the clock U ≥ k has no bound over the values of k. -/
theorem cell_ne_no_end (a : SyntacticSemiterm ℒₒᵣ 1) (j : ℕ) : ¬ cellReadingEnds a (&j) := by
  rintro ⟨T, hT⟩
  have := hT ![0] (fun _ => T + 1)
  simp [cellClock, polyBound] at this
  omega

/-- The obstruction: = end data with k ≡ 0. U(x,0) = |x|^0 + 0 = 1 for every x, so the cell's reading ends. -/
theorem cell_eq_k0_ends (j : ℕ) : cellReadingEnds (&j) (‘0’ : SyntacticSemiterm ℒₒᵣ 1) :=
  ⟨1, fun e f => by simp [cellClock, polyBound]⟩

/-- t-cell exs step (body starts with the clock U, Clay 1.3), as in ClayDerives. -/
def HasTCellExs {Θ : LK.Sequent ℒₒᵣ} (D : ⊢ᴸᴷ¹ Θ) : Prop :=
  ∃ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ)
    (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
          ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
    StepOf (LK.Derivation.exs d) D

/-- t-cell all step (body ∼(U ⋏ ρ)), as in ClayDerives. -/
def HasTCellAll {Θ : LK.Sequent ℒₒᵣ} (D : ⊢ᴸᴷ¹ Θ) : Prop :=
  ∃ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
    (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
          Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
    StepOf (LK.Derivation.all s) D


/-! ### Ancestral line of the end-formula ±σ_SAT (bookkeeping on LK occurrences, not a Clay notion).
  Level i = the occurrence after i quantifier rules on the same formula, with the terms the rules put in
  (`Rew.embSubsts w` fills the i outer bound variables). The family is generated from the end-formula by the
  rule moves only (exs instance, all eigen-instance, side copy under shift); it is not a shape test on
  arbitrary formulas. Level 3 is the t quantifier (∃t / ∀t), the stop. -/

lemma app_embSubsts {n m k : ℕ} (ω : Rew ℒₒᵣ ℕ n ℕ m) (w : Fin k → SyntacticSemiterm ℒₒᵣ n)
    (B : ArithmeticSemisentence k) :
    (ω ▹ ((Rew.embSubsts w ▹ B : Semiproposition ℒₒᵣ n)) : Semiproposition ℒₒᵣ m) =
      (Rew.embSubsts (ω ∘ w) ▹ B : Semiproposition ℒₒᵣ m) := by
  rw [← TransitiveRewriting.comp_app]
  have h : ω.comp (Rew.embSubsts w) = Rew.embSubsts (ω ∘ w) := by
    ext x
    · simp [Rew.comp_app]
    · exact x.elim
  rw [h]

lemma embSubsts_exs {n k : ℕ} (w : Fin k → SyntacticSemiterm ℒₒᵣ n) (C : ArithmeticSemisentence (k + 1)) :
    (Rew.embSubsts w ▹ (∃¹ C : ArithmeticSemisentence k) : Semiproposition ℒₒᵣ n) =
      ∃¹ (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ C : Semiproposition ℒₒᵣ (n + 1)) := by
  rw [Rewriting.app_exs, Rew.q_embSubsts]

lemma embSubsts_all {n k : ℕ} (w : Fin k → SyntacticSemiterm ℒₒᵣ n) (C : ArithmeticSemisentence (k + 1)) :
    (Rew.embSubsts w ▹ (∀¹ C : ArithmeticSemisentence k) : Semiproposition ℒₒᵣ n) =
      ∀¹ (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ C : Semiproposition ℒₒᵣ (n + 1)) := by
  rw [Rewriting.app_all, Rew.q_embSubsts]

lemma embSubsts_neg_exs {n k : ℕ} (w : Fin k → SyntacticSemiterm ℒₒᵣ n) (C : ArithmeticSemisentence (k + 1)) :
    (Rew.embSubsts w ▹ (∼(∃¹ C) : ArithmeticSemisentence k) : Semiproposition ℒₒᵣ n) =
      ∀¹ (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ (∼C) : Semiproposition ℒₒᵣ (n + 1)) := by
  rw [show (∼(∃¹ C) : ArithmeticSemisentence k) = ∀¹ (∼C) by simp, embSubsts_all]

lemma embSubsts_neg_all {n k : ℕ} (w : Fin k → SyntacticSemiterm ℒₒᵣ n) (C : ArithmeticSemisentence (k + 1)) :
    (Rew.embSubsts w ▹ (∼(∀¹ C) : ArithmeticSemisentence k) : Semiproposition ℒₒᵣ n) =
      ∃¹ (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ (∼C) : Semiproposition ℒₒᵣ (n + 1)) := by
  rw [show (∼(∀¹ C) : ArithmeticSemisentence k) = ∃¹ (∼C) by simp, embSubsts_exs]

/-- the t-quantifier body on the ancestral line starts with the clock U (Clay 1.3). -/
lemma matrix_on_line (w : Fin 3 → SyntacticTerm ℒₒᵣ) :
    ∃ (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1),
      (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ σ_SAT_matrix : Semiproposition ℒₒᵣ 1) =
        ((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ := by
  refine ⟨Rew.bShift (w 0), Rew.bShift (w 1),
    (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹
      (((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1]) : ArithmeticSemisentence 4)) :
        Semiproposition ℒₒᵣ 1), ?_⟩
  unfold σ_SAT_matrix
  rw [LogicalConnective.HomClass.map_and]
  congr 1
  rw [← TransitiveRewriting.comp_app]
  change _ = Rewriting.app (Rew.subst ![#0, Rew.bShift (w 0), Rew.bShift (w 1)])
    (Rewriting.app (Rew.emb (ξ := ℕ)) polyBoundGraph)
  rw [← TransitiveRewriting.comp_app]
  have hω : (Rew.embSubsts (#0 :> Rew.bShift ∘ w)).comp (Rew.subst ![#0, #1, #2]) =
      (Rew.subst ![#0, Rew.bShift (w 0), Rew.bShift (w 1)]).comp (Rew.emb (ξ := ℕ)) := by
    ext x
    · cases x using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ x => cases x using Fin.cases with
        | zero => simp [Rew.comp_app]
        | succ x => cases x using Fin.cases with
          | zero => simp [Rew.comp_app]
          | succ x => exact x.elim0
    · exact x.elim
  rw [hω]

def AncEq (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 3 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∃¹ σ_SAT_matrix : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))

def AncNe (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (∼σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 3 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∃¹ σ_SAT_matrix) : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))

def StopEq (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1),
    ψ = ((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ

def StopNe (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1),
    ψ = ∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ)

lemma σ_SAT_unfold : (σ_SAT : ArithmeticSemisentence 0) = ∃¹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) := rfl

/-- Ancestry, = end: along the line of σ_SAT every rule move stays on the line until the ∃t stop. -/
theorem ancEq_moves :
    (∀ θ, AncEq θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncEq θ → AncEq (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEq (∃¹ ψ) → StopEq ψ ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncEq (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEq (∀¹ ψ) → False ∨ AncEq (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · left; rw [σ_SAT_unfold, embSubsts_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_all]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, app_embSubsts Rew.shift w _⟩))
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_exs] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inl ⟨_, app_embSubsts (Rew.subst ![t]) _ _⟩)
    · rw [embSubsts_exs] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts (Rew.subst ![t]) _ _⟩))
    · rw [embSubsts_all] at h; simp at h
    · rw [embSubsts_exs] at h
      injection h with h0 h'
      left; subst h'
      exact matrix_on_line w
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_exs] at h; simp at h
    · rw [embSubsts_exs] at h; simp at h
    · rw [embSubsts_all] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inr (Or.inr ⟨_, app_embSubsts Rew.free _ _⟩))
    · rw [embSubsts_exs] at h; simp at h

/-- Ancestry, ≠ end: along the line of ∼σ_SAT every rule move stays on the line until the ∀t stop. -/
theorem ancNe_moves :
    (∀ θ, AncNe θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncNe θ → AncNe (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNe (∃¹ ψ) → False ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncNe (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNe (∀¹ ψ) → StopNe ψ ∨ AncNe (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · right; rw [σ_SAT_unfold, embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_neg_all]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, app_embSubsts Rew.shift w _⟩))
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_all] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inr (Or.inr ⟨_, app_embSubsts (Rew.subst ![t]) _ _⟩))
    · rw [embSubsts_neg_exs] at h; simp at h
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.free _ _⟩)
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.free _ _⟩))
    · rw [embSubsts_neg_all] at h; simp at h
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      left; subst h'
      obtain ⟨a, b, ρ, hm⟩ := matrix_on_line w
      refine ⟨a, b, ρ, ?_⟩
      rw [← hm]; simp

/-- the old "not dropped" fact, now for the whole ancestral family of the end-formula. -/
lemma not_drop_family (hCon : Entailment.Consistent 𝗣𝗔) {σ : ArithmeticSentence} (p : 𝗣𝗔.Proof σ)
    (M : Proposition ℒₒᵣ → Prop) [DecidablePred M] (hσ : M (Rewriting.emb σ))
    (e : ⊢ᴸᴷ¹ ((⦃σ⦄ + ∼p.axioms).map Rewriting.emb).filter (fun φ => ¬ M φ)) : False := by
  have hle : ((⦃σ⦄ + ∼p.axioms).map Rewriting.emb).filter (fun φ => ¬ M φ) ≤
      ∼LK.Sequent.embed p.axioms := by
    rw [Multiset.map_add, Multiset.filter_add]
    have h0 : (((⦃σ⦄ : Multiset ArithmeticSentence).map Rewriting.emb : LK.Sequent ℒₒᵣ)).filter
        (fun φ => ¬ M φ) = 0 := by
      rw [Multiset.filter_eq_nil]; intro x hx; simp [seq_one] at hx; subst hx; simpa using hσ
    rw [h0, zero_add, LK.Sequent.embed, Multiset.map_tilde_comm]
    exact Multiset.filter_le _ _
  obtain ⟨e'⟩ := nonempty_derivation_of_le hle ⟨e⟩
  have hinc : Entailment.Inconsistent 𝗣𝗔 :=
    Theory.Proof.inconsistent_iff.mpr ⟨p.axioms, p.axioms_mem, ⟨e'⟩⟩
  exact hCon.not_inc hinc

open Classical in
theorem descent_eq (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) : HasTCellExs p.derivation := by
  obtain ⟨hq, hsh, hex, hal⟩ := ancEq_moves
  rcases family_or_drop AncEq StopEq (fun _ => False) hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, ⟨a, b, ρ, rfl⟩, hs⟩ | ⟨Δ, ψ, s, hF, hs⟩ | ⟨e⟩
  · exact ⟨Δ, a, b, ρ, t, s, hs⟩
  · exact hF.elim
  · exact (not_drop_family hCon p AncEq (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim

open Classical in
theorem descent_ne (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof (∼σ_SAT))
    (hp : LK.Derivation.IsCutFree p.derivation) : HasTCellAll p.derivation := by
  obtain ⟨hq, hsh, hex, hal⟩ := ancNe_moves
  rcases family_or_drop AncNe (fun _ => False) StopNe hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃∼σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, hF, hs⟩ | ⟨Δ, ψ, s, ⟨a, b, ρ, rfl⟩, hs⟩ | ⟨e⟩
  · exact hF.elim
  · exact ⟨Δ, a, b, ρ, s, hs⟩
  · exact (not_drop_family hCon p AncNe (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim


/-! ### Refined ≠ line (same family_or_drop; additionally tracks that the k-slot is the ∀k eigenvariable). -/

lemma matrix_on_line_explicit (w : Fin 3 → SyntacticTerm ℒₒᵣ) :
    (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ σ_SAT_matrix : Semiproposition ℒₒᵣ 1) =
      ((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜
        ![#0, Rew.bShift (w 0), Rew.bShift (w 1)]) ⋏
      (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹
        (((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1]) : ArithmeticSemisentence 4)) :
          Semiproposition ℒₒᵣ 1) := by
  unfold σ_SAT_matrix
  rw [LogicalConnective.HomClass.map_and]
  congr 1
  rw [← TransitiveRewriting.comp_app]
  change _ = Rewriting.app (Rew.subst ![#0, Rew.bShift (w 0), Rew.bShift (w 1)])
    (Rewriting.app (Rew.emb (ξ := ℕ)) polyBoundGraph)
  rw [← TransitiveRewriting.comp_app]
  have hω : (Rew.embSubsts (#0 :> Rew.bShift ∘ w)).comp (Rew.subst ![#0, #1, #2]) =
      (Rew.subst ![#0, Rew.bShift (w 0), Rew.bShift (w 1)]).comp (Rew.emb (ξ := ℕ)) := by
    ext x
    · cases x using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ x => cases x using Fin.cases with
        | zero => simp [Rew.comp_app]
        | succ x => cases x using Fin.cases with
          | zero => simp [Rew.comp_app]
          | succ x => exact x.elim0
    · exact x.elim
  rw [hω]

def AncNeK (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (∼σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ (w : Fin 2 → SyntacticTerm ℒₒᵣ) (j : ℕ), w 0 = &j ∧
    φ = (Rew.embSubsts w ▹ (∼(∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
  (∃ (w : Fin 3 → SyntacticTerm ℒₒᵣ) (j : ℕ), w 1 = &j ∧
    φ = (Rew.embSubsts w ▹ (∼(∃¹ σ_SAT_matrix) : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))

def StopNeK (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ (a : SyntacticSemiterm ℒₒᵣ 1) (j : ℕ) (ρ : Semiproposition ℒₒᵣ 1),
    ψ = ∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, &j]) ⋏ ρ)

theorem ancNeK_moves :
    (∀ θ, AncNeK θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncNeK θ → AncNeK (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNeK (∃¹ ψ) → False ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncNeK (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNeK (∀¹ ψ) → StopNeK ψ ∨ AncNeK (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, j, -, rfl⟩ | ⟨w, j, -, rfl⟩)
    · right; rw [σ_SAT_unfold, embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_neg_all]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, j, hj, rfl⟩ | ⟨w, j, hj, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, j + 1, by simp [hj], app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, j + 1, by simp [hj], app_embSubsts Rew.shift w _⟩))
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, j, hj, h⟩ | ⟨w, j, hj, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_all] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inr (Or.inr ⟨_, j, by simp [hj], app_embSubsts (Rew.subst ![t]) _ _⟩))
    · rw [embSubsts_neg_exs] at h; simp at h
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, j, hj, h⟩ | ⟨w, j, hj, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.free _ _⟩)
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inr (Or.inl ⟨_, 0, by simp, app_embSubsts Rew.free _ _⟩))
    · rw [embSubsts_neg_all] at h; simp at h
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      left; subst h'
      have hm := matrix_on_line_explicit w
      rw [hj, show (Rew.bShift (&j : SyntacticTerm ℒₒᵣ) : SyntacticSemiterm ℒₒᵣ 1) = &j by simp] at hm
      refine ⟨Rew.bShift (w 0), j, (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹
        (((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1]) : ArithmeticSemisentence 4)) :
          Semiproposition ℒₒᵣ 1), ?_⟩
      rw [← hm]; simp

end PCNPStep2

namespace PCNPStep2
/-! ### Endpoints with the clause (descent_eq / descent_ne reused unchanged). -/

theorem clayD_ne_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesD (∼σ_SAT) := by
  rintro ⟨p, hp, _, hAll⟩
  obtain ⟨Γ, a, b, ρ, s, hs⟩ := descent_ne hCon p hp
  have hEnds := hAll Γ a b ρ s hs
  -- needed: b is the eigenvariable of the ∀k step (then cell_ne_no_end closes)
  trace_state
  sorry

theorem clayD_eq_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesD σ_SAT := by
  rintro ⟨p, hp, hExs, _⟩
  obtain ⟨Γ, a, b, ρ, τ, d, hd⟩ := descent_eq hCon p hp
  have hEnds := hExs Γ a b ρ τ d hd
  -- needed: a is the eigenvariable of the ∀x step, b does not contain it, and b has value ≥ 1 somewhere
  -- (then cell_eq_no_end closes). The k ≡ 0 case is cell_eq_k0_ends: the clause HOLDS there.
  trace_state
  sorry

end PCNPStep2

#print axioms PCNPStep2.cellReadingEnds_closed
#print axioms PCNPStep2.tCellCompleted_witness
#print axioms PCNPStep2.cell_eq_no_end
#print axioms PCNPStep2.cell_ne_no_end
#print axioms PCNPStep2.cell_eq_k0_ends
#print axioms PCNPStep2.ancNeK_moves
#print axioms PCNPStep2.descent_eq
#print axioms PCNPStep2.descent_ne
#print axioms PCNPStep2.clayD_ne_end
#print axioms PCNPStep2.clayD_eq_end
