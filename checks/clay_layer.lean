/- layer (1)/(2) gate + cut-free as theorem; built on 2-SAT/3-SAT diagnostic, copied from checks/clay_ne.lean (34c1dc8) + section.
     ∼-end draft, copied from checks/clay_reading_v2.lean (1fee86c) up to clay_core, then the section.
   Original header follows.
     STATEMENT DRAFT (not in build; proof bodies may be `sorry` in this draft only).
   Base: checks/clay_reading_v1.lean (1ea63cd). Unchanged: Gen section (family_or_drop), sanity checks,
   HasTCell, ancestry, descent, data-carrying ancestry/descent. Changed: only the 算完 clause and its trigger C.
    捷径一直在起作用、省下的部分一直省着；随着 n 无限大，在 3-SAT 环境下必须做第二步压缩，因为 1bit 的计算力跟不上
   n 无限大的计算量；只要捷径中间不是 0 损耗，1bit 算力就必须完成对多项式时间内的二次压缩；k 按官方定义。
   (a) k: Clay 1.3, fixed once (per machine), independent of n and of the assignment of n. C holds k at its value.
   (b) the range comes only from n (N ≤ |x|), never from the k slot.
   (c) n^k + k is only the fixed upper limit; it compresses nothing. The second compression is the task the target
       ψ[t] hands the shortcut (`formula_step_t_is_target`): with nonzero loss (fixed ratio r > 0; removing 99.99%
       never reaches 0), as n grows the amount kept is not yet within n^k + k, so the shortcut must compress again.
       This is 命题 A (iii) (`propA_compression`, W existential, already proved), cited at the step's fixed k. -/
import PCNPStep2.ClayEnv
import PCNPStep2.SigmaSATModels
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
/-! ### the 算完 clause. k is fixed once BEFORE the n-range (official ∃k ∀n, T_M(n) ≤ n^k + k; σ_SAT's
  ∃e ∃k ∀x); the +k covers n = 0, 1 and every larger n with the same constant. The range comes only from n.
  n^k + k compresses nothing; the second compression is the target's task for the shortcut (命题 A (iii)). -/

/-- the requirement at white-box instance x, k fixed. -/
def targetReq (e k x : ℕ) : Prop := acceptsWithin e x (polyBound x k) ↔ SatNat x

/-- unchanged from the earlier statement: the target demands, for every x (k fixed), t = n^k+k and the 1-bit run within it. -/
theorem target_requires_reading_in_poly (e k : ℕ) :
    (∀ x t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) → t = polyBound x k) ∧
    ((∀ x, ∃ t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim)) ↔ ∀ x, targetReq e k x) := by
  refine ⟨fun x t h => ((formula_step_t_is_target t x k e).1 h).1, ⟨fun h x => ?_, fun h x => ?_⟩⟩
  · obtain ⟨t, ht⟩ := h x; exact ((formula_step_t_is_target t x k e).1 ht).2
  · exact ⟨polyBound x k, (formula_step_t_is_target _ x k e).2 ⟨rfl, h x⟩⟩

/-- the clock of the step's own cell at assignment f: U = |a|^b + b (unchanged). -/
def stepU (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) : ℕ := polyBound (xa f) (kb f)

/-- a round meets the clock at all of the step's data (C(W) ≤ U, 1.3) (unchanged). -/
def meets (xa kb W : (ℕ → ℕ) → ℕ) : Prop := ∀ f, W f ≤ stepU xa kb f

/-- C at the step's own data: 命题 A (iii) (`propA_compression`, W existential) with k fixed per the full official
  definition (∃k ∀n, T_M(n) ≤ n^k + k). Order ∃k-before-∀n: the base assignment g fixes the step's k = kb g FIRST;
  only then does n range (f), every f keeps that same k (kb f = kb g), and n^k + k is taken at that kb g. The k slot
  never grows and never triggers. For every fixed nonzero-loss ratio r and every size N, the range of n reaches
  |n| ≥ N where an amount W kept at ratio r is not yet within the fixed limit n^k + k: the target hands the
  shortcut a second compression (n^k + k itself compresses nothing). -/
def SecondCompressionTask (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ∀ r : ℚ, 0 < r → ∀ N : ℕ, ∃ (f : ℕ → ℕ) (W : ℕ),
    kb f = kb g ∧ N ≤ inputLen (xa f) ∧ (polyBound (xa f) (kb g) : ℚ) < r * (W : ℚ)

/-- `MeetRound xa kb t0 i W`: round i of the shortcut meeting the target at the step's data, amount W.
  Round 0 = the handed t. A further round exists only when the target hands the shortcut the second compression
  (C): that compression is again 1-bit work that the target asks to fit within the same fixed limit (命题 F);
  what remains after j < limit steps is the residual (`step_t_not_written_out` (2)). -/
inductive MeetRound (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRound xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRound xa kb t0 i W → meets xa kb W → SecondCompressionTask xa kb → (∀ f, j f < stepU xa kb f) →
      MeetRound xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

/-- “算完” at the step's data (τ ↦ t0, x ↦ xa, k ↦ kb): a round that meets U with no further round required. -/
def lastMeetAt (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRound xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRound xa kb t0 (i + 1) W'

theorem meetRound_residual {xa kb t0 : (ℕ → ℕ) → ℕ} {i : ℕ} {W : (ℕ → ℕ) → ℕ}
    (h : MeetRound xa kb t0 (i + 1) W) : ∀ f, 0 < W f ∧ W f ≤ stepU xa kb f := by
  cases h with
  | again j _ _ _ hj =>
    intro f
    have := (step_t_not_written_out (kb f) 0).2.1 (xa f) (j f) (hj f)
    exact ⟨this.1, this.2.1⟩

theorem meetRound_loop {xa kb t0 : (ℕ → ℕ) → ℕ} (hR : SecondCompressionTask xa kb) {i : ℕ}
    {W : (ℕ → ℕ) → ℕ} (h : MeetRound xa kb t0 i W) (hm : meets xa kb W) :
    ∃ W', MeetRound xa kb t0 (i + 1) W' ∧ meets xa kb W' :=
  have h' := MeetRound.again (fun _ => 0) h hm hR (fun f => polyBound_pos _ _)
  ⟨_, h', fun f => (meetRound_residual h' f).2⟩

/-- no last round when C holds (loop + residual; 命题 F/I from the rules). -/
theorem no_lastMeetAt_of_range {xa kb t0 : (ℕ → ℕ) → ℕ} (hR : SecondCompressionTask xa kb) :
    ¬ lastMeetAt xa kb t0 := by
  rintro ⟨i, W, h, hm, hlast⟩
  obtain ⟨W', h', _⟩ := meetRound_loop hR h hm
  exact hlast W' h'

/-- the clause exactly: finished iff C does not hold at the step's data and the handed t meets U. -/
theorem lastMeetAt_iff (xa kb t0 : (ℕ → ℕ) → ℕ) :
    lastMeetAt xa kb t0 ↔ ¬ SecondCompressionTask xa kb ∧ meets xa kb t0 := by
  constructor
  · rintro ⟨i, W, h, hm, hlast⟩
    have hR : ¬ SecondCompressionTask xa kb := fun hR => no_lastMeetAt_of_range hR ⟨i, W, h, hm, hlast⟩
    refine ⟨hR, ?_⟩
    cases h with
    | start => exact hm
    | again _ _ _ hR' _ => exact (hR hR').elim
  · rintro ⟨hR, hm⟩
    refine ⟨0, t0, .start, hm, fun W' h => ?_⟩
    cases h with
    | again _ _ _ hR' _ => exact hR hR'

/-- C with the free instance n and k fixed once is exactly 命题 A (iii) at that k (cited, not re-proved). -/
theorem secondCompressionTask_of_propA (k : ℕ) : SecondCompressionTask (fun f => f 0) (fun _ => k) := by
  intro g r hr N
  obtain ⟨x, W, hx, hW⟩ := (propA_compression k).2.2 r hr N
  exact ⟨fun _ => x, W, rfl, hx, hW⟩

/-- C does not hold at any single closed instance (one n, k fixed): the n-range is bounded. -/
theorem not_secondCompressionTask_closed (x k : ℕ) :
    ¬ SecondCompressionTask (fun _ => x) (fun _ => k) := by
  intro h
  obtain ⟨f, W, -, hN, -⟩ := h (fun _ => 0) 1 one_pos (inputLen x + 1)
  simp at hN

/-- (a) n = 1 (`encode [false]`, |x| = 1), any fixed k, handed t = U: the clause HOLDS (reading fits directly). -/
theorem lastMeetAt_n_one (k : ℕ) :
    lastMeetAt (fun _ => Encodable.encode [false]) (fun _ => k)
      (fun _ => polyBound (Encodable.encode [false]) k) :=
  (lastMeetAt_iff _ _ _).2 ⟨not_secondCompressionTask_closed _ k, fun _ => le_rfl⟩

/-- (a') satisfiable for some finite clock: any single closed instance whose handed t fits U finishes. -/
theorem lastMeetAt_closed (x k t : ℕ) (ht : t ≤ polyBound x k) :
    lastMeetAt (fun _ => x) (fun _ => k) (fun _ => t) :=
  (lastMeetAt_iff _ _ _).2 ⟨not_secondCompressionTask_closed x k, fun _ => ht⟩

/-- C does not hold at n = 1 (stated separately for the audit). -/
theorem not_secondCompressionTask_n_one (k : ℕ) :
    ¬ SecondCompressionTask (fun _ => Encodable.encode [false]) (fun _ => k) :=
  not_secondCompressionTask_closed _ k

/-! ### The step's own data from its terms. -/

def exsData (a b : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) :
    ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) :=
  (fun f => Semiterm.val (s := Arithmetic.standardModel ℕ) ![Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ] f a,
   fun f => Semiterm.val (s := Arithmetic.standardModel ℕ) ![Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ] f b,
   fun f => Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ)

def allData (a b : SyntacticSemiterm ℒₒᵣ 1) :
    ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) :=
  let xa := fun f : ℕ → ℕ => Semiterm.val (s := Arithmetic.standardModel ℕ) ![f 0] (fun m => f (m + 1)) a
  let kb := fun f : ℕ → ℕ => Semiterm.val (s := Arithmetic.standardModel ℕ) ![f 0] (fun m => f (m + 1)) b
  (xa, kb, fun f => polyBound (xa f) (kb f))

/-- “t 那一格算完” for an exs step, at its own data (τ, x = a, k = b). -/
def tCellDoneExs (a b : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) : Prop :=
  lastMeetAt (exsData a b τ).1 (exsData a b τ).2.1 (exsData a b τ).2.2

/-- “t 那一格算完” for an all step, at its own data (x = a, k = b; handed t = U). -/
def tCellDoneAll (a b : SyntacticSemiterm ℒₒᵣ 1) : Prop :=
  lastMeetAt (allData a b).1 (allData a b).2.1 (allData a b).2.2

/-- Clay-rule derivability (only the 算完 clause changed from the earlier version). -/
def ClayDerives (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ,
    LK.Derivation.IsCutFree p.derivation ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → tCellDoneExs a b τ) ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation → tCellDoneAll a b)

/-! ### Sanity checks -/

/-- tag for the one-step ⊤ derivation -/
def isVerumStep {Γ : LK.Sequent ℒₒᵣ} : ⊢ᴸᴷ¹ Γ → Bool
  | .verum => true
  | _ => false

theorem isVerumStep_of_stepOf {Θ Γ : LK.Sequent ℒₒᵣ} {s : ⊢ᴸᴷ¹ Θ} {D : ⊢ᴸᴷ¹ Γ}
    (h : StepOf s D) (hD : isVerumStep D = true) : isVerumStep s = true := by
  induction h with
  | refl => exact hD
  | _ => simp [isVerumStep] at hD

/-- the derivation of ⊤ from no axioms -/
def verumProof : 𝗣𝗔.Proof ⊤ := ⟨0, by simp, (LK.Derivation.verum : ⊢ᴸᴷ¹ ⦃(⊤ : Proposition ℒₒᵣ)⦄)⟩

/-- (a) not empty: ⊤ is Clay-derivable (no axioms, the one-step verum derivation, no t cell). -/
theorem clayDerives_verum : ClayDerives ⊤ := by
  refine ⟨verumProof, LK.Derivation.IsCutFree.verum, ?_, ?_⟩
  · intro Γ a b ρ τ d h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this
  · intro Γ a b ρ s h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this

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

/-! ### Data-carrying ancestry (bookkeeping on LK occurrences; the descent above is unchanged).
  Same family as AncEq / AncNe, plus the record of where the ∀ eigenvariable sits: = end, the x slot of the t level
  is a free variable; ≠ end, the k slot (from level 2 on) is a free variable. -/

lemma matrix_on_lineD (w : Fin 3 → SyntacticTerm ℒₒᵣ) :
    ∃ (ρ : Semiproposition ℒₒᵣ 1),
      (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ σ_SAT_matrix : Semiproposition ℒₒᵣ 1) =
        ((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
          ⇜ ![#0, Rew.bShift (w 0), Rew.bShift (w 1)]) ⋏ ρ := by
  refine ⟨(Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹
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

def AncEqD (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 3 → SyntacticTerm ℒₒᵣ, (∃ m, w 0 = &m) ∧
    φ = (Rew.embSubsts w ▹ (∃¹ σ_SAT_matrix : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))

def AncNeD (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (∼σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ, (∃ m, w 0 = &m) ∧
    φ = (Rew.embSubsts w ▹ (∼(∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 3 → SyntacticTerm ℒₒᵣ, (∃ m, w 1 = &m) ∧
    φ = (Rew.embSubsts w ▹ (∼(∃¹ σ_SAT_matrix) : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))

def StopEqD (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ (m : ℕ) (b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1),
    ψ = ((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜ ![#0, &m, b]) ⋏ ρ

def StopNeD (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ (a : SyntacticSemiterm ℒₒᵣ 1) (m : ℕ) (ρ : Semiproposition ℒₒᵣ 1),
    ψ = ∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, &m]) ⋏ ρ)

theorem ancEqD_moves :
    (∀ θ, AncEqD θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncEqD θ → AncEqD (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEqD (∃¹ ψ) → StopEqD ψ ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncEqD (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEqD (∀¹ ψ) → False ∨ AncEqD (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, -, rfl⟩)
    · left; rw [σ_SAT_unfold, embSubsts_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_all]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, ⟨m, hm⟩, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨m + 1, by simp [hm]⟩, app_embSubsts Rew.shift w _⟩))
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, ⟨m, hm⟩, h⟩)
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
      obtain ⟨ρ, hρ⟩ := matrix_on_lineD w
      refine ⟨m, Rew.bShift (w 1), ρ, ?_⟩
      rw [hρ, hm]; simp
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, -, h⟩)
    · rw [σ_SAT_unfold, embSubsts_exs] at h; simp at h
    · rw [embSubsts_exs] at h; simp at h
    · rw [embSubsts_all] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inr (Or.inr ⟨_, ⟨0, by simp⟩, app_embSubsts Rew.free _ _⟩))
    · rw [embSubsts_exs] at h; simp at h

theorem ancNeD_moves :
    (∀ θ, AncNeD θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncNeD θ → AncNeD (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNeD (∃¹ ψ) → False ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncNeD (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNeD (∀¹ ψ) → StopNeD ψ ∨ AncNeD (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩)
    · right; rw [σ_SAT_unfold, embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_neg_all]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, ⟨m, hm⟩, rfl⟩ | ⟨w, ⟨m, hm⟩, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, ⟨m + 1, by simp [hm]⟩, app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨m + 1, by simp [hm]⟩, app_embSubsts Rew.shift w _⟩))
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, ⟨m, hm⟩, h⟩ | ⟨w, -, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_all] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inr (Or.inr ⟨_, ⟨m, by simp [hm]⟩, app_embSubsts (Rew.subst ![t]) _ _⟩))
    · rw [embSubsts_neg_exs] at h; simp at h
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, -, h⟩ | ⟨w, ⟨m, hm⟩, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.free _ _⟩)
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inr (Or.inl ⟨_, ⟨0, by simp⟩, app_embSubsts Rew.free _ _⟩))
    · rw [embSubsts_neg_all] at h; simp at h
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      left; subst h'
      obtain ⟨ρ, hρ⟩ := matrix_on_lineD w
      refine ⟨Rew.bShift (w 0), m, ρ, ?_⟩
      rw [hm] at hρ
      simp only [Rew.bShift_fvar] at hρ
      rw [← hρ]; simp

open Classical in
theorem descent_eq_data (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (m : ℕ) (b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
      (τ : SyntacticTerm ℒₒᵣ)
      (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
            ⇜ ![#0, &m, b]) ⋏ ρ)/[τ]⦄),
      StepOf (LK.Derivation.exs d) p.derivation := by
  obtain ⟨hq, hsh, hex, hal⟩ := ancEqD_moves
  rcases family_or_drop AncEqD StopEqD (fun _ => False) hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, ⟨m, b, ρ, rfl⟩, hs⟩ | ⟨Δ, ψ, s, hF, hs⟩ | ⟨e⟩
  · exact ⟨Δ, m, b, ρ, t, s, hs⟩
  · exact hF.elim
  · exact (not_drop_family hCon p AncEqD (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim

open Classical in
theorem descent_ne_data (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof (∼σ_SAT))
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (a : SyntacticSemiterm ℒₒᵣ 1) (m : ℕ) (ρ : Semiproposition ℒₒᵣ 1)
      (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
            Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, &m]) ⋏ ρ))⦄),
      StepOf (LK.Derivation.all s) p.derivation := by
  obtain ⟨hq, hsh, hex, hal⟩ := ancNeD_moves
  rcases family_or_drop AncNeD (fun _ => False) StopNeD hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃∼σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, hF, hs⟩ | ⟨Δ, ψ, s, ⟨a, m, ρ, rfl⟩, hs⟩ | ⟨e⟩
  · exact hF.elim
  · exact ⟨Δ, a, m, ρ, s, hs⟩
  · exact (not_drop_family hCon p AncNeD (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim


/-! ### bookkeeping: the = end line also records that the k term has no x eigenvariable (∃k before ∀x). -/
lemma mem_fv_shift (t : SyntacticTerm ℒₒᵣ) (x : ℕ) :
    x ∈ (Rew.shift t).freeVariables ↔ ∃ y ∈ t.freeVariables, x = y + 1 := by
  induction t with
  | bvar i => exact i.elim0
  | fvar y => simp [eq_comm]
  | func f v ih =>
    rw [Rew.func, Semiterm.freeVariables_func, Semiterm.freeVariables_func]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩; obtain ⟨y, hy, rfl⟩ := (ih i).1 hi; exact ⟨y, ⟨i, hy⟩, rfl⟩
    · rintro ⟨y, ⟨i, hy⟩, rfl⟩; exact ⟨i, (ih i).2 ⟨y, hy, rfl⟩⟩
lemma succ_nmem_fv_shift {t : SyntacticTerm ℒₒᵣ} {m : ℕ} (h : m ∉ t.freeVariables) :
    m + 1 ∉ (Rew.shift t).freeVariables := by
  rw [mem_fv_shift]; rintro ⟨y, hy, hm⟩; cases hm; exact h hy
lemma zero_nmem_fv_shift (t : SyntacticTerm ℒₒᵣ) : 0 ∉ (Rew.shift t).freeVariables := by
  rw [mem_fv_shift]; rintro ⟨y, -, h⟩; omega

def AncEqK (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 3 → SyntacticTerm ℒₒᵣ, (∃ m, w 0 = &m ∧ m ∉ (w 1).freeVariables) ∧
    φ = (Rew.embSubsts w ▹ (∃¹ σ_SAT_matrix : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))

def StopEqK (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ (m : ℕ) (k0 : SyntacticTerm ℒₒᵣ) (ρ : Semiproposition ℒₒᵣ 1), m ∉ k0.freeVariables ∧
    ψ = ((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
      ⇜ ![#0, &m, Rew.bShift k0]) ⋏ ρ

theorem ancEqK_moves :
    (∀ θ, AncEqK θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncEqK θ → AncEqK (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEqK (∃¹ ψ) → StopEqK ψ ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncEqK (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEqK (∀¹ ψ) → False ∨ AncEqK (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, -, rfl⟩)
    · left; rw [σ_SAT_unfold, embSubsts_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_all]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, ⟨m, hm, hk⟩, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨m + 1, by simp [hm], succ_nmem_fv_shift hk⟩,
        app_embSubsts Rew.shift w _⟩))
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, ⟨m, hm, hk⟩, h⟩)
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
      obtain ⟨ρ, hρ⟩ := matrix_on_lineD w
      refine ⟨m, w 1, ρ, hk, ?_⟩
      rw [hρ, hm]; simp
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, -, h⟩)
    · rw [σ_SAT_unfold, embSubsts_exs] at h; simp at h
    · rw [embSubsts_exs] at h; simp at h
    · rw [embSubsts_all] at h
      injection h with h0 h'
      right; subst h'
      refine Or.inr (Or.inr (Or.inr ⟨_, ⟨0, by simp, ?_⟩, app_embSubsts Rew.free _ _⟩))
      simpa using zero_nmem_fv_shift (w 0)
    · rw [embSubsts_exs] at h; simp at h

/-! ### data at the endpoints: the k slot is fixed once, before the n-range. -/

/-- = end: the k term the proof hands (∃k sits outside ∀x) contains no x eigenvariable &m (Foundation's all rule
  makes the eigenvariable the new &0 and shifts every older free variable), so k is chosen before n ranges. -/
theorem descent_eq_dataK (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (m : ℕ) (k0 : SyntacticTerm ℒₒᵣ) (ρ : Semiproposition ℒₒᵣ 1)
      (τ : SyntacticTerm ℒₒᵣ), m ∉ k0.freeVariables ∧
      ∃ d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
            ⇜ ![#0, &m, Rew.bShift k0]) ⋏ ρ)/[τ]⦄,
        StepOf (LK.Derivation.exs d) p.derivation := by
  classical
  obtain ⟨hq, hsh, hex, hal⟩ := ancEqK_moves
  rcases family_or_drop AncEqK StopEqK (fun _ => False) hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, ⟨m, k0, ρ, hk, rfl⟩, hs⟩ | ⟨Δ, ψ, s, hF, hs⟩ | ⟨e⟩
  · exact ⟨Δ, m, k0, ρ, t, hk, s, hs⟩
  · exact hF.elim
  · exact (not_drop_family hCon p AncEqK (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim

/-- = end C: k = value of k0 fixed by g first; n = the x eigenvariable ranges; 命题 A (iii)
  (`propA_compression` (iii), cited directly) at that fixed k supplies the n and W. -/
theorem secondCompressionTask_exs (m : ℕ) (k0 τ : SyntacticTerm ℒₒᵣ)
    (hk : m ∉ k0.freeVariables) :
    SecondCompressionTask (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 := by
  have hkb : ∀ (g : ℕ → ℕ) (x : ℕ) (e e' : Fin 1 → ℕ),
      Semiterm.val (s := Arithmetic.standardModel ℕ) e (Function.update g m x) (Rew.bShift k0) =
        Semiterm.val (s := Arithmetic.standardModel ℕ) e' g (Rew.bShift k0) := by
    intro g x e e'
    rw [Semiterm.val_bShift', Semiterm.val_bShift']
    rw [show (fun i : Fin 0 => e i.succ) = (fun i => e' i.succ) from funext (fun i => i.elim0)]
    apply Semiterm.val_eq_of_funEqOn
    intro i hi
    have : i ≠ m := fun h => hk (h ▸ hi)
    simp [Function.update, this]
  intro g r hr N
  -- k fixed first (its value under g); then n ranges: 命题 A (iii) at that fixed k
  obtain ⟨x, W, hx, hb⟩ := (propA_compression ((exsData &m (Rew.bShift k0) τ).2.1 g)).2.2 r hr N
  have hk' : (exsData &m (Rew.bShift k0) τ).2.1 (Function.update g m x) =
      (exsData &m (Rew.bShift k0) τ).2.1 g := by
    simp only [exsData]; exact hkb g x _ _
  have hx' : (exsData &m (Rew.bShift k0) τ).1 (Function.update g m x) = x := by
    simp [exsData]
  refine ⟨Function.update g m x, W, hk', ?_, ?_⟩ <;> rw [hx'] <;> assumption

/-- ≠ end, what the clause already gives (no sorry): any Clay-derivation of ∼σ_SAT must have a t-cell all step,
  k = the ∀k eigenvariable &m (a fixed arbitrary k), where C DOES NOT HOLD, i.e. at that fixed k the ∃x witness a does not
  range over unboundedly many n. -/
theorem ne_end_reduces (hCon : Entailment.Consistent 𝗣𝗔) (h : ClayDerives (∼σ_SAT)) :
    ∃ (p : 𝗣𝗔.Proof (∼σ_SAT)) (Γ : LK.Sequent ℒₒᵣ) (a : SyntacticSemiterm ℒₒᵣ 1) (m : ℕ)
      (ρ : Semiproposition ℒₒᵣ 1)
      (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
            Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, &m]) ⋏ ρ))⦄),
      StepOf (LK.Derivation.all s) p.derivation ∧ ¬ SecondCompressionTask (allData a &m).1 (allData a &m).2.1 := by
  obtain ⟨p, hp, _, hAll⟩ := h
  obtain ⟨Γ, a, m, ρ, s, hs⟩ := descent_ne_data hCon p hp
  exact ⟨p, Γ, a, m, ρ, s, hs, fun hC => no_lastMeetAt_of_range hC (hAll Γ a &m ρ s hs)⟩

theorem clay_eq_end (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives σ_SAT := by
  rintro ⟨p, hp, hExs, _⟩
  obtain ⟨Γ, m, k0, ρ, τ, hk, d, hd⟩ := descent_eq_dataK hCon p hp
  exact no_lastMeetAt_of_range (secondCompressionTask_exs m k0 τ hk) (hExs Γ &m (Rew.bShift k0) ρ τ d hd)

/-! ## the ∼ end judged against the TARGET the step negates.
   : to reach ≠ the cell must stop at “目标没有达成”. The target is “k fixed (∃k before ∀n), every n
  within n^k + k” (σ_SAT's ∀x at that k). The step that negates it is the ∃x step of ∼(∀x ∃t matrix): its body is
  ∀t ∼(matrix) at x = #0, k = w 0, e = w 1. Its completion is judged on the target's own n-range at that fixed k,
  not on the single witness the proof writes in. By 命题 A (iii) at that fixed k, the target hands the shortcut
  the second compression, which is again 1-bit work under the same fixed limit (命题 F): no last round, so the
  step cannot stop. n^k + k compresses nothing. A t cell about a single white-box n keeps the clause on
  its own data and is satisfiable (reading fits directly). -/

/-- body of a step that negates the target (at fixed k = w 0, machine e = w 1): ∀t ∼(U(t, #0, k) ⋏ …), x = #0. -/
noncomputable def negTargetBody (w : Fin 2 → SyntacticTerm ℒₒᵣ) : Semiproposition ℒₒᵣ 1 :=
  (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ (∼(∃¹ σ_SAT_matrix) : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 1)

/-- the target's data at fixed k (∃k before ∀n): k is read from the tail of the assignment only (fixed first);
  n is coordinate 0, the target's own ∀x range, untouched by k. The handed t is n^k + k itself. -/
def targetData (k0 : SyntacticTerm ℒₒᵣ) :
    ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) :=
  let kb := fun f : ℕ → ℕ => Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (fun i => f (i + 1)) k0
  (fun f => f 0, kb, fun f => polyBound (f 0) (kb f))

/-- “目标没有达成” completed: the cell computed to completion over the target it negates. -/
def targetNegDone (k0 : SyntacticTerm ℒₒᵣ) : Prop :=
  lastMeetAt (targetData k0).1 (targetData k0).2.1 (targetData k0).2.2

/-- Clay-rule derivability with the ∼ judgment: as `ClayDerives`, plus: a step negating the target is completed only
  when “目标没有达成” is computed to completion over that target (k fixed). -/
def ClayDerivesT (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ,
    LK.Derivation.IsCutFree p.derivation ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → tCellDoneExs a b τ) ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation → tCellDoneAll a b) ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → targetNegDone (w 0))

theorem clayDerivesT_verum : ClayDerivesT ⊤ := by
  refine ⟨verumProof, LK.Derivation.IsCutFree.verum, ?_, ?_, ?_⟩
  · intro Γ a b ρ τ d h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this
  · intro Γ a b ρ s h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this
  · intro Γ w x d h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this

/-- (char. 1) the target-negation clause is not met exactly via the second-compression task on the target range. -/
theorem targetNegDone_iff (k0 : SyntacticTerm ℒₒᵣ) :
    targetNegDone k0 ↔ ¬ SecondCompressionTask (targetData k0).1 (targetData k0).2.1 :=
  (lastMeetAt_iff _ _ _).trans ⟨fun h => h.1, fun h => ⟨h, fun _ => le_rfl⟩⟩

/-- on the target range with k fixed first, 命题 A (iii) at that k (cited directly) gives the task. -/
theorem secondCompressionTask_target (k0 : SyntacticTerm ℒₒᵣ) :
    SecondCompressionTask (targetData k0).1 (targetData k0).2.1 := by
  intro g r hr N
  obtain ⟨x, W, hx, hW⟩ := (propA_compression ((targetData k0).2.1 g)).2.2 r hr N
  refine ⟨Function.update g 0 x, W, ?_, ?_, ?_⟩
  · simp only [targetData]
    congr 1
  · simpa [targetData] using hx
  · simpa [targetData] using hW

/-- the step negating the target cannot stop (from char. 1 and 命题 A (iii) at the fixed k). -/
theorem not_targetNegDone (k0 : SyntacticTerm ℒₒᵣ) : ¬ targetNegDone k0 :=
  fun h => (targetNegDone_iff k0).1 h (secondCompressionTask_target k0)

/-- contrast (not meeting it comes from the unbounded n-range, not from the inductive): on any data whose n-range is
  bounded, the same clause HOLDS once the handed t meets the limit. -/
theorem lastMeetAt_of_bounded (xa kb t0 : (ℕ → ℕ) → ℕ) (hB : ∃ B, ∀ f, inputLen (xa f) ≤ B)
    (hm : meets xa kb t0) : lastMeetAt xa kb t0 := by
  refine (lastMeetAt_iff _ _ _).2 ⟨fun h => ?_, hm⟩
  obtain ⟨B, hB⟩ := hB
  obtain ⟨f, W, -, hN, -⟩ := h (fun _ => 0) 1 one_pos (B + 1)
  have := hB f
  omega

/-- the same target at the same fixed k, but cut to a bounded n-range |n| ≤ B (other n sent to 0). -/
def targetDataUpTo (k0 : SyntacticTerm ℒₒᵣ) (B : ℕ) :
    ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ) :=
  let kb := fun f : ℕ → ℕ => Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (fun i => f (i + 1)) k0
  let xa := fun f : ℕ → ℕ => if inputLen (f 0) ≤ B then f 0 else 0
  (xa, kb, fun f => polyBound (xa f) (kb f))

def targetNegDoneUpTo (k0 : SyntacticTerm ℒₒᵣ) (B : ℕ) : Prop :=
  lastMeetAt (targetDataUpTo k0 B).1 (targetDataUpTo k0 B).2.1 (targetDataUpTo k0 B).2.2

/-- bounded-range satisfiability: “目标没有达成” over a bounded n-range at fixed k CAN be completed. So the ∼ clause
  is not met on the real target only because its n-range is unbounded (命题 A (iii) at fixed k), not by shape. -/
theorem targetNegDoneUpTo_holds (k0 : SyntacticTerm ℒₒᵣ) (B : ℕ) : targetNegDoneUpTo k0 B := by
  refine lastMeetAt_of_bounded _ _ _ ⟨B + inputLen 0, fun f => ?_⟩ (fun _ => le_rfl)
  simp only [targetDataUpTo]
  split_ifs with h <;> omega

/-- (char. 2) a t cell about a single white-box n (its x term closed; k any term, held fixed) is satisfiable: the clause HOLDS. -/
theorem tCellDoneAll_closed (a0 b0 : SyntacticTerm ℒₒᵣ) (ha : a0.freeVariables = ∅) :
    tCellDoneAll (Rew.bShift a0) (Rew.bShift b0) := by
  have hconst : ∀ (t : SyntacticTerm ℒₒᵣ), t.freeVariables = ∅ → ∀ (e e' : Fin 1 → ℕ) (f f' : ℕ → ℕ),
      Semiterm.val (s := Arithmetic.standardModel ℕ) e f (Rew.bShift t) =
        Semiterm.val (s := Arithmetic.standardModel ℕ) e' f' (Rew.bShift t) := by
    intro t ht e e' f f'
    rw [Semiterm.val_bShift', Semiterm.val_bShift']
    rw [show (fun i : Fin 0 => e i.succ) = (fun i => e' i.succ) from funext (fun i => i.elim0)]
    apply Semiterm.val_eq_of_funEqOn
    intro i hi
    simp [Semiterm.FVar?, ht] at hi
  refine (lastMeetAt_iff _ _ _).2 ⟨fun h => ?_, fun _ => le_rfl⟩
  obtain ⟨f, W, -, hN, -⟩ := h (fun _ => 0) 1 one_pos
    (inputLen ((allData (Rew.bShift a0) (Rew.bShift b0)).1 (fun _ => 0)) + 1)
  have : (allData (Rew.bShift a0) (Rew.bShift b0)).1 f = (allData (Rew.bShift a0) (Rew.bShift b0)).1 (fun _ => 0) := by
    simp only [allData]; exact hconst a0 ha _ _ _ _
  rw [this] at hN; omega

/-- (char. 2') the n = 1 cell (x = the numeral of `encode [false]`, |x| = 1; any k): satisfiable. -/
theorem tCellDoneAll_n_one (b0 : SyntacticTerm ℒₒᵣ) :
    tCellDoneAll (Rew.bShift (Rew.emb (Semiterm.Operator.numeral ℒₒᵣ (Encodable.encode [false]) :
      Semiterm ℒₒᵣ Empty 0) : SyntacticTerm ℒₒᵣ)) (Rew.bShift b0) :=
  tCellDoneAll_closed _ b0 Semiterm.freeVariables_emb

/-- bookkeeping: the line of ∼σ_SAT down to the ∃x level (the step negating the target is the stop). -/
def AncNeX (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (∼σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 2) : Proposition ℒₒᵣ))

def StopNeX (ψ : Semiproposition ℒₒᵣ 1) : Prop := ∃ w : Fin 2 → SyntacticTerm ℒₒᵣ, ψ = negTargetBody w

theorem ancNeX_moves :
    (∀ θ, AncNeX θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncNeX θ → AncNeX (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNeX (∃¹ ψ) → StopNeX ψ ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncNeX (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNeX (∀¹ ψ) → False ∨ AncNeX (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · right; rw [σ_SAT_unfold, embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_neg_all]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr ⟨_, app_embSubsts Rew.shift w _⟩)
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_all] at h
      injection h with h0 h'
      left; subst h'
      exact ⟨w, rfl⟩
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.free _ _⟩)
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inr ⟨_, app_embSubsts Rew.free _ _⟩)
    · rw [embSubsts_neg_all] at h; simp at h

/-- bookkeeping descent: every cut-free proof of ∼σ_SAT has the ∃x step that negates the target (the line of
  ∼σ_SAT is not dropped, by hCon). -/
theorem descent_ne_target (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof (∼σ_SAT))
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
      (d : ⊢ᴸᴷ¹ Γ + ⦃(negTargetBody w)/[x]⦄), StepOf (LK.Derivation.exs d) p.derivation := by
  classical
  obtain ⟨hq, hsh, hex, hal⟩ := ancNeX_moves
  rcases family_or_drop AncNeX StopNeX (fun _ => False) hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃∼σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, ⟨w, rfl⟩, hs⟩ | ⟨Δ, ψ, s, hF, hs⟩ | ⟨e⟩
  · exact ⟨Δ, w, t, s, hs⟩
  · exact hF.elim
  · exact (not_drop_family hCon p AncNeX (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim

/-- ≠ end. Intended proof: `descent_ne_target` gives the ∃x step negating the target at k = w 0; the third clause
  demands `targetNegDone (w 0)`; `not_targetNegDone` (命题 A (iii) at that fixed k + loop) refutes it. -/
theorem clay_ne_endT (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesT (∼σ_SAT) := by
  rintro ⟨p, hp, -, -, hT⟩
  obtain ⟨Γ, w, x, d, hd⟩ := descent_ne_target hCon p hp
  exact not_targetNegDone (w 0) (hT Γ w x d hd)

/-- = end unchanged: ClayDerivesT only adds a conjunct. hCon only. -/
theorem clay_eq_endT (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesT σ_SAT := by
  rintro ⟨p, hp, hE, hA, -⟩
  exact clay_eq_end hCon ⟨p, hp, hE, hA⟩

theorem clay_coreT (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesT σ_SAT ∧ ¬ ClayDerivesT (∼σ_SAT) :=
  ⟨clay_eq_endT hCon, clay_ne_endT hCon⟩

/-! ## Step 1 (diagnostic): the = end for an arbitrary decision predicate L.
  σ_L := ∃e ∃k ∀x ∃t (PolyBound(t,x,k) ⋏ ρ0) for ANY 4-ary arithmetic formula ρ0; σ_SAT is ρ0 =
  (AcceptsWithin(e,x,t) ↔ Sat(x)); σ_L for a predicate L is ρ0 = (AcceptsWithin(e,x,t) ↔ L(x)), e.g. L = 2-SAT,
  L x := False, L x := True. The clauses never read ρ0. -/

noncomputable def matL (ρ0 : ArithmeticSemisentence 4) : ArithmeticSemisentence 4 := polyBoundGraph /[#0, #1, #2] ⋏ ρ0
noncomputable def σL (ρ0 : ArithmeticSemisentence 4) : ArithmeticSentence := ∃¹ ∃¹ ∀¹ ∃¹ matL ρ0
lemma σL_unfold (ρ0 : ArithmeticSemisentence 4) :
    (σL ρ0 : ArithmeticSemisentence 0) = ∃¹ (∃¹ ∀¹ ∃¹ matL ρ0 : ArithmeticSemisentence 1) := rfl
/-- σ_SAT is the instance ρ0 = (AcceptsWithin ↔ Sat). -/
theorem σ_SAT_eq_σL : σ_SAT = σL ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1])) := rfl

lemma matrix_on_lineL (ρ0 : ArithmeticSemisentence 4) (w : Fin 3 → SyntacticTerm ℒₒᵣ) :
    ∃ (ρ : Semiproposition ℒₒᵣ 1),
      (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ matL ρ0 : Semiproposition ℒₒᵣ 1) =
        ((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
          ⇜ ![#0, Rew.bShift (w 0), Rew.bShift (w 1)]) ⋏ ρ := by
  refine ⟨(Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ ρ0 : Semiproposition ℒₒᵣ 1), ?_⟩
  unfold matL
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


def AncEqL (ρ0 : ArithmeticSemisentence 4) (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (σL ρ0 : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∃¹ ∀¹ ∃¹ matL ρ0 : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∀¹ ∃¹ matL ρ0 : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 3 → SyntacticTerm ℒₒᵣ, (∃ m, w 0 = &m ∧ m ∉ (w 1).freeVariables) ∧
    φ = (Rew.embSubsts w ▹ (∃¹ matL ρ0 : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))

theorem ancEqL_moves (ρ0 : ArithmeticSemisentence 4) :
    (∀ θ, AncEqL ρ0 θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncEqL ρ0 θ → AncEqL ρ0 (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEqL ρ0 (∃¹ ψ) → StopEqK ψ ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncEqL ρ0 (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEqL ρ0 (∀¹ ψ) → False ∨ AncEqL ρ0 (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, -, rfl⟩)
    · left; rw [σL_unfold ρ0, embSubsts_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_all]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, ⟨m, hm, hk⟩, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨m + 1, by simp [hm], succ_nmem_fv_shift hk⟩,
        app_embSubsts Rew.shift w _⟩))
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, ⟨m, hm, hk⟩, h⟩)
    · rw [σL_unfold ρ0, embSubsts_exs] at h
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
      obtain ⟨ρ, hρ⟩ := matrix_on_lineL ρ0 w
      refine ⟨m, w 1, ρ, hk, ?_⟩
      rw [hρ, hm]; simp
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, -, h⟩)
    · rw [σL_unfold ρ0, embSubsts_exs] at h; simp at h
    · rw [embSubsts_exs] at h; simp at h
    · rw [embSubsts_all] at h
      injection h with h0 h'
      right; subst h'
      refine Or.inr (Or.inr (Or.inr ⟨_, ⟨0, by simp, ?_⟩, app_embSubsts Rew.free _ _⟩))
      simpa using zero_nmem_fv_shift (w 0)
    · rw [embSubsts_exs] at h; simp at h


theorem descent_eq_dataL (ρ0 : ArithmeticSemisentence 4) (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof (σL ρ0))
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (m : ℕ) (k0 : SyntacticTerm ℒₒᵣ) (ρ : Semiproposition ℒₒᵣ 1)
      (τ : SyntacticTerm ℒₒᵣ), m ∉ k0.freeVariables ∧
      ∃ d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
            ⇜ ![#0, &m, Rew.bShift k0]) ⋏ ρ)/[τ]⦄,
        StepOf (LK.Derivation.exs d) p.derivation := by
  classical
  obtain ⟨hq, hsh, hex, hal⟩ := ancEqL_moves ρ0
  rcases family_or_drop (AncEqL ρ0) StopEqK (fun _ => False) hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃σL ρ0⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, ⟨m, k0, ρ, hk, rfl⟩, hs⟩ | ⟨Δ, ψ, s, hF, hs⟩ | ⟨e⟩
  · exact ⟨Δ, m, k0, ρ, t, hk, s, hs⟩
  · exact hF.elim
  · exact (not_drop_family hCon p (AncEqL ρ0) (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim


/-- Step 1 result: the = end holds for EVERY ρ0, i.e. for every decision predicate L in the target
  (2-SAT, L = False, L = True included). hCon only. -/
theorem clay_eq_end_any (ρ0 : ArithmeticSemisentence 4) (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesT (σL ρ0) := by
  rintro ⟨p, hp, hExs, -, -⟩
  obtain ⟨Γ, m, k0, ρ, τ, hk, d, hd⟩ := descent_eq_dataL ρ0 hCon p hp
  exact no_lastMeetAt_of_range (secondCompressionTask_exs m k0 τ hk) (hExs Γ &m (Rew.bShift k0) ρ τ d hd)

/-- instances: L x := True and L x := False (trivially decidable). -/
theorem clay_eq_end_true (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesT (σL ((acceptsWithinFormula /[#3, #1, #0]) 🡘 ⊤)) := clay_eq_end_any _ hCon
theorem clay_eq_end_false (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesT (σL ((acceptsWithinFormula /[#3, #1, #0]) 🡘 ⊥)) := clay_eq_end_any _ hCon
/-- even the target with no reading condition at all (ρ0 = ⊤). -/
theorem clay_eq_end_clockOnly (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesT (σL ⊤) := clay_eq_end_any _ hCon


/-! ## Step 2 (statement draft): a trigger tied to the predicate in the target.
   : region A “本来就进得去” (the first step fits n^k + k directly), region B (fits after the time
  compression), region C (loop). 2-SAT is region A (layer (1)): in 3-SAT the 1-bit reading meets a conflict
  cycle. The only faithful way to say “the first step fits directly” for the predicate L at a fixed k is: some
  machine reads L within n^k + k. -/

/-- region A at a fixed k: the first step fits directly — some machine reads L within n^k + k for every n. -/
def FirstStepFits (L : ℕ → Prop) (k : ℕ) : Prop := ∃ e, ∀ x, acceptsWithin e x (polyBound x k) ↔ L x

/-- proposed predicate-tied trigger: the second compression is the target's task only when, at the step's fixed k,
  the first step does not fit directly; and then (命题 A (iii)) the n-range hands it over. -/
def SecondCompressionTaskL (L : ℕ → Prop) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  (∀ g, ¬ FirstStepFits L (kb g)) ∧ SecondCompressionTask xa kb

/-- where it breaks, proved: for L = 3-SAT (SatNat), “the first step never fits at any fixed k” is EXACTLY
  ¬ ClayPVersusNP, i.e. P ≠ NP (a lower bound on every machine). -/
theorem firstStep_never_fits_SAT_iff : (∀ k, ¬ FirstStepFits SatNat k) ↔ ¬ Millennium.ClayPVersusNP := by
  rw [← nat_models_σ_SAT_iff, nat_models_σ_SAT_iff_exists]
  constructor
  · rintro h ⟨e, k, he⟩; exact h k ⟨e, he⟩
  · rintro h k ⟨e, he⟩; exact h ⟨e, k, he⟩

/-- the new trigger at a step only fires if no machine fits at that step's k: any use of it at the = end for
  3-SAT carries “no machine reads SAT within n^k + k” at that k. -/
theorem secondCompressionTaskL_gives_no_fit (L : ℕ → Prop) (xa kb : (ℕ → ℕ) → ℕ)
    (h : SecondCompressionTaskL L xa kb) (g : ℕ → ℕ) : ¬ FirstStepFits L (kb g) := h.1 g

/-- and if P = NP holds with exponent k*, the new trigger is OFF at every step whose k is k*. -/
theorem secondCompressionTaskL_off_of_fit (L : ℕ → Prop) (xa kb : (ℕ → ℕ) → ℕ) (g : ℕ → ℕ)
    (hfit : FirstStepFits L (kb g)) : ¬ SecondCompressionTaskL L xa kb := fun h => h.1 g hfit

/-! ## cut-free connected through Foundation's `hauptsatz`. -/

/-- every PA proof, cuts allowed, has a cut-free PA proof of the same sentence from the same axioms. -/
noncomputable def cutFreeProof {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : 𝗣𝗔.Proof φ :=
  ⟨p.axioms, p.axioms_mem, (LK.Derivation.Canonical.hauptsatz p.derivation).val⟩

theorem cutFreeProof_isCutFree {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) :
    LK.Derivation.IsCutFree (cutFreeProof p).derivation :=
  (LK.Derivation.Canonical.hauptsatz p.derivation).property

/-- the step requirements (算完 at t cells, and at the step negating the target) on a given proof. -/
def ClaySteps {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → tCellDoneExs a b τ) ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation → tCellDoneAll a b) ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → targetNegDone (w 0))

theorem clayDerivesT_iff (φ : Sentence ℒₒᵣ) :
    ClayDerivesT φ ↔ ∃ p : 𝗣𝗔.Proof φ, LK.Derivation.IsCutFree p.derivation ∧ ClaySteps p := Iff.rfl

/-- requirement read on the hauptsatz normal form of ANY PA proof (cuts allowed in p). -/
def ClayDerivesH (φ : Sentence ℒₒᵣ) : Prop := ∃ p : 𝗣𝗔.Proof φ, ClaySteps (cutFreeProof p)

theorem clayDerivesH_to_T {φ : Sentence ℒₒᵣ} : ClayDerivesH φ → ClayDerivesT φ :=
  fun ⟨p, h⟩ => ⟨cutFreeProof p, cutFreeProof_isCutFree p, h⟩

/-- any PA proof of σ_SAT (cuts allowed): its hauptsatz form contains the delivery step (∃t at the t cell, x the
  ∀x eigenvariable, k a term without it). hCon only. -/
theorem delivery_step_of_any_proof (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (m : ℕ) (k0 : SyntacticTerm ℒₒᵣ) (ρ : Semiproposition ℒₒᵣ 1)
      (τ : SyntacticTerm ℒₒᵣ), m ∉ k0.freeVariables ∧
      ∃ d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
            ⇜ ![#0, &m, Rew.bShift k0]) ⋏ ρ)/[τ]⦄,
        StepOf (LK.Derivation.exs d) (cutFreeProof p).derivation :=
  descent_eq_dataK hCon (cutFreeProof p) (cutFreeProof_isCutFree p)

/-- any PA proof of ∼σ_SAT (cuts allowed): its hauptsatz form contains the step negating the target. hCon only. -/
theorem negTarget_step_of_any_proof (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof (∼σ_SAT)) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
      (d : ⊢ᴸᴷ¹ Γ + ⦃(negTargetBody w)/[x]⦄), StepOf (LK.Derivation.exs d) (cutFreeProof p).derivation :=
  descent_ne_target hCon (cutFreeProof p) (cutFreeProof_isCutFree p)

theorem clay_coreH (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesH σ_SAT ∧ ¬ ClayDerivesH (∼σ_SAT) :=
  ⟨fun h => clay_eq_endT hCon (clayDerivesH_to_T h), fun h => clay_ne_endT hCon (clayDerivesH_to_T h)⟩


/-! ## (a): the endpoint on PLAIN PA proofs; requirements read on a cut-free normal form of the proof;
  cut-free is now a theorem (Foundation `hauptsatz`), not a conjunct of the definition. -/

/-- a cut-free normal form of p: a cut-free PA proof of the same sentence from the same axioms. -/
def CutFreeForm {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Type :=
  {q : 𝗣𝗔.Proof φ // LK.Derivation.IsCutFree q.derivation ∧ q.axioms = p.axioms}

/-- theorem, not definition: every PA proof (cuts allowed) has a cut-free normal form (hauptsatz). -/
noncomputable def hauptsatzForm {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : CutFreeForm p :=
  ⟨cutFreeProof p, cutFreeProof_isCutFree p, rfl⟩

theorem cutFreeForm_nonempty {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Nonempty (CutFreeForm p) := ⟨hauptsatzForm p⟩

/-- endpoint on plain PA proofs: some PA proof p whose cut-free normal form meets the step requirements
  (算完 at t cells = rule-derived requirement, paper 2.2.1 第三/第四, 2.2.4 第八; and the step negating the target). -/
def ClayDerivesP (φ : Sentence ℒₒᵣ) : Prop := ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClaySteps q.val

theorem clayDerivesP_iff_T (φ : Sentence ℒₒᵣ) : ClayDerivesP φ ↔ ClayDerivesT φ := by
  constructor
  · rintro ⟨p, q, h⟩; exact ⟨q.val, q.property.1, h⟩
  · rintro ⟨q, hq, h⟩; exact ⟨q, ⟨q, hq, rfl⟩, h⟩

theorem clayDerivesP_verum : ClayDerivesP ⊤ := (clayDerivesP_iff_T ⊤).2 clayDerivesT_verum

theorem clay_coreP (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesP σ_SAT ∧ ¬ ClayDerivesP (∼σ_SAT) :=
  ⟨fun h => clay_eq_endT hCon ((clayDerivesP_iff_T _).1 h), fun h => clay_ne_endT hCon ((clayDerivesP_iff_T _).1 h)⟩

/-! ## (b): DRAFT layer gate, exactly as stated: the second compression is a task only when the
  first step's fit is NOT already a given/derived result at that cell (2-SAT: a given machine with its bound, layer
  (1), paper 2.2.5 第一–第三; 3-SAT: the fit is still the target, 仍要做成, layer (2), 2.2.5 第四–第七).
  Read inside the derivation: at a cell, “already derived” = the derivation carries a derivation of that cell's
  premise (machine/time term τ with its bound and its reading). -/

/-- the cell's fit is already a derived result in the derivation (the premise of the step is derived). -/
def DerivedAt (Δ : LK.Sequent ℒₒᵣ) : Prop := Nonempty (⊢ᴸᴷ¹ Δ)

def LayerSteps {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
        ¬ DerivedAt (Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄) → tCellDoneExs a b τ) ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation →
        ¬ DerivedAt (Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄) → tCellDoneAll a b) ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
        ¬ DerivedAt (Γ + ⦃(negTargetBody w)/[x]⦄) → targetNegDone (w 0))

def ClayDerivesLayer (φ : Sentence ℒₒᵣ) : Prop := ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, LayerSteps q.val

/-- the gate never opens inside a derivation: at every step the premise IS derived (the step's own premise). -/
theorem layerSteps_always {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : LayerSteps p :=
  ⟨fun _ _ _ _ _ d _ h => (h ⟨d⟩).elim, fun _ _ _ _ s _ h => (h ⟨s⟩).elim, fun _ _ _ d _ h => (h ⟨d⟩).elim⟩

/-- hence the gated endpoint is exactly plain PA-provability. -/
theorem clayDerivesLayer_iff (φ : Sentence ℒₒᵣ) : ClayDerivesLayer φ ↔ Nonempty (𝗣𝗔.Proof φ) :=
  ⟨fun ⟨p, _, _⟩ => ⟨p⟩, fun ⟨p⟩ => ⟨p, hauptsatzForm p, layerSteps_always _⟩⟩

/-- 2-SAT (and every L, trivial L included) is NOT blocked: any PA proof of σL ρ0 (for 2-SAT: Krom 1967 /
  Aspvall–Plass–Tarjan 1979 formalised in PA, an explicit given machine) passes the gated requirement. -/
theorem layer_not_blocked (ρ0 : ArithmeticSemisentence 4) (p : 𝗣𝗔.Proof (σL ρ0)) : ClayDerivesLayer (σL ρ0) :=
  (clayDerivesLayer_iff _).2 ⟨p⟩

/-- the gate is not P ≠ NP: it is decided (closed) at every step of every proof without reference to
  ClayPVersusNP; and the gated = end is exactly “PA has no proof of σ_SAT”, i.e. the endpoint itself. -/
theorem layer_eq_end_iff : ¬ ClayDerivesLayer σ_SAT ↔ IsEmpty (𝗣𝗔.Proof σ_SAT) := by
  rw [clayDerivesLayer_iff]; exact not_nonempty_iff

theorem layer_ne_end_iff : ¬ ClayDerivesLayer (∼σ_SAT) ↔ IsEmpty (𝗣𝗔.Proof (∼σ_SAT)) := by
  rw [clayDerivesLayer_iff]; exact not_nonempty_iff


/-! ## thought experiment (NOT wired into any endpoint).
  Fix a legal k (once, Cook 1.3) and a shortcut that removes a fixed fraction of the brute-force assignment-check
  amount, leaving the fixed ratio r > 0 (r = 1/100: “直接省去百分之九十九”). W is the brute-force amount, NOT the run
  time of any decision procedure: for an input with m variables the brute force checks 2^m assignments; we write
  m ≥ n/c (n = input length, c > 0 fixed by the encoding / instance family), so W(n) = 2^(n/c). -/

theorem two_rpow_div_eq (c : ℝ) (n : ℕ) : (2:ℝ) ^ ((n:ℝ) / c) = ((2:ℝ) ^ (1 / c)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1; ring

/-- exponential vs. the fixed polynomial: for every fixed k, c > 0, r > 0, eventually r · 2^(n/c) > n^k + k. -/
theorem fixedRatio_exceeds (k : ℕ) (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((n:ℝ) ^ k + k) < r * (2:ℝ) ^ ((n:ℝ) / c) := by
  set b : ℝ := (2:ℝ) ^ (1 / c) with hb
  have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity)
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt k hb1
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hb1
  have hsum : Filter.Tendsto (fun n : ℕ => ((n:ℝ) ^ k + k) / b ^ n) Filter.atTop (nhds 0) := by
    have := h1.add (h0.const_mul (k:ℝ))
    rw [show (0:ℝ) + (k:ℝ) * 0 = 0 by ring] at this
    refine this.congr (fun n => ?_)
    simp only [pow_zero]; ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hsum.eventually (gt_mem_nhds hr))
  refine ⟨N, fun n hn => ?_⟩
  have hpos : 0 < b ^ n := pow_pos (by linarith) n
  have := hN n hn
  rw [two_rpow_div_eq, ← hb]
  rw [div_lt_iff₀ hpos] at this
  linarith

/-- (1) 3-SAT environment: a shortcut with any fixed nonzero leftover ratio r, at any legal k, still leaves
  r · W(n) above n^k + k for every input of length ≥ N. (Explicit W; strengthens `propA_compression` (iii), whose W
  is only existential: here W = 2^(n/c) and the inequality holds for ALL long inputs, not just some.) -/
theorem thoughtExperiment_3SAT (k : ℕ) (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ inputLen x → (polyBound x k : ℝ) < r * (2:ℝ) ^ ((inputLen x : ℝ) / c) := by
  obtain ⟨N, hN⟩ := fixedRatio_exceeds k c hc r hr
  exact ⟨N, fun x hx => by simpa [polyBound] using hN (inputLen x) hx⟩

/-- the “省去百分之九十九” instance (r = 1/100). -/
theorem thoughtExperiment_99 (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ inputLen x → (polyBound x k : ℝ) < (1/100) * (2:ℝ) ^ ((inputLen x : ℝ) / c) :=
  thoughtExperiment_3SAT k c hc _ (by norm_num)

/-- and it gives the (iii) shape of `propA_compression` with an explicit W. -/
theorem thoughtExperiment_propA_iii (k : ℕ) (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 < r) (N : ℕ) :
    ∃ x : ℕ, N ≤ inputLen x ∧ (polyBound x k : ℝ) < r * (2:ℝ) ^ ((inputLen x : ℝ) / c) := by
  obtain ⟨N', hN'⟩ := thoughtExperiment_3SAT k c hc r hr
  obtain ⟨x, hx⟩ := inputLen_unbounded (max N N')
  exact ⟨x, le_trans (le_max_left _ _) hx, hN' x (le_trans (le_max_right _ _) hx)⟩

/-- (3) 2-SAT environment, same experiment: the brute-force amount of 2-SAT is the same 2^m, so the same
  inequality holds verbatim — the number fact does not distinguish 2-SAT from 3-SAT. (2-SAT escapes because its
  known shortcut — Krom 1967 / Aspvall–Plass–Tarjan 1979, not formalised here — does not leave a fixed ratio of 2^m:
  it leaves only polynomial work, i.e. the first compression fits n^k + k directly.) -/
theorem thoughtExperiment_2SAT (k : ℕ) (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ inputLen x → (polyBound x k : ℝ) < r * (2:ℝ) ^ ((inputLen x : ℝ) / c) :=
  thoughtExperiment_3SAT k c hc r hr

/-- (2) weaker, honest version (see report): reading all n input cells, one cell per step, fits the clock for
  every legal k ≥ 1 — n itself always enters the count. The locality lemma “if acceptance depends on bit i then
  t ≥ i” for `acceptsWithin` is NOT proved here. -/
theorem inputLen_le_polyBound (x k : ℕ) (hk : 1 ≤ k) : inputLen x ≤ polyBound x k := by
  unfold polyBound
  rcases Nat.eq_zero_or_pos (inputLen x) with h | h
  · rw [h]; exact Nat.zero_le _
  · exact le_add_right (Nat.le_self_pow (by omega) _)


/-! ## clause forcing (unit-forcing), DRAFT gate. Structural fact about clauses only; not a machine
  bound, not wired into any endpoint. -/

structure Lit where
  v : ℕ
  pos : Bool
deriving DecidableEq

def Lit.eval (a : ℕ → Bool) (l : Lit) : Bool := if l.pos then a l.v else !a l.v

def clauseSat (a : ℕ → Bool) (C : List Lit) : Prop := ∃ l ∈ C, l.eval a = true

/-- setting literal l false in clause C forces some other literal of C to be true. -/
def Forces (C : List Lit) (l : Lit) : Prop :=
  ∃ l' ∈ C, l' ≠ l ∧ ∀ a : ℕ → Bool, l.eval a = false → clauseSat a C → l'.eval a = true

lemma Lit.eval_false_of {a : ℕ → Bool} {l : Lit} (h : a l.v = !l.pos) : l.eval a = false := by
  cases hp : l.pos <;> simp_all [Lit.eval]

lemma Lit.eval_true_of {a : ℕ → Bool} {l : Lit} (h : a l.v = l.pos) : l.eval a = true := by
  cases hp : l.pos <;> simp_all [Lit.eval]

/-- (i) a width-2 clause forces: l false ⇒ the other literal true (the implication of 2-SAT). -/
theorem width2_forces (l l' : Lit) (h : l.v ≠ l'.v) : Forces [l, l'] l := by
  refine ⟨l', by simp, fun e => h (congrArg Lit.v e).symm, fun a hl ⟨m, hm, hme⟩ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · rw [hl] at hme; exact absurd hme (by simp)
  · exact hme

/-- the assignment making l and x false and y true (distinct variables). -/
def asg3 (l x y : Lit) : ℕ → Bool := fun v => if v = l.v then !l.pos else if v = x.v then !x.pos else y.pos

lemma asg3_spec (l x y : Lit) (hlx : l.v ≠ x.v) (hly : l.v ≠ y.v) (hxy : x.v ≠ y.v) :
    (asg3 l x y |> fun a => l.eval a = false ∧ x.eval a = false ∧ y.eval a = true) := by
  refine ⟨Lit.eval_false_of (by simp [asg3]), Lit.eval_false_of (by simp [asg3, Ne.symm hlx]),
    Lit.eval_true_of (by simp [asg3, Ne.symm hly, Ne.symm hxy])⟩

/-- (ii) a width-3 clause does NOT force: with l false, both remaining literals stay open. -/
theorem width3_not_forces (l l1 l2 : Lit) (h01 : l.v ≠ l1.v) (h02 : l.v ≠ l2.v) (h12 : l1.v ≠ l2.v) :
    ¬ Forces [l, l1, l2] l := by
  rintro ⟨l', hl', hne, hf⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with rfl | rfl | rfl
  · exact hne rfl
  · obtain ⟨a0, a1, a2⟩ := asg3_spec l l' l2 h01 h02 h12
    have := hf _ a0 ⟨l2, by simp, a2⟩
    rw [a1] at this; exact absurd this (by simp)
  · obtain ⟨a0, a1, a2⟩ := asg3_spec l l' l1 h02 h01 (Ne.symm h12)
    have := hf _ a0 ⟨l1, by simp, a2⟩
    rw [a1] at this; exact absurd this (by simp)

/-- (ii') the residual 2-choice, exhibited: with l false, (l1 true, l2 false) and (l1 false, l2 true) both
  satisfy the clause. -/
theorem width3_residual (l l1 l2 : Lit) (h01 : l.v ≠ l1.v) (h02 : l.v ≠ l2.v) (h12 : l1.v ≠ l2.v) :
    ∃ a b : ℕ → Bool,
      (l.eval a = false ∧ l1.eval a = true ∧ l2.eval a = false ∧ clauseSat a [l, l1, l2]) ∧
      (l.eval b = false ∧ l1.eval b = false ∧ l2.eval b = true ∧ clauseSat b [l, l1, l2]) := by
  obtain ⟨a0, a2, a1⟩ := asg3_spec l l2 l1 h02 h01 (Ne.symm h12)
  obtain ⟨b0, b1, b2⟩ := asg3_spec l l1 l2 h01 h02 h12
  exact ⟨_, _, ⟨a0, a1, a2, l1, by simp, a1⟩, ⟨b0, b1, b2, l2, by simp, b2⟩⟩

/-- DRAFT gate: the second-compression task is gated on the clause width w of the target's predicate:
  w ≤ 2 (every clause forces, 2-SAT) ⇒ gate off; w ≥ 3 (no forcing, 3-SAT) ⇒ the (iii) task applies.
  NOT wired into ClayDerivesT / any endpoint. -/
def SecondCompressionTaskW (w : ℕ) (xa kb : (ℕ → ℕ) → ℕ) : Prop := 3 ≤ w ∧ SecondCompressionTask xa kb

/-- 2-SAT is not blocked by the gate. -/
theorem gateW_off_two (xa kb : (ℕ → ℕ) → ℕ) : ¬ SecondCompressionTaskW 2 xa kb := fun h => absurd h.1 (by decide)

/-- at w = 3 the gate is exactly the earlier (iii) task — decided by a numeral, no reference to ClayPVersusNP. -/
theorem gateW_three_iff (xa kb : (ℕ → ℕ) → ℕ) : SecondCompressionTaskW 3 xa kb ↔ SecondCompressionTask xa kb :=
  ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩

/-- caveat, proved: a Horn 3-clause (¬x ∨ ¬y ∨ z) also does not force when z is set false — Horn-SAT is in P,
  so a width gate fires on a polynomial problem too (3-XOR likewise). -/
theorem horn3_not_forces (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Forces [⟨z, true⟩, ⟨x, false⟩, ⟨y, false⟩] ⟨z, true⟩ :=
  width3_not_forces _ _ _ (Ne.symm hxz) (Ne.symm hyz) hxy


/-! ## Schaefer (1978) via polymorphisms. Boolean relations as Bool-valued predicates on tuples. Not wired. -/

/-- R ⊆ Bool^w is closed under f : Bool^m → Bool applied coordinatewise. -/
def Closed {w m : ℕ} (R : (Fin w → Bool) → Bool) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ ts : Fin m → Fin w → Bool, (∀ i, R (ts i) = true) → R (fun j => f (fun i => ts i j)) = true

instance {w m : ℕ} (R : (Fin w → Bool) → Bool) (f : (Fin m → Bool) → Bool) : Decidable (Closed R f) := by
  unfold Closed; infer_instance

/-- the six Schaefer operations. -/
def op0 : (Fin 1 → Bool) → Bool := fun _ => false
def op1 : (Fin 1 → Bool) → Bool := fun _ => true
def opAnd : (Fin 2 → Bool) → Bool := fun t => t 0 && t 1
def opOr : (Fin 2 → Bool) → Bool := fun t => t 0 || t 1
def opMaj : (Fin 3 → Bool) → Bool := fun t => (t 0 && t 1) || (t 0 && t 2) || (t 1 && t 2)
def opMin : (Fin 3 → Bool) → Bool := fun t => xor (xor (t 0) (t 1)) (t 2)

/-- clause relation with sign pattern s (s j = true: positive literal): some coordinate agrees with s. -/
def clauseRel {w : ℕ} (s : Fin w → Bool) : (Fin w → Bool) → Bool :=
  fun t => (List.finRange w).any (fun j => t j == s j)

/-- affine relation x ⊕ y ⊕ z = b. -/
def xorRel (b : Bool) : (Fin 3 → Bool) → Bool := fun t => xor (xor (t 0) (t 1)) (t 2) == b

def posCount {w : ℕ} (s : Fin w → Bool) : ℕ := (List.finRange w).countP (fun j => s j)

/-- (2a) every 2-clause relation is closed under majority. -/
theorem twoClause_maj : ∀ s : Fin 2 → Bool, Closed (clauseRel s) opMaj := by decide

/-- (2b) every Horn 3-clause (≤ 1 positive literal) is closed under AND. -/
theorem horn3_and : ∀ s : Fin 3 → Bool, posCount s ≤ 1 → Closed (clauseRel s) opAnd := by decide

/-- (2c) every dual-Horn 3-clause (≤ 1 negative literal) is closed under OR. -/
theorem dualHorn3_or : ∀ s : Fin 3 → Bool, 2 ≤ posCount s → Closed (clauseRel s) opOr := by decide

/-- (2d) x ⊕ y ⊕ z = b is closed under minority. -/
theorem xor_min : ∀ b : Bool, Closed (xorRel b) opMin := by
  intro b ts h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [xorRel, opMin, beq_iff_eq] at h0 h1 h2 ⊢
  revert h0 h1 h2
  generalize ts 0 0 = a0; generalize ts 0 1 = a1; generalize ts 0 2 = a2
  generalize ts 1 0 = b0; generalize ts 1 1 = b1; generalize ts 1 2 = b2
  generalize ts 2 0 = c0; generalize ts 2 1 = c1; generalize ts 2 2 = c2
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> cases c0 <;> cases c1 <;>
    cases c2 <;> cases b <;> simp

/-- (2e) 0-valid / 1-valid relations (any arity) are closed under the constants. -/
theorem zeroValid_op0 {w : ℕ} (R : (Fin w → Bool) → Bool) (h : R (fun _ => false) = true) : Closed R op0 :=
  fun _ _ => h
theorem oneValid_op1 {w : ℕ} (R : (Fin w → Bool) → Bool) (h : R (fun _ => true) = true) : Closed R op1 :=
  fun _ _ => h

def pos3 : Fin 3 → Bool := fun _ => true
def neg3 : Fin 3 → Bool := fun _ => false

/-- (3) explicit witnesses: the 3-SAT clause language is closed under none of the six. -/
theorem sat3_not_op0 : ¬ Closed (clauseRel pos3) op0 :=        -- (1,0,0) ↦ (0,0,0)
  fun h => absurd (h (fun _ => ![true, false, false]) (by decide)) (by decide)
theorem sat3_not_op1 : ¬ Closed (clauseRel neg3) op1 :=        -- (0,1,1) ↦ (1,1,1) for ¬a∨¬b∨¬c
  fun h => absurd (h (fun _ => ![false, true, true]) (by decide)) (by decide)
theorem sat3_not_and : ¬ Closed (clauseRel pos3) opAnd :=      -- (1,1,0) ∧ (0,0,1) = (0,0,0)
  fun h => absurd (h ![![true, true, false], ![false, false, true]] (by decide)) (by decide)
theorem sat3_not_or : ¬ Closed (clauseRel neg3) opOr :=        -- (0,0,1) ∨ (1,1,0) = (1,1,1)
  fun h => absurd (h ![![false, false, true], ![true, true, false]] (by decide)) (by decide)
theorem sat3_not_maj : ¬ Closed (clauseRel pos3) opMaj :=      -- maj((1,0,0),(0,1,0),(0,0,1)) = (0,0,0)
  fun h => absurd (h ![![true, false, false], ![false, true, false], ![false, false, true]] (by decide)) (by decide)
theorem sat3_not_min : ¬ Closed (clauseRel pos3) opMin :=      -- min((1,1,0),(1,0,1),(0,1,1)) = (0,0,0)
  fun h => absurd (h ![![true, true, false], ![true, false, true], ![false, true, true]] (by decide)) (by decide)

/-- constraint languages: finite lists of relations of any arity. -/
abbrev Lang := List (Σ w : ℕ, (Fin w → Bool) → Bool)

def ClosedL {m : ℕ} (L : Lang) (f : (Fin m → Bool) → Bool) : Prop := ∀ R ∈ L, Closed R.2 f

/-- Schaefer's six closure properties. -/
def SchaeferTractable (L : Lang) : Prop :=
  ClosedL L op0 ∨ ClosedL L op1 ∨ ClosedL L opAnd ∨ ClosedL L opOr ∨ ClosedL L opMaj ∨ ClosedL L opMin

def twoSATLang : Lang := [⟨2, clauseRel ![true, true]⟩, ⟨2, clauseRel ![true, false]⟩,
  ⟨2, clauseRel ![false, true]⟩, ⟨2, clauseRel ![false, false]⟩]
def hornLang : Lang := [⟨3, clauseRel ![false, false, false]⟩, ⟨3, clauseRel ![true, false, false]⟩,
  ⟨3, clauseRel ![false, true, false]⟩, ⟨3, clauseRel ![false, false, true]⟩]
def dualHornLang : Lang := [⟨3, clauseRel ![true, true, true]⟩, ⟨3, clauseRel ![false, true, true]⟩,
  ⟨3, clauseRel ![true, false, true]⟩, ⟨3, clauseRel ![true, true, false]⟩]
def xorLang : Lang := [⟨3, xorRel false⟩, ⟨3, xorRel true⟩]
/-- all 8 sign patterns of a 3-clause. -/
def threeSATLang : Lang := (List.finRange 8).map fun i =>
  ⟨3, clauseRel ![i.val.testBit 0, i.val.testBit 1, i.val.testBit 2]⟩

theorem schaefer_twoSAT : SchaeferTractable twoSATLang := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  intro R hR; simp only [twoSATLang, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl <;> exact twoClause_maj _

theorem schaefer_horn : SchaeferTractable hornLang := by
  refine Or.inr (Or.inr (Or.inl ?_))
  intro R hR; simp only [hornLang, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl <;> exact horn3_and _ (by decide)

theorem schaefer_dualHorn : SchaeferTractable dualHornLang := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
  intro R hR; simp only [dualHornLang, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl <;> exact dualHorn3_or _ (by decide)

theorem schaefer_xor : SchaeferTractable xorLang := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
  intro R hR; simp only [xorLang, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl <;> exact xor_min _

lemma pos3_mem : (⟨3, clauseRel pos3⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ threeSATLang := by
  simp only [threeSATLang, List.mem_map]
  refine ⟨7, List.mem_finRange _, ?_⟩
  have : (![(7 : Fin 8).val.testBit 0, (7 : Fin 8).val.testBit 1, (7 : Fin 8).val.testBit 2] : Fin 3 → Bool) = pos3 := by
    funext j; fin_cases j <;> rfl
  rw [this]

lemma neg3_mem : (⟨3, clauseRel neg3⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ threeSATLang := by
  simp only [threeSATLang, List.mem_map]
  refine ⟨0, List.mem_finRange _, ?_⟩
  have : (![(0 : Fin 8).val.testBit 0, (0 : Fin 8).val.testBit 1, (0 : Fin 8).val.testBit 2] : Fin 3 → Bool) = neg3 := by
    funext j; fin_cases j <;> rfl
  rw [this]

/-- (3) the 3-SAT language has none of the six closure properties. -/
theorem not_schaefer_threeSAT : ¬ SchaeferTractable threeSATLang := by
  rintro (h | h | h | h | h | h)
  · exact sat3_not_op0 (h _ pos3_mem)
  · exact sat3_not_op1 (h _ neg3_mem)
  · exact sat3_not_and (h _ pos3_mem)
  · exact sat3_not_or (h _ neg3_mem)
  · exact sat3_not_maj (h _ pos3_mem)
  · exact sat3_not_min (h _ pos3_mem)

/-- (4) DRAFT gate (not wired): the second compression is a task only when the target's constraint language has none
  of Schaefer's six closure properties. -/
def SecondCompressionTaskS (L : Lang) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ¬ SchaeferTractable L ∧ SecondCompressionTask xa kb

theorem gateS_off_of_tractable (L : Lang) (h : SchaeferTractable L) (xa kb : (ℕ → ℕ) → ℕ) :
    ¬ SecondCompressionTaskS L xa kb := fun g => g.1 h

theorem gateS_off_twoSAT (xa kb) : ¬ SecondCompressionTaskS twoSATLang xa kb := gateS_off_of_tractable _ schaefer_twoSAT xa kb
theorem gateS_off_horn (xa kb) : ¬ SecondCompressionTaskS hornLang xa kb := gateS_off_of_tractable _ schaefer_horn xa kb
theorem gateS_off_dualHorn (xa kb) : ¬ SecondCompressionTaskS dualHornLang xa kb :=
  gateS_off_of_tractable _ schaefer_dualHorn xa kb
theorem gateS_off_xor (xa kb) : ¬ SecondCompressionTaskS xorLang xa kb := gateS_off_of_tractable _ schaefer_xor xa kb

/-- on for 3-SAT: there the gate is exactly the (iii) task; decided by finite closure checks, no ClayPVersusNP. -/
theorem gateS_threeSAT_iff (xa kb : (ℕ → ℕ) → ℕ) :
    SecondCompressionTaskS threeSATLang xa kb ↔ SecondCompressionTask xa kb :=
  ⟨fun h => h.2, fun h => ⟨not_schaefer_threeSAT, h⟩⟩


/-! ## (6) expressiveness. Not wired. -/

/-- every Boolean relation of arity w is the conjunction of the clauses excluding its non-members:
  for w = 3 these are 3-clauses (one per excluded tuple u, sign pattern ¬u). -/
theorem rel_eq_conj_clauses {w : ℕ} (R : (Fin w → Bool) → Bool) (t : Fin w → Bool) :
    R t = true ↔ ∀ u : Fin w → Bool, R u = false → clauseRel (fun j => !u j) t = true := by
  constructor
  · intro ht u hu
    have hne : t ≠ u := by rintro rfl; rw [ht] at hu; exact absurd hu (by simp)
    obtain ⟨j, hj⟩ : ∃ j, t j ≠ u j := by
      by_contra h; push_neg at h; exact hne (funext h)
    simp only [clauseRel, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
    exact ⟨j, by cases htj : t j <;> cases huj : u j <;> simp_all⟩
  · intro h
    by_contra hR
    have := h t (by simpa using hR)
    simp [clauseRel] at this

/-- a constraint atom over n variables: a relation of arity w and its scope. -/
structure Atom (n : ℕ) where
  w : ℕ
  rel : (Fin w → Bool) → Bool
  scope : Fin w → Fin n

/-- primitive-positive definition: ∃ auxiliaries, conjunction of atoms. -/
def ppRel {n a : ℕ} (atoms : List (Atom (n + a))) (t : Fin n → Bool) : Prop :=
  ∃ aux : Fin a → Bool, ∀ A ∈ atoms, A.rel (fun j => Fin.append t aux (A.scope j)) = true

def ClosedP {n m : ℕ} (R : (Fin n → Bool) → Prop) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ ts : Fin m → Fin n → Bool, (∀ i, R (ts i)) → R (fun j => f (fun i => ts i j))

lemma append_coord {n a m : ℕ} (f : (Fin m → Bool) → Bool) (ts : Fin m → Fin n → Bool)
    (auxs : Fin m → Fin a → Bool) (x : Fin (n + a)) :
    Fin.append (fun j => f (fun i => ts i j)) (fun k => f (fun i => auxs i k)) x =
      f (fun i => Fin.append (ts i) (auxs i) x) := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) x <;> simp

/-- polymorphisms are preserved by conjunction and existential projection (pp-definitions). -/
theorem pp_closed {n a m : ℕ} (atoms : List (Atom (n + a))) (f : (Fin m → Bool) → Bool)
    (h : ∀ A ∈ atoms, Closed A.rel f) : ClosedP (ppRel atoms) f := by
  intro ts hts
  choose auxs hauxs using hts
  refine ⟨fun k => f (fun i => auxs i k), fun A hA => ?_⟩
  have := h A hA (fun i j => Fin.append (ts i) (auxs i) (A.scope j)) (fun i => hauxs i A hA)
  simpa only [append_coord] using this

/-- R is pp-definable from language L. -/
def PPDefinable {w : ℕ} (L : Lang) (R : (Fin w → Bool) → Bool) : Prop :=
  ∃ (a : ℕ) (atoms : List (Atom (w + a))),
    (∀ A ∈ atoms, (⟨A.w, A.rel⟩ : Σ v : ℕ, (Fin v → Bool) → Bool) ∈ L) ∧ ∀ t, R t = true ↔ ppRel atoms t

/-- if every relation of L is closed under f and R is not, R is not pp-definable from L. -/
theorem not_ppDefinable_of_closed {w m : ℕ} (L : Lang) (f : (Fin m → Bool) → Bool) (hL : ClosedL L f)
    (R : (Fin w → Bool) → Bool) (hR : ¬ Closed R f) : ¬ PPDefinable L R := by
  rintro ⟨a, atoms, hmem, hiff⟩
  apply hR
  intro ts hts
  have hc := pp_closed atoms f (fun A hA => hL _ (hmem A hA)) ts (fun i => (hiff (ts i)).1 (hts i))
  exact (hiff _).2 hc

theorem twoSAT_closedL_maj : ClosedL twoSATLang opMaj := by
  intro R hR; simp only [twoSATLang, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl <;> exact twoClause_maj _
theorem horn_closedL_and : ClosedL hornLang opAnd := by
  intro R hR; simp only [hornLang, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl <;> exact horn3_and _ (by decide)
theorem dualHorn_closedL_or : ClosedL dualHornLang opOr := by
  intro R hR; simp only [dualHornLang, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl <;> exact dualHorn3_or _ (by decide)
theorem xor_closedL_min : ClosedL xorLang opMin := by
  intro R hR; simp only [xorLang, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl <;> exact xor_min _

/-- (a ∨ b ∨ c) is not pp-definable (any auxiliaries) from 2-clauses, Horn clauses, or XOR equations;
  (¬a ∨ ¬b ∨ ¬c) is not pp-definable from dual-Horn clauses. -/
theorem sat3_not_pp_twoSAT : ¬ PPDefinable twoSATLang (clauseRel pos3) :=
  not_ppDefinable_of_closed _ _ twoSAT_closedL_maj _ sat3_not_maj
theorem sat3_not_pp_horn : ¬ PPDefinable hornLang (clauseRel pos3) :=
  not_ppDefinable_of_closed _ _ horn_closedL_and _ sat3_not_and
theorem sat3_not_pp_xor : ¬ PPDefinable xorLang (clauseRel pos3) :=
  not_ppDefinable_of_closed _ _ xor_closedL_min _ sat3_not_min
theorem sat3neg_not_pp_dualHorn : ¬ PPDefinable dualHornLang (clauseRel neg3) :=
  not_ppDefinable_of_closed _ _ dualHorn_closedL_or _ sat3_not_or

lemma clause_mem_threeSAT (s : Fin 3 → Bool) :
    (⟨3, clauseRel s⟩ : Σ v : ℕ, (Fin v → Bool) → Bool) ∈ threeSATLang := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 8, (![i.val.testBit 0, i.val.testBit 1, i.val.testBit 2] : Fin 3 → Bool) = s := by
    revert s; decide
  simp only [threeSATLang, List.mem_map]
  exact ⟨i, List.mem_finRange _, by rw [hi]⟩

/-- every ternary Boolean relation is pp-definable from the 3-SAT language (no auxiliaries needed). -/
theorem every_ternary_pp_threeSAT (R : (Fin 3 → Bool) → Bool) : PPDefinable threeSATLang R := by
  classical
  let us := ((Finset.univ : Finset (Fin 3 → Bool)).filter (fun u => R u = false)).toList
  refine ⟨0, us.map (fun u => (⟨3, clauseRel (fun j => !u j), fun j => Fin.castAdd 0 j⟩ : Atom (3 + 0))),
    ?_, fun t => ?_⟩
  · intro A hA
    simp only [List.mem_map] at hA
    obtain ⟨u, -, rfl⟩ := hA
    exact clause_mem_threeSAT _
  · rw [rel_eq_conj_clauses]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun A hA => ?_⟩
      simp only [List.mem_map] at hA
      obtain ⟨u, hu, rfl⟩ := hA
      have hu' : R u = false := by simpa [us] using hu
      simpa [Fin.append_left] using h u hu'
    · rintro ⟨aux, h⟩ u hu
      have := h ⟨3, clauseRel (fun j => !u j), fun j => Fin.castAdd 0 j⟩
        (List.mem_map.2 ⟨u, by simp [us, hu], rfl⟩)
      have e : ∀ j : Fin 3, Fin.append t aux (Fin.castAdd 0 j) = t j := fun j => Fin.append_left t aux j
      simp only [e] at this
      exact this

/-! ## (7) STATEMENT DRAFT ONLY (comment; not code, not proved, not wired).

  Replace `SecondCompressionTask xa kb` by `SecondCompressionTaskS (langOf ρ0) xa kb` inside `MeetRound.again`
  (and hence inside lastMeetAt / tCellDoneExs / tCellDoneAll / targetNegDone) to get `ClayDerivesTS (Λ : Lang)`.
  Intended statements:

    theorem clay_eq_end_S (ρ0 : ArithmeticSemisentence 4) (Λ : Lang) (hΛ : ¬ SchaeferTractable Λ)
        (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesTS Λ (σL ρ0)
    theorem clay_eq_end_S_SAT (hCon) : ¬ ClayDerivesTS threeSATLang σ_SAT
    theorem clayDerivesTS_tractable (Λ) (hΛ : SchaeferTractable Λ) (ρ0) (p : 𝗣𝗔.Proof (σL ρ0)) :
        ClayDerivesTS Λ (σL ρ0)      -- 2-SAT / Horn / dual-Horn / XOR: not blocked (gate off ⇒ no further round)

  To re-prove: secondCompressionTask_exs (now needs hΛ), clay_eq_end / clay_eq_end_any / clay_eq_endT,
  secondCompressionTask_target, not_targetNegDone, clay_ne_endT, clay_coreT, lastMeetAt_of_bounded,
  tCellDoneAll_closed / _n_one, clayDerivesT_verum (unchanged shape); descent lemmas are untouched (syntactic).
  Missing for wiring: (i) `langOf : (target predicate / ρ0) → Lang` — the repo has no such map; σ_SAT's predicate is
  `SatNat` = `satBits` = general CNF-SAT of any width (`isEncCNF w ∧ (decCNF.decode w).Satisfiable`), whose
  language contains threeSATLang; (ii) `SATΓ (Λ : Lang) : ℕ → Prop` on encoded instances and a proof
  `SatNat = SATΓ (all clauses)`; (iii) a 2-SAT instance of σL (a 2-CNF satisfiability formula) — and for the
  non-blocking direction a PA proof of it (Krom / Aspvall–Plass–Tarjan), not formalised.
  NOT rule-derived: “no Schaefer closure ⇒ the second compression is unavoidable”. Schaefer gives NP-completeness
  of SAT(Λ), not SAT(Λ) ∉ P; asserting that every machine for such Λ needs the second compression is P ≠ NP. -/


/-! ## Part B: Pol(threeSATLang) = projections, at every arity. Not wired.
  Wording: a shortcut keeps working and what it saves stays saved; on 3-SAT, as n grows without bound,
  its remaining computation only exceeds the finite observation window n^k + k. -/

/-- a polymorphism of L preserves every relation pp-definable from L. -/
theorem closed_of_pp {w m : ℕ} (L : Lang) (f : (Fin m → Bool) → Bool) (hL : ClosedL L f)
    (R : (Fin w → Bool) → Bool) (hR : PPDefinable L R) : Closed R f := by
  obtain ⟨a, atoms, hmem, hiff⟩ := hR
  intro ts hts
  exact (hiff _).2 (pp_closed atoms f (fun A hA => hL _ (hmem A hA)) ts (fun i => (hiff (ts i)).1 (hts i)))

/-- so a polymorphism of the 3-SAT language preserves EVERY ternary relation. -/
theorem threeSAT_pol_all_ternary {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : ClosedL threeSATLang f)
    (R : (Fin 3 → Bool) → Bool) : Closed R f :=
  closed_of_pp _ f hf R (every_ternary_pp_threeSAT R)

def relZero : (Fin 3 → Bool) → Bool := fun t => !t 0
def relOne : (Fin 3 → Bool) → Bool := fun t => t 0
def relAnd : (Fin 3 → Bool) → Bool := fun t => t 2 == (t 0 && t 1)
def relOr : (Fin 3 → Bool) → Bool := fun t => t 2 == (t 0 || t 1)

lemma pol_zero {m} (f : (Fin m → Bool) → Bool) (h : Closed relZero f) : f (fun _ => false) = false := by
  have := h (fun _ _ => false) (fun _ => rfl); simpa [relZero] using this

lemma pol_one {m} (f : (Fin m → Bool) → Bool) (h : Closed relOne f) : f (fun _ => true) = true := by
  have := h (fun _ _ => true) (fun _ => rfl); simpa [relOne] using this

lemma pol_and {m} (f : (Fin m → Bool) → Bool) (h : Closed relAnd f) (x y : Fin m → Bool) :
    f (fun i => x i && y i) = (f x && f y) := by
  have := h (fun i => ![x i, y i, x i && y i]) (fun i => by simp [relAnd])
  simpa [relAnd] using this

lemma pol_or {m} (f : (Fin m → Bool) → Bool) (h : Closed relOr f) (x y : Fin m → Bool) :
    f (fun i => x i || y i) = (f x || f y) := by
  have := h (fun i => ![x i, y i, x i || y i]) (fun i => by simp [relOr])
  simpa [relOr] using this

/-- unit vector. -/
def unitV {m : ℕ} (i : Fin m) : Fin m → Bool := fun j => decide (j = i)

/-- every polymorphism of the full 3-SAT clause language is a projection (every arity m). -/
theorem pol_threeSAT_proj {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : ClosedL threeSATLang f) :
    ∃ i : Fin m, ∀ x, f x = x i := by
  have h0 := pol_zero f (threeSAT_pol_all_ternary f hf _)
  have h1 := pol_one f (threeSAT_pol_all_ternary f hf _)
  have hA := pol_and f (threeSAT_pol_all_ternary f hf _)
  have hO := pol_or f (threeSAT_pol_all_ternary f hf _)
  -- f ⊤ = sup of f on unit vectors
  have hsup : ∀ s : Finset (Fin m), f (fun j => decide (j ∈ s)) = s.sup (fun i => f (unitV i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sup_insert, ← ih]
      have : (fun j => decide (j ∈ insert a s)) = (fun j => unitV a j || decide (j ∈ s)) := by
        funext j; simp [unitV, Finset.mem_insert]
      rw [this, hO]; rfl
  have htop := hsup Finset.univ
  simp only [Finset.mem_univ, decide_true] at htop
  rw [h1] at htop
  obtain ⟨i, hi⟩ : ∃ i, f (unitV i) = true := by
    by_contra hno; push_neg at hno
    have : Finset.univ.sup (fun i => f (unitV i)) = false :=
      (Finset.sup_eq_bot_iff _ _).2 (fun i _ => by simpa using hno i)
    rw [this] at htop; exact absurd htop (by simp)
  refine ⟨i, fun x => ?_⟩
  cases hx : x i
  · have e : (fun j => x j && unitV i j) = fun _ => false := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hx, unitV]
      · simp [unitV, hj]
    have := hA x (unitV i); rw [e, h0, hi] at this; simpa using this.symm
  · have e : (fun j => x j || unitV i j) = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hx, unitV]
      · simp [unitV, hj]
    have := hO x (unitV i); rw [e, hi] at this; simpa using this

/-- conversely every projection is a polymorphism of every relation. -/
theorem proj_closed {w m : ℕ} (R : (Fin w → Bool) → Bool) (i : Fin m) : Closed R (fun x => x i) :=
  fun ts hts => hts i

/-- rule-level reading: combining any m solutions of 3-clause constraints coordinatewise by a polymorphism
  returns one of the inputs — the 3-SAT language gives no structure to build a new solution from old ones. -/
theorem threeSAT_combination_is_input {m w : ℕ} (f : (Fin m → Bool) → Bool) (hf : ClosedL threeSATLang f) :
    ∃ i : Fin m, ∀ ts : Fin m → Fin w → Bool, (fun j => f (fun i' => ts i' j)) = ts i := by
  obtain ⟨i, hi⟩ := pol_threeSAT_proj f hf
  exact ⟨i, fun ts => funext fun j => hi _⟩

/-- weak near-unanimity (arity m ≥ 2, idempotent). -/
def WNU {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  (∀ b, f (fun _ => b) = b) ∧
  ∀ (x y : Bool) (j j' : Fin m), f (Function.update (fun _ => y) j x) = f (Function.update (fun _ => y) j' x)

/-- 4-ary Siggers identity s(a,r,e,a) = s(r,a,r,e) (Kearnes–Marković–McKenzie form), idempotent. -/
def Siggers (f : (Fin 4 → Bool) → Bool) : Prop :=
  (∀ b, f (fun _ => b) = b) ∧ ∀ a r e : Bool, f ![a, r, e, a] = f ![r, a, r, e]

theorem no_WNU_threeSAT {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ f : (Fin m → Bool) → Bool, ClosedL threeSATLang f ∧ WNU f := by
  rintro ⟨f, hf, -, hw⟩
  obtain ⟨i, hi⟩ := pol_threeSAT_proj f hf
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  have := hw true false i j
  rw [hi, hi] at this
  simp [Function.update, hj.symm] at this

theorem no_Siggers_threeSAT : ¬ ∃ f, ClosedL threeSATLang f ∧ Siggers f := by
  rintro ⟨f, hf, -, hs⟩
  obtain ⟨i, hi⟩ := pol_threeSAT_proj f hf
  fin_cases i
  · have := hs true false false; rw [hi, hi] at this; simp at this
  · have := hs true false false; rw [hi, hi] at this; simp at this
  · have := hs false false true; rw [hi, hi] at this; simp at this
  · have := hs true false false; rw [hi, hi] at this; simp at this

/-- contrast: 2-SAT has a majority (a ternary WNU), Horn a binary WNU (AND), XOR a ternary WNU (minority). -/
theorem maj_WNU : WNU opMaj := by unfold WNU opMaj; decide
theorem and_WNU : WNU opAnd := by unfold WNU opAnd; decide
theorem min_WNU : WNU opMin := by unfold WNU opMin; decide


/-! ## Part C draft: the requirement on the shortcut's OWN process (“must be done”, not “can't be done”).
  By 1.2 the candidate's own process is computation that is not skipped; by 1.3 its steps count within n^k + k.
  Three readings of “the requirement applies to the candidate e” as a trigger. Not wired. -/

/-- the requirement on candidate e at the fixed k: its own run reads L within n^k + k. -/
def FitsWith (L : ℕ → Prop) (e k : ℕ) : Prop := ∀ x, acceptsWithin e x (polyBound x k) ↔ L x

theorem exists_fitsWith_iff (L : ℕ → Prop) (k : ℕ) : (∃ e, FitsWith L e k) ↔ FirstStepFits L k := Iff.rfl

/-- the requirement is literally the matrix of the target: ℕ ⊧ σ_SAT ↔ some candidate meets it at some k. -/
theorem requirement_is_target : ℕ↓[ℒₒᵣ] ⊧ σ_SAT ↔ ∃ e k, FitsWith SatNat e k := nat_models_σ_SAT_iff_exists

/-- reading (ii): trigger at the delivered candidate = “its process is not yet inside the window”. At a delivery
  step the delivered content IS FitsWith (the matrix), so the trigger is off there: it blocks nothing (2-SAT or 3-SAT). -/
def TrigDelivered (L : ℕ → Prop) (e k : ℕ) : Prop := ¬ FitsWith L e k

theorem trigDelivered_off (L : ℕ → Prop) (e k : ℕ) (h : FitsWith L e k) : ¬ TrigDelivered L e k := fun t => t h

/-- reading (iii): trigger = “no candidate meets the requirement” at k. For 3-SAT at every k this is ¬ ClayPVersusNP. -/
def TrigAll (L : ℕ → Prop) (k : ℕ) : Prop := ∀ e, ¬ FitsWith L e k

theorem trigAll_SAT_iff : (∀ k, TrigAll SatNat k) ↔ ¬ Millennium.ClayPVersusNP := by
  rw [← firstStep_never_fits_SAT_iff]
  exact forall_congr' fun k => ⟨fun h ⟨e, he⟩ => h e he, fun h e he => h ⟨e, he⟩⟩

/-- 2-SAT under reading (iii): if some candidate (APT) meets the requirement at k, the trigger is off at k. -/
theorem trigAll_off_of_fit (L : ℕ → Prop) (k e : ℕ) (h : FitsWith L e k) : ¬ TrigAll L k := fun t => t e h


/-! ## on any bounded n-range the computation falls inside the window (+k alone suffices);
  beyond some N_k it exceeds n^k + k. Matches 34c1dc8 `lastMeetAt_of_bounded` / `targetNegDoneUpTo_holds`
  (bounded n-range: 算完 holds) versus the unbounded range of the target. -/

theorem boundedRange_fits (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 < r) (N : ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, n ≤ N → r * (2:ℝ) ^ ((n:ℝ) / c) ≤ (n:ℝ) ^ k + k := by
  refine ⟨⌈r * (2:ℝ) ^ ((N:ℝ) / c)⌉₊, fun n hn => ?_⟩
  have h1 : r * (2:ℝ) ^ ((n:ℝ) / c) ≤ r * (2:ℝ) ^ ((N:ℝ) / c) := by
    gcongr
    norm_num
  have h2 := Nat.le_ceil (r * (2:ℝ) ^ ((N:ℝ) / c))
  have h3 : (0:ℝ) ≤ (n:ℝ) ^ ⌈r * (2:ℝ) ^ ((N:ℝ) / c)⌉₊ := by positivity
  linarith

theorem boundedRange_fits_input (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 < r) (N : ℕ) :
    ∃ k : ℕ, ∀ x : ℕ, inputLen x ≤ N → r * (2:ℝ) ^ ((inputLen x : ℝ) / c) ≤ (polyBound x k : ℝ) := by
  obtain ⟨k, hk⟩ := boundedRange_fits c hc r hr N
  exact ⟨k, fun x hx => by simpa [polyBound] using hk (inputLen x) hx⟩

/-- the observation window: every bounded range fits some k; every fixed k is exceeded beyond some N_k. -/
theorem observationWindow (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 < r) :
    (∀ N : ℕ, ∃ k : ℕ, ∀ n : ℕ, n ≤ N → r * (2:ℝ) ^ ((n:ℝ) / c) ≤ (n:ℝ) ^ k + k) ∧
    (∀ k : ℕ, ∃ Nk : ℕ, ∀ n : ℕ, Nk ≤ n → ((n:ℝ) ^ k + k) < r * (2:ℝ) ^ ((n:ℝ) / c)) :=
  ⟨boundedRange_fits c hc r hr, fun k => fixedRatio_exceeds k c hc r hr⟩

/-- optional: solution sets of XOR systems (any auxiliaries) are affine: closed under minority. -/
theorem xorSystem_closed_min {n a : ℕ} (atoms : List (Atom (n + a)))
    (h : ∀ A ∈ atoms, (⟨A.w, A.rel⟩ : Σ v : ℕ, (Fin v → Bool) → Bool) ∈ xorLang) :
    ClosedP (ppRel atoms) opMin :=
  pp_closed atoms opMin (fun A hA => xor_closedL_min _ (h A hA))


/-! ## ONE step vs TWO steps. Gate = “the language's polymorphisms are only projections”.
  Tractable languages supply a fixed bounded-arity combining operation (majority, AND, OR, minority): the
  shortcut's own process is given by the structure, so fitting n into n^k + k and fitting the process are the
  same act (one step). Under 3-SAT, Pol = projections (`pol_threeSAT_proj`): the structure supplies no rule for the
  shortcut's own process, which by 1.2 (not skipped) and 1.3 (counted within n^k + k) must itself be fitted — the
  second compression arises as a TASK (must be done), not as “cannot be done”. Not wired into MeetRound or any
  endpoint. -/

/-- the constraint language admits only projections as polymorphisms (every arity m). -/
def OnlyProjections (L : Lang) : Prop :=
  ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedL L f → ∃ i : Fin m, f = fun t => t i

/-- the gated task: the language is projection-only, and the (iii) task holds at the step's data. -/
def SecondCompressionTaskP (L : Lang) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  OnlyProjections L ∧ SecondCompressionTask xa kb

theorem onlyProjections_threeSAT : OnlyProjections threeSATLang := fun _ f hf =>
  let ⟨i, hi⟩ := pol_threeSAT_proj f hf; ⟨i, funext hi⟩

/-- a non-projection polymorphism switches the gate off (one step). -/
theorem not_onlyProjections_of {m : ℕ} (L : Lang) (f : (Fin m → Bool) → Bool) (hf : ClosedL L f)
    (hnp : ∀ i : Fin m, ∃ t, f t ≠ t i) : ¬ OnlyProjections L := by
  intro h
  obtain ⟨i, hi⟩ := h m f hf
  obtain ⟨t, ht⟩ := hnp i
  exact ht (congrFun hi t)

theorem opMaj_not_proj : ∀ i : Fin 3, ∃ t, opMaj t ≠ t i := by unfold opMaj; decide
theorem opAnd_not_proj : ∀ i : Fin 2, ∃ t, opAnd t ≠ t i := by unfold opAnd; decide
theorem opOr_not_proj : ∀ i : Fin 2, ∃ t, opOr t ≠ t i := by unfold opOr; decide
theorem opMin_not_proj : ∀ i : Fin 3, ∃ t, opMin t ≠ t i := by unfold opMin; decide

theorem not_onlyProjections_twoSAT : ¬ OnlyProjections twoSATLang :=
  not_onlyProjections_of _ _ twoSAT_closedL_maj opMaj_not_proj
theorem not_onlyProjections_horn : ¬ OnlyProjections hornLang :=
  not_onlyProjections_of _ _ horn_closedL_and opAnd_not_proj
theorem not_onlyProjections_dualHorn : ¬ OnlyProjections dualHornLang :=
  not_onlyProjections_of _ _ dualHorn_closedL_or opOr_not_proj
theorem not_onlyProjections_xor : ¬ OnlyProjections xorLang :=
  not_onlyProjections_of _ _ xor_closedL_min opMin_not_proj

theorem gateP_off_twoSAT (xa kb : (ℕ → ℕ) → ℕ) : ¬ SecondCompressionTaskP twoSATLang xa kb :=
  fun h => not_onlyProjections_twoSAT h.1
theorem gateP_off_horn (xa kb : (ℕ → ℕ) → ℕ) : ¬ SecondCompressionTaskP hornLang xa kb :=
  fun h => not_onlyProjections_horn h.1
theorem gateP_off_dualHorn (xa kb : (ℕ → ℕ) → ℕ) : ¬ SecondCompressionTaskP dualHornLang xa kb :=
  fun h => not_onlyProjections_dualHorn h.1
theorem gateP_off_xor (xa kb : (ℕ → ℕ) → ℕ) : ¬ SecondCompressionTaskP xorLang xa kb :=
  fun h => not_onlyProjections_xor h.1

/-- on for 3-SAT: exactly the (iii) task. Decided by a finite polymorphism computation; ClayPVersusNP never occurs. -/
theorem gateP_threeSAT_iff (xa kb : (ℕ → ℕ) → ℕ) :
    SecondCompressionTaskP threeSATLang xa kb ↔ SecondCompressionTask xa kb :=
  ⟨fun h => h.2, fun h => ⟨onlyProjections_threeSAT, h⟩⟩

/-- not empty, on side: at the free instance n with k fixed once, the gate holds for 3-SAT (命题 A (iii)). -/
theorem gateP_threeSAT_on (k : ℕ) :
    SecondCompressionTaskP threeSATLang (fun f => f 0) (fun _ => k) :=
  ⟨onlyProjections_threeSAT, secondCompressionTask_of_propA k⟩

/-- not empty, off side: on a bounded n-range (one closed instance) the gate is off even for 3-SAT,
  so “算完” holds there (as `lastMeetAt_closed` / `lastMeetAt_of_bounded`). -/
theorem gateP_off_closed (L : Lang) (x k : ℕ) :
    ¬ SecondCompressionTaskP L (fun _ => x) (fun _ => k) :=
  fun h => not_secondCompressionTask_closed x k h.2

theorem gateP_bounded_finishes (x k t : ℕ) (ht : t ≤ polyBound x k) :
    ¬ SecondCompressionTaskP threeSATLang (fun _ => x) (fun _ => k) ∧
      lastMeetAt (fun _ => x) (fun _ => k) (fun _ => t) :=
  ⟨gateP_off_closed _ x k, lastMeetAt_closed x k t ht⟩

/- Comment-only draft (NOT proved, NOT wired). With a map `langOf : (target predicate) → Lang` and
  `SecondCompressionTaskP (langOf φ)` in place of `SecondCompressionTask` inside MeetRound / the t-cell clauses,
  giving `ClayDerivesTP`:

    theorem clay_eq_end_P (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesTP σ_SAT
      -- langOf σ_SAT = threeSATLang; gateP_threeSAT_iff reduces it to the present clay_eq_endT.
    theorem clay_ne_end_P (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesTP (∼σ_SAT)
      -- same reduction to clay_ne_endT.
    theorem clayDerivesTP_twoSAT (p : 𝗣𝗔.Proof σ2) : ClayDerivesTP σ2
      -- σ2 = σL ρ2 for a 2-SAT predicate; gateP_off_twoSAT makes every t-cell clause hold (one step).

  Wiring still missing:
  (a) `langOf`: a map from the target predicate (the ρ0 inside σL ρ0) to its constraint language; at present Lang
      lives only on the meta level, no PA formula carries it.
  (b) `SatNat` as SAT(threeSATLang): a proof that the arithmetised SatNat is the CSP of threeSATLang under the
      Encodable coding (the CNF decoding must match `clauseRel`).
  (c) a 2-SAT instance `σ2 = σL ρ2`, its predicate `Sat2Nat` as SAT(twoSATLang), and an actual PA proof of σ2
      (a formalised linear-time 2-SAT machine, its `acceptsWithin` run bound, and its correctness, all inside PA).
  (d) re-proving the t-cell lemmas (`tCellDoneExs`, `tCellDoneAll`, `targetNegDone_iff`, the endpoint lemmas)
      with the gated task.
  Honest limit: “OnlyProjections ⇒ the second compression cannot be escaped by any machine” is NOT derived; for
  all machines it is P ≠ NP. The gate says only that the task is required (must be done). -/

end PCNPStep2

#print axioms PCNPStep2.clay_eq_end
#print axioms PCNPStep2.clay_eq_endT
#print axioms PCNPStep2.targetNegDone_iff
#print axioms PCNPStep2.secondCompressionTask_target
#print axioms PCNPStep2.not_targetNegDone
#print axioms PCNPStep2.tCellDoneAll_closed
#print axioms PCNPStep2.tCellDoneAll_n_one
#print axioms PCNPStep2.descent_ne_target
#print axioms PCNPStep2.clayDerivesT_verum
#print axioms PCNPStep2.clay_ne_endT
#print axioms PCNPStep2.clay_coreT
#print axioms PCNPStep2.lastMeetAt_of_bounded
#print axioms PCNPStep2.targetNegDoneUpTo_holds
#print axioms PCNPStep2.clay_eq_end_any
#print axioms PCNPStep2.clay_eq_end_true
#print axioms PCNPStep2.clay_eq_end_false
#print axioms PCNPStep2.clay_eq_end_clockOnly
#print axioms PCNPStep2.σ_SAT_eq_σL
#print axioms PCNPStep2.firstStep_never_fits_SAT_iff
#print axioms PCNPStep2.cutFreeProof_isCutFree
#print axioms PCNPStep2.delivery_step_of_any_proof
#print axioms PCNPStep2.negTarget_step_of_any_proof
#print axioms PCNPStep2.clay_coreH
#print axioms PCNPStep2.cutFreeForm_nonempty
#print axioms PCNPStep2.clayDerivesP_iff_T
#print axioms PCNPStep2.clayDerivesP_verum
#print axioms PCNPStep2.clay_coreP
#print axioms PCNPStep2.layerSteps_always
#print axioms PCNPStep2.clayDerivesLayer_iff
#print axioms PCNPStep2.layer_not_blocked
#print axioms PCNPStep2.layer_eq_end_iff
#print axioms PCNPStep2.layer_ne_end_iff
#print axioms PCNPStep2.fixedRatio_exceeds
#print axioms PCNPStep2.thoughtExperiment_3SAT
#print axioms PCNPStep2.thoughtExperiment_99
#print axioms PCNPStep2.thoughtExperiment_propA_iii
#print axioms PCNPStep2.thoughtExperiment_2SAT
#print axioms PCNPStep2.inputLen_le_polyBound
#print axioms PCNPStep2.width2_forces
#print axioms PCNPStep2.width3_not_forces
#print axioms PCNPStep2.width3_residual
#print axioms PCNPStep2.gateW_off_two
#print axioms PCNPStep2.gateW_three_iff
#print axioms PCNPStep2.horn3_not_forces
#print axioms PCNPStep2.twoClause_maj
#print axioms PCNPStep2.horn3_and
#print axioms PCNPStep2.dualHorn3_or
#print axioms PCNPStep2.xor_min
#print axioms PCNPStep2.zeroValid_op0
#print axioms PCNPStep2.oneValid_op1
#print axioms PCNPStep2.sat3_not_op0
#print axioms PCNPStep2.sat3_not_op1
#print axioms PCNPStep2.sat3_not_and
#print axioms PCNPStep2.sat3_not_or
#print axioms PCNPStep2.sat3_not_maj
#print axioms PCNPStep2.sat3_not_min
#print axioms PCNPStep2.schaefer_twoSAT
#print axioms PCNPStep2.schaefer_horn
#print axioms PCNPStep2.schaefer_dualHorn
#print axioms PCNPStep2.schaefer_xor
#print axioms PCNPStep2.not_schaefer_threeSAT
#print axioms PCNPStep2.gateS_off_twoSAT
#print axioms PCNPStep2.gateS_off_horn
#print axioms PCNPStep2.gateS_off_dualHorn
#print axioms PCNPStep2.gateS_off_xor
#print axioms PCNPStep2.gateS_threeSAT_iff
#print axioms PCNPStep2.rel_eq_conj_clauses
#print axioms PCNPStep2.pp_closed
#print axioms PCNPStep2.not_ppDefinable_of_closed
#print axioms PCNPStep2.sat3_not_pp_twoSAT
#print axioms PCNPStep2.sat3_not_pp_horn
#print axioms PCNPStep2.sat3_not_pp_xor
#print axioms PCNPStep2.sat3neg_not_pp_dualHorn
#print axioms PCNPStep2.clause_mem_threeSAT
#print axioms PCNPStep2.every_ternary_pp_threeSAT
#print axioms PCNPStep2.closed_of_pp
#print axioms PCNPStep2.threeSAT_pol_all_ternary
#print axioms PCNPStep2.pol_threeSAT_proj
#print axioms PCNPStep2.proj_closed
#print axioms PCNPStep2.threeSAT_combination_is_input
#print axioms PCNPStep2.no_WNU_threeSAT
#print axioms PCNPStep2.no_Siggers_threeSAT
#print axioms PCNPStep2.maj_WNU
#print axioms PCNPStep2.and_WNU
#print axioms PCNPStep2.min_WNU
#print axioms PCNPStep2.exists_fitsWith_iff
#print axioms PCNPStep2.requirement_is_target
#print axioms PCNPStep2.trigDelivered_off
#print axioms PCNPStep2.trigAll_SAT_iff
#print axioms PCNPStep2.trigAll_off_of_fit
#print axioms PCNPStep2.boundedRange_fits
#print axioms PCNPStep2.boundedRange_fits_input
#print axioms PCNPStep2.observationWindow
#print axioms PCNPStep2.xorSystem_closed_min
#print axioms PCNPStep2.onlyProjections_threeSAT
#print axioms PCNPStep2.not_onlyProjections_twoSAT
#print axioms PCNPStep2.not_onlyProjections_horn
#print axioms PCNPStep2.not_onlyProjections_dualHorn
#print axioms PCNPStep2.not_onlyProjections_xor
#print axioms PCNPStep2.gateP_off_twoSAT
#print axioms PCNPStep2.gateP_off_horn
#print axioms PCNPStep2.gateP_off_dualHorn
#print axioms PCNPStep2.gateP_off_xor
#print axioms PCNPStep2.gateP_threeSAT_iff
#print axioms PCNPStep2.gateP_threeSAT_on
#print axioms PCNPStep2.gateP_off_closed
#print axioms PCNPStep2.gateP_bounded_finishes
