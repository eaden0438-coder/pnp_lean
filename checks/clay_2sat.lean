/- 2-SAT/3-SAT diagnostic, copied from checks/clay_ne.lean (34c1dc8) + section.
     ∼-end draft, copied from checks/clay_reading_v2.lean (1fee86c) up to clay_core, then the section.
   Original header follows.
     STATEMENT DRAFT (not in build; proof bodies may be `sorry` in this draft only).
   Base: checks/clay_reading_v1.lean (1ea63cd). Unchanged: Gen section (family_or_drop), sanity checks,
   HasTCell, ancestry, descent, data-carrying ancestry/descent. Changed: only the 算完 clause and its trigger C.
    捷径从来没有失效；随着 n 无限大，在 3-SAT 环境下必须做第二步压缩，因为 1bit 的计算力跟不上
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

/-- the clause exactly: finished iff C fails at the step's data and the handed t meets U. -/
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

/-- C fails at any single closed instance (one n, k fixed): the n-range is bounded. -/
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

/-- C fails at n = 1 (stated separately for the audit). -/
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
  k = the ∀k eigenvariable &m (a fixed arbitrary k), where C FAILS, i.e. at that fixed k the ∃x witness a does not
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

/-- (char. 1) the target-negation clause fails exactly via the second-compression task on the target range. -/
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

/-- contrast (the failure comes from the unbounded n-range, not from the inductive): on any data whose n-range is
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
  fails on the real target only because its n-range is unbounded (命题 A (iii) at fixed k), not by shape. -/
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
