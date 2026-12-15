/- DRAFT (copy of draft_envfromsentence.lean + section RulesDerive). Former: DRAFT (copy of draft_output.lean + section EnvSentence). Former: DRAFT (copy of draft_twomeasures.lean + section Output). Former: DRAFT (copy of draft_writable.lean + section TwoMeasures). Former: DRAFT (copy of draft_identity.lean + section Writable). Former: DRAFT (copy of draft_inenv.lean + section Identity). Former: DRAFT (copy of draft_onebit.lean + section InEnv). Former: DRAFT (copy of draft_limit.lean + section OneBit). Former: DRAFT (copy of draft_residual.lean + section Limit). Former: DRAFT (copy of draft_step1.lean + section Residual). Former: DRAFT (copy of draft_round_fixed.lean + section Step). Former: DRAFT (copy of draft_round_wired.lean + section Target). Former: DRAFT (copy of draft_def_audit.lean + section Round). Former: DEF AUDIT (copy of draft_schaefer.lean + section Audit). Former: DRAFT (copy of draft_read_proj.lean + sections Schaefer, Horn, Xor). Former: DRAFT (copy of draft_projection.lean + section ReadProj). Former: DRAFT (copy of draft_task_loop.lean + section Projection). Former: DRAFT (copy of draft_counted_all.lean + section TaskLoop). Former: DRAFT (copy of draft_whole.lean + section AllCounted). Former: DRAFT (copy of draft_partial.lean + section Whole). Former: DRAFT (copy of draft_counted.lean + sections Partial, Entry). Former: DRAFT (copy of draft_blind.lean + section Counted). Former: DRAFT (copy of draft_admissible.lean + section Blind). Former: DRAFT (copy of draft_access.lean + sections EnvA, Admissible). Former: DRAFT (copy of draft_claim.lean + sections Galois, Access, Rules, Glue). Former: DRAFT (copy of draft_free.lean + section Claim). Former: DRAFT (copy of draft_gs.lean + section Free). Former: DRAFT (copy of draft_interface.lean + section Route). Former: DRAFT (copy of draft_ownloop.lean + section Interface). Former: DRAFT (copy of draft_dichotomy.lean + section OwnLoop). Former: DRAFT (copy of draft_bridge.lean + section Dichotomy). Former: DRAFT (copy of draft_onestep.lean + section Bridge). Former: DRAFT (copy of draft_necessity.lean + section OneStep). Former: DRAFT (copy of draft_judgment.lean; gate switched to ¬EnvSupplies; section Necessity). Former header: DRAFT (scratch, standalone copy of clay_gateP.lean + section Judgment at the end). -/
/- OnlyProjections gate wired into the endpoint (section GateP at the end).
   Copied from checks/clay_layer.lean (eeba59d/123efc9 line), itself built on 34c1dc8; earlier objects unchanged. -/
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


/-! ## the OnlyProjections gate WIRED into the endpoint (new copy; 34c1dc8 objects untouched).

   Rebuttal to “can some unknown shortcut use 3-SAT's structure to compress in one step?”:
  3-SAT is completely free — its constraint language has only projections as polymorphisms
  (`pol_threeSAT_proj`). The gate below reads ONLY the environment (the target's constraint language) and the
  target's own n-range at fixed k (命题 A (iii)); it never quantifies over machines, codes e, or unknown shortcuts.
  In tractable environments the language supplies a fixed bounded-arity combining operation (majority, AND, OR,
  minority), so fitting n into n^k + k and fitting the shortcut's own process are one act (one step). Under 3-SAT
  the environment supplies no closure operation, so the shortcut's own process is itself computation (1.2, not
  skipped) counted within n^k + k (1.3): the second compression arises as a TARGET REQUIREMENT (it must be done).
  It is not a lower bound, it does not say the computation exceeds polynomial time, and no shortcut stops working:
  shortcuts keep working and what they save stays saved. -/

section GateP
open Encodable
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Semiformula
open Cslib.Logic.PL
open Cslib.Complexity

/-! ### Step 1: languages as sets, SAT(Γ), SatNat = SAT(all clause relations) ⊇ threeSATLang, monotonicity. -/

abbrev LangS := Set (Σ w : ℕ, (Fin w → Bool) → Bool)

def ofLang (L : Lang) : LangS := {R | R ∈ L}

def ClosedS {m : ℕ} (Γ : LangS) (f : (Fin m → Bool) → Bool) : Prop := ∀ R ∈ Γ, Closed R.2 f

/-- the environment supplies no combining operation: every polymorphism (any arity) is a projection. -/
def OnlyProjectionsS (Γ : LangS) : Prop :=
  ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS Γ f → ∃ i : Fin m, f = fun t => t i

/-- monotone: a larger language has fewer polymorphisms. -/
theorem onlyProjectionsS_mono {Γ Δ : LangS} (h : Γ ⊆ Δ) (hΓ : OnlyProjectionsS Γ) : OnlyProjectionsS Δ :=
  fun m f hf => hΓ m f (fun R hR => hf R (h hR))

theorem onlyProjectionsS_ofLang (L : Lang) : OnlyProjectionsS (ofLang L) ↔ OnlyProjections L := Iff.rfl

/-- the relation of a CNF clause (literal (v, b) reads σ v = b; sign b). -/
def clauseSign (c : Clause ℕ) : Fin c.length → Bool := fun j => (c.get j).2
def clauseRelOf (c : Clause ℕ) : Σ w : ℕ, (Fin w → Bool) → Bool := ⟨c.length, clauseRel (clauseSign c)⟩

/-- faithfulness: a clause holds exactly when its relation holds on the values of its variables. -/
theorem clause_eval_eq (σ : ℕ → Bool) (c : Clause ℕ) :
    Clause.eval σ c = clauseRel (clauseSign c) (fun j => σ (c.get j).1) := by
  simp only [Clause.eval, clauseRel, clauseSign]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hl
    exact ⟨j, by simpa [Literal.eval] using h⟩
  · rintro ⟨j, h⟩
    exact ⟨c.get j, List.get_mem c j, by simpa [Literal.eval] using h⟩

def InLangS (Γ : LangS) (φ : CNF ℕ) : Prop := ∀ c ∈ φ, clauseRelOf c ∈ Γ

/-- SAT(Γ) on encoded inputs: x decodes to the encoding of a satisfiable CNF all of whose clause relations lie in Γ. -/
def SATΓ (Γ : LangS) (x : ℕ) : Prop :=
  ∃ w : List Bool, decode (α := List Bool) x = some w ∧
    ∃ φ : CNF ℕ, encCNF φ = w ∧ InLangS Γ φ ∧ φ.Satisfiable

/-- the language of general CNF-SAT: every clause relation of every width. -/
def cnfLangS : LangS := {R | ∃ (w : ℕ) (s : Fin w → Bool), R = ⟨w, clauseRel s⟩}

theorem satNat_iff_SATΓ (x : ℕ) : SatNat x ↔ SATΓ cnfLangS x := by
  unfold SatNat SATΓ
  cases h : decode (α := List Bool) x with
  | none => simp
  | some w =>
    simp only [satBits_iff]
    constructor
    · rintro ⟨φ, h1, h2⟩; exact ⟨w, rfl, φ, h1, fun c _ => ⟨_, _, rfl⟩, h2⟩
    · rintro ⟨w', hw', φ, h1, -, h2⟩
      cases Option.some.inj hw'
      exact ⟨φ, h1, h2⟩

theorem threeSAT_sub_cnf : ofLang threeSATLang ⊆ cnfLangS := by
  intro R hR
  simp only [ofLang, threeSATLang, Set.mem_ofPred_eq, List.mem_map] at hR
  obtain ⟨i, -, rfl⟩ := hR
  exact ⟨3, _, rfl⟩

/-- SatNat's language is projection-only (from `pol_threeSAT_proj` by monotonicity). -/
theorem onlyProjections_cnf : OnlyProjectionsS cnfLangS :=
  onlyProjectionsS_mono threeSAT_sub_cnf ((onlyProjectionsS_ofLang _).2 onlyProjections_threeSAT)

/-- the 2-SAT language: every 2-clause relation. -/
def twoLangS : LangS := {R | ∃ s : Fin 2 → Bool, R = ⟨2, clauseRel s⟩}

theorem ofLang_twoSAT_sub : ofLang twoSATLang ⊆ twoLangS := by
  intro R hR
  simp only [ofLang, twoSATLang, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem not_onlyProjections_two : ¬ OnlyProjectionsS twoLangS := by
  intro h
  obtain ⟨i, hi⟩ := h 3 opMaj (fun R hR => by obtain ⟨s, rfl⟩ := hR; exact twoClause_maj s)
  obtain ⟨t', ht'⟩ := opMaj_not_proj i
  exact absurd (congrFun hi t') ht'

theorem not_onlyProjections_horn_S : ¬ OnlyProjectionsS (ofLang hornLang) :=
  fun h => not_onlyProjections_horn ((onlyProjectionsS_ofLang _).1 h)
theorem not_onlyProjections_dualHorn_S : ¬ OnlyProjectionsS (ofLang dualHornLang) :=
  fun h => not_onlyProjections_dualHorn ((onlyProjectionsS_ofLang _).1 h)
theorem not_onlyProjections_xor_S : ¬ OnlyProjectionsS (ofLang xorLang) :=
  fun h => not_onlyProjections_xor ((onlyProjectionsS_ofLang _).1 h)

lemma sigma_two {w : ℕ} (hw : w = 2) (s : Fin w → Bool) :
    ∃ s' : Fin 2 → Bool, (⟨w, clauseRel s⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) = ⟨2, clauseRel s'⟩ := by
  subst hw; exact ⟨s, rfl⟩

theorem clauseRelOf_mem_two (c : Clause ℕ) : clauseRelOf c ∈ twoLangS ↔ c.length = 2 := by
  constructor
  · rintro ⟨s, hs⟩; exact congrArg Sigma.fst hs
  · intro h; exact sigma_two h _

/-! ### the 2-SAT predicate as an arithmetic formula (primitive recursive, via `codeOfPartrec'`). -/

def width2Check (φ : CNF ℕ) : Bool := φ.all (fun c => c.length == 2)

def sat2CheckBits (w : List Bool) : Bool :=
  decide (isEncCNF w) && satCheck (decodeCNFWord w) && width2Check (decodeCNFWord w)

def sat2Check (x : ℕ) : Bool := Option.casesOn (decode (α := List Bool) x) false sat2CheckBits

lemma primrec_width2Check : Primrec width2Check := by
  have hp : Primrec₂ (fun (_ : CNF ℕ) (c : Clause ℕ) => c.length == 2) :=
    (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
  exact (Primrec.list_all Primrec.id hp).of_eq fun _ => rfl

lemma primrec_sat2CheckBits : Primrec sat2CheckBits :=
  (Primrec.and.comp (Primrec.and.comp primrec_isEncCNF.decide (primrec_satCheck.comp primrec_decodeCNFWord))
    (primrec_width2Check.comp primrec_decodeCNFWord)).of_eq fun _ => rfl

lemma primrec_sat2Check : Primrec sat2Check :=
  (Primrec.option_casesOn (Primrec.decode (α := List Bool)) (Primrec.const false)
    (show Primrec₂ (fun _ : ℕ => sat2CheckBits) from primrec_sat2CheckBits.comp Primrec.snd)).of_eq fun _ => rfl

theorem sat2Check_eq_true_iff (x : ℕ) : sat2Check x = true ↔ SATΓ twoLangS x := by
  unfold sat2Check SATΓ
  cases h : decode (α := List Bool) x with
  | none => simp
  | some w =>
    simp only [sat2CheckBits, Bool.and_eq_true, decide_eq_true_eq, satCheck_eq_true_iff, decodeCNFWord_eq,
      width2Check, List.all_eq_true, beq_iff_eq, InLangS, clauseRelOf_mem_two]
    constructor
    · rintro ⟨⟨hw, hs⟩, h2⟩; exact ⟨w, rfl, _, hw, h2, hs⟩
    · rintro ⟨w', hw', φ, rfl, h2, hs⟩
      cases Option.some.inj hw'
      rw [decCNF.decode_enc]
      exact ⟨⟨isEncCNF_encCNF φ, hs⟩, h2⟩

def sat2Char (v : List.Vector ℕ 1) : ℕ := cond (sat2Check (v.get 0)) 1 0

lemma partrec'_sat2Char : Nat.Partrec' (fun v : List.Vector ℕ 1 => Part.some (sat2Char v)) :=
  Nat.Partrec'.of_part <| (Primrec.to_comp
    ((Primrec.cond (primrec_sat2Check.comp (Primrec.vector_get.comp Primrec.id (Primrec.const 0)))
      (Primrec.const 1) (Primrec.const 0)).of_eq fun _ => rfl)).partrec.of_eq fun _ => rfl

noncomputable def sat2Graph : ArithmeticSemisentence 2 := codeOfPartrec' (fun v => Part.some (sat2Char v))
noncomputable def sat2Formula : ArithmeticSemisentence 1 := sat2Graph /[‘1’, #0]

theorem sat2Formula_spec (x : ℕ) : sat2Formula.Evalb ![x] ↔ SATΓ twoLangS x := by
  have hgraph : sat2Formula.Evalb ![x] ↔ sat2Graph.Evalb (1 :> ![x]) := by
    simp [sat2Formula, Semiformula.eval_substs]
  refine hgraph.trans ?_
  have hs : sat2Graph.Evalb (1 :> ![x]) ↔ 1 = sat2Char (List.Vector.ofFn ![x]) := by
    simpa [sat2Graph] using codeOfPartrec'_spec partrec'_sat2Char (y := 1) (v := ![x])
  have hc : sat2Char (List.Vector.ofFn ![x]) = cond (sat2Check x) 1 0 := by simp [sat2Char]
  rw [hs, hc, ← sat2Check_eq_true_iff]
  cases sat2Check x <;> simp

/-- the environment's own rules supply a closure operation that builds the first step: constants (the all-0 / all-1
  assignment), AND (minimal model), OR (maximal model), majority (2-decomposition), minority (affine span).
  This speaks only about the environment Γ; it quantifies over no machine. -/
def EnvSupplies (Γ : LangS) : Prop :=
  ClosedS Γ op0 ∨ ClosedS Γ op1 ∨ ClosedS Γ opAnd ∨ ClosedS Γ opOr ∨ ClosedS Γ opMaj ∨ ClosedS Γ opMin

theorem op0_not_proj : ∀ i : Fin 1, ∃ t, op0 t ≠ t i := by unfold op0; decide
theorem op1_not_proj : ∀ i : Fin 1, ∃ t, op1 t ≠ t i := by unfold op1; decide
theorem opOr_not_proj' : ∀ i : Fin 2, ∃ t, opOr t ≠ t i := by unfold opOr; decide
theorem opMin_not_proj' : ∀ i : Fin 3, ∃ t, opMin t ≠ t i := by unfold opMin; decide

lemma not_closed_of_only {Γ : LangS} (h : OnlyProjectionsS Γ) {m : ℕ} (f : (Fin m → Bool) → Bool)
    (hnp : ∀ i : Fin m, ∃ t, f t ≠ t i) : ¬ ClosedS Γ f := by
  intro hf
  obtain ⟨i, hi⟩ := h m f hf
  obtain ⟨t, ht⟩ := hnp i
  exact ht (congrFun hi t)

/-- 2-SAT: the environment supplies majority. -/
theorem envSupplies_2SAT : EnvSupplies twoLangS :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun R hR => by obtain ⟨s, rfl⟩ := hR; exact twoClause_maj s)))))

/-- SatNat's environment (all clause relations, ⊇ 3-SAT) supplies none of them: from `pol_threeSAT_proj`
  via `onlyProjections_cnf`. No machine is mentioned. -/
theorem not_envSupplies_cnf : ¬ EnvSupplies cnfLangS := by
  have h := onlyProjections_cnf
  rintro (h0 | h1 | hA | hO | hM | hN)
  · exact not_closed_of_only h _ op0_not_proj h0
  · exact not_closed_of_only h _ op1_not_proj h1
  · exact not_closed_of_only h _ opAnd_not_proj hA
  · exact not_closed_of_only h _ opOr_not_proj' hO
  · exact not_closed_of_only h _ opMaj_not_proj hM
  · exact not_closed_of_only h _ opMin_not_proj' hN

theorem envSupplies_horn_S : EnvSupplies (ofLang hornLang) := Or.inr (Or.inr (Or.inl horn_closedL_and))
theorem envSupplies_dualHorn_S : EnvSupplies (ofLang dualHornLang) := Or.inr (Or.inr (Or.inr (Or.inl dualHorn_closedL_or)))
theorem envSupplies_xor_S : EnvSupplies (ofLang xorLang) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr xor_closedL_min))))

/-! ### Targets: a decision formula together with its constraint language (the map target ↦ language). -/

structure ClayTarget where
  formula : ArithmeticSemisentence 1
  lang : LangS
  spec : ∀ x, formula.Evalb ![x] ↔ SATΓ lang x

noncomputable def ClayTarget.sentence (T : ClayTarget) : ArithmeticSentence :=
  σL ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (T.formula /[#1]))

/-- the original Clay target: σ_SAT, language of general CNF-SAT. -/
noncomputable def satTarget : ClayTarget := ⟨satFormula, cnfLangS, fun x => (satFormula_spec x).trans (satNat_iff_SATΓ x)⟩

theorem satTarget_sentence : satTarget.sentence = σ_SAT := rfl

/-- the 2-SAT target. -/
noncomputable def twoSATTarget : ClayTarget := ⟨sat2Formula, twoLangS, sat2Formula_spec⟩

/-! ### Step 2: the gate inside MeetRound. -/

/-- the gate. Reads only the environment Γ (¬EnvSupplies,: switched from OnlyProjectionsS after the NAE finding) and the target's n-range at fixed k (the (iii)
  task, 命题 A). No machine, no code e, no shortcut is quantified. The second compression is a target requirement
  arising because the environment supplies no closure operation; it is not a lower bound, not “exceeds polynomial
  time”, and no shortcut stops working. -/
def SecondCompressionTaskG (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ¬ EnvSupplies Γ ∧ SecondCompressionTask xa kb

inductive MeetRoundP (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundP Γ xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundP Γ xa kb t0 i W → meets xa kb W → SecondCompressionTaskG Γ xa kb → (∀ f, j f < stepU xa kb f) →
      MeetRoundP Γ xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def lastMeetAtP (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundP Γ xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundP Γ xa kb t0 (i + 1) W'

theorem meetRoundP_residual {Γ : LangS} {xa kb t0 : (ℕ → ℕ) → ℕ} {i : ℕ} {W : (ℕ → ℕ) → ℕ}
    (h : MeetRoundP Γ xa kb t0 (i + 1) W) : ∀ f, 0 < W f ∧ W f ≤ stepU xa kb f := by
  cases h with
  | again j _ _ _ hj =>
    intro f
    have := (step_t_not_written_out (kb f) 0).2.1 (xa f) (j f) (hj f)
    exact ⟨this.1, this.2.1⟩

theorem meetRoundP_loop {Γ : LangS} {xa kb t0 : (ℕ → ℕ) → ℕ} (hR : SecondCompressionTaskG Γ xa kb) {i : ℕ}
    {W : (ℕ → ℕ) → ℕ} (h : MeetRoundP Γ xa kb t0 i W) (hm : meets xa kb W) :
    ∃ W', MeetRoundP Γ xa kb t0 (i + 1) W' ∧ meets xa kb W' :=
  have h' := MeetRoundP.again (fun _ => 0) h hm hR (fun f => polyBound_pos _ _)
  ⟨_, h', fun f => (meetRoundP_residual h' f).2⟩

/-- no last round when the gate is on (loop + residual). -/
theorem no_lastMeetAtP_of_range {Γ : LangS} {xa kb t0 : (ℕ → ℕ) → ℕ} (hR : SecondCompressionTaskG Γ xa kb) :
    ¬ lastMeetAtP Γ xa kb t0 := by
  rintro ⟨i, W, h, hm, hlast⟩
  obtain ⟨W', h', _⟩ := meetRoundP_loop hR h hm
  exact hlast W' h'

/-- the clause exactly: 算完 iff the gate is off at the step's data and the handed t meets U. -/
theorem lastMeetAtP_iff (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    lastMeetAtP Γ xa kb t0 ↔ ¬ SecondCompressionTaskG Γ xa kb ∧ meets xa kb t0 := by
  constructor
  · rintro ⟨i, W, h, hm, hlast⟩
    have hR : ¬ SecondCompressionTaskG Γ xa kb := fun hR => no_lastMeetAtP_of_range hR ⟨i, W, h, hm, hlast⟩
    refine ⟨hR, ?_⟩
    cases h with
    | start => exact hm
    | again _ _ _ hR' _ => exact (hR hR').elim
  · rintro ⟨hR, hm⟩
    refine ⟨0, t0, .start, hm, fun W' h => ?_⟩
    cases h with
    | again _ _ _ hR' _ => exact hR hR'

/-- in a projection-only environment the gated clause is the 34c1dc8 clause. -/
theorem lastMeetAtP_iff_of_only {Γ : LangS} (hΓ : ¬ EnvSupplies Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    lastMeetAtP Γ xa kb t0 ↔ lastMeetAt xa kb t0 := by
  rw [lastMeetAtP_iff, lastMeetAt_iff, SecondCompressionTaskG]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 ⟨hΓ, h⟩, h2⟩, fun ⟨h1, h2⟩ => ⟨fun h => h1 h.2, h2⟩⟩

/-- in an environment with a combining operation the second compression never arises: 算完 = one step
  (the handed t meets U, rule 1.3's own count). -/
theorem lastMeetAtP_iff_of_not_only {Γ : LangS} (hΓ : EnvSupplies Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    lastMeetAtP Γ xa kb t0 ↔ meets xa kb t0 := by
  rw [lastMeetAtP_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun g => g.1 hΓ, h⟩⟩

theorem lastMeetAtP_of_lastMeetAt (Γ : LangS) {xa kb t0 : (ℕ → ℕ) → ℕ} (h : lastMeetAt xa kb t0) :
    lastMeetAtP Γ xa kb t0 := by
  obtain ⟨h1, h2⟩ := (lastMeetAt_iff _ _ _).1 h
  exact (lastMeetAtP_iff _ _ _ _).2 ⟨fun g => h1 g.2, h2⟩

/-- bounded n-range: 算完 holds in EVERY environment, including the projection-only one. -/
theorem lastMeetAtP_of_bounded (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) (hB : ∃ B, ∀ f, inputLen (xa f) ≤ B)
    (hm : meets xa kb t0) : lastMeetAtP Γ xa kb t0 :=
  lastMeetAtP_of_lastMeetAt Γ (lastMeetAt_of_bounded xa kb t0 hB hm)

def tCellDoneExsP (Γ : LangS) (a b : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) : Prop :=
  lastMeetAtP Γ (exsData a b τ).1 (exsData a b τ).2.1 (exsData a b τ).2.2

def tCellDoneAllP (Γ : LangS) (a b : SyntacticSemiterm ℒₒᵣ 1) : Prop :=
  lastMeetAtP Γ (allData a b).1 (allData a b).2.1 (allData a b).2.2

def targetNegDoneP (Γ : LangS) (k0 : SyntacticTerm ℒₒᵣ) : Prop :=
  lastMeetAtP Γ (targetData k0).1 (targetData k0).2.1 (targetData k0).2.2

theorem targetNegDoneP_iff (Γ : LangS) (k0 : SyntacticTerm ℒₒᵣ) :
    targetNegDoneP Γ k0 ↔ ¬ SecondCompressionTaskG Γ (targetData k0).1 (targetData k0).2.1 :=
  (lastMeetAtP_iff _ _ _ _).trans ⟨fun h => h.1, fun h => ⟨h, fun _ => le_rfl⟩⟩

/-- the step negating the target cannot stop in a projection-only environment (命题 A (iii) at fixed k + loop). -/
theorem not_targetNegDoneP {Γ : LangS} (hΓ : ¬ EnvSupplies Γ) (k0 : SyntacticTerm ℒₒᵣ) :
    ¬ targetNegDoneP Γ k0 :=
  fun h => (targetNegDoneP_iff Γ k0).1 h ⟨hΓ, secondCompressionTask_target k0⟩

def targetNegDoneUpToP (Γ : LangS) (k0 : SyntacticTerm ℒₒᵣ) (B : ℕ) : Prop :=
  lastMeetAtP Γ (targetDataUpTo k0 B).1 (targetDataUpTo k0 B).2.1 (targetDataUpTo k0 B).2.2

/-- bounded-range satisfiability of the ∼ clause in every environment (incl. SatNat's). -/
theorem targetNegDoneUpToP_holds (Γ : LangS) (k0 : SyntacticTerm ℒₒᵣ) (B : ℕ) : targetNegDoneUpToP Γ k0 B :=
  lastMeetAtP_of_lastMeetAt Γ (targetNegDoneUpTo_holds k0 B)

theorem tCellDoneAllP_closed (Γ : LangS) (a0 b0 : SyntacticTerm ℒₒᵣ) (ha : a0.freeVariables = ∅) :
    tCellDoneAllP Γ (Rew.bShift a0) (Rew.bShift b0) :=
  lastMeetAtP_of_lastMeetAt Γ (tCellDoneAll_closed a0 b0 ha)

/-- the step requirements with the gate (language Γ of the target). -/
def ClayStepsP (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → tCellDoneExsP Γ a b τ) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation → tCellDoneAllP Γ a b) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → targetNegDoneP Γ (w 0))

/-- endpoint on plain PA proofs, requirements read on a cut-free normal form (hauptsatz), language Γ. -/
def ClayDerivesTPat (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsP Γ q.val

/-- the = end / ∼ end of a target: the language is read off the target. -/
def ClayDerivesTP (T : ClayTarget) : Prop := ClayDerivesTPat T.lang T.sentence
def ClayDerivesTPneg (T : ClayTarget) : Prop := ClayDerivesTPat T.lang (∼T.sentence)

/-! ### Step 3: both ends for the original Clay target (premise hCon only). -/

theorem clay_eq_endTP (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesTPat cnfLangS σ_SAT := by
  rintro ⟨p, q, hE, -, -⟩
  obtain ⟨Δ, m, k0, ρ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
  exact no_lastMeetAtP_of_range ⟨not_envSupplies_cnf, secondCompressionTask_exs m k0 τ hk⟩
    (hE Δ &m (Rew.bShift k0) ρ τ d hd)

theorem clay_ne_endTP (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesTPat cnfLangS (∼σ_SAT) := by
  rintro ⟨p, q, -, -, hT⟩
  obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
  exact not_targetNegDoneP not_envSupplies_cnf (w 0) (hT Δ w x d hd)

theorem clay_coreTP (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesTP satTarget ∧ ¬ ClayDerivesTPneg satTarget :=
  ⟨clay_eq_endTP hCon, clay_ne_endTP hCon⟩

/-! ### Step 4: environments with a combining operation are not blocked. -/

/-- rule 1.3's own count at a delivery step: the handed t meets U (the one step). -/
def HandsWithin {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
  ∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ)
    (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
          ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
    StepOf (LK.Derivation.exs d) p.derivation → meets (exsData a b τ).1 (exsData a b τ).2.1 (exsData a b τ).2.2

/-- exact characterization when the environment supplies a combining operation: the gated steps are exactly
  the one-step count; the second compression never arises (all, ∼ clauses hold outright). -/
theorem clayStepsP_iff_of_not_only {Γ : LangS} (hΓ : EnvSupplies Γ) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) :
    ClayStepsP Γ p ↔ HandsWithin p := by
  constructor
  · intro h Δ a b ρ τ d hd; exact (lastMeetAtP_iff_of_not_only hΓ _ _ _).1 (h.1 Δ a b ρ τ d hd)
  · intro h
    refine ⟨fun Δ a b ρ τ d hd => (lastMeetAtP_iff_of_not_only hΓ _ _ _).2 (h Δ a b ρ τ d hd),
      fun Δ a b ρ s _ => (lastMeetAtP_iff_of_not_only hΓ _ _ _).2 (fun _ => le_rfl),
      fun Δ w x d _ => (lastMeetAtP_iff_of_not_only hΓ _ _ _).2 (fun _ => le_rfl)⟩

theorem gate_off_derives {Γ : LangS} (hΓ : EnvSupplies Γ) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ)
    (h : HandsWithin (hauptsatzForm p).val) : ClayDerivesTPat Γ φ :=
  ⟨p, hauptsatzForm p, (clayStepsP_iff_of_not_only hΓ _).2 h⟩

/-- 2-SAT is not blocked: any PA proof of the 2-SAT target whose delivery steps hand t within U (one step)
  gives ClayDerivesTP. The PA proof is an INPUT, not an axiom. -/
theorem twoSAT_not_blocked (p : 𝗣𝗔.Proof twoSATTarget.sentence) (h : HandsWithin (hauptsatzForm p).val) :
    ClayDerivesTP twoSATTarget :=
  gate_off_derives envSupplies_2SAT p h

theorem horn_not_blocked {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) (h : HandsWithin (hauptsatzForm p).val) :
    ClayDerivesTPat (ofLang hornLang) φ := gate_off_derives envSupplies_horn_S p h
theorem dualHorn_not_blocked {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) (h : HandsWithin (hauptsatzForm p).val) :
    ClayDerivesTPat (ofLang dualHornLang) φ := gate_off_derives envSupplies_dualHorn_S p h
theorem xor_not_blocked {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) (h : HandsWithin (hauptsatzForm p).val) :
    ClayDerivesTPat (ofLang xorLang) φ := gate_off_derives envSupplies_xor_S p h

/-- contrast (be5ab56 check, = end): under SatNat's language the SAME one-step count does not suffice: every PA
  proof of σ_SAT, even one whose delivery steps all hand t within U, has a delivery step where the gate is on
  (命题 A (iii) at fixed k) — the block comes from the trigger, not from HandsWithin or the shape. -/
theorem sat_blocked_even_if_handsWithin (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (q : CutFreeForm p) (_h : HandsWithin q.val) : ¬ ClayStepsP cnfLangS q.val :=
  fun hs => clay_eq_endTP hCon ⟨p, q, hs⟩

/-! ### Step 5: non-emptiness. -/

theorem clayDerivesTPat_verum (Γ : LangS) : ClayDerivesTPat Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_, ?_⟩
  · intro Δ a b ρ τ d h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this
  · intro Δ a b ρ s h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this
  · intro Δ w x d h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this

theorem clayDerivesTPat_verum_cnf : ClayDerivesTPat cnfLangS ⊤ := clayDerivesTPat_verum _

theorem handsWithin_verum : HandsWithin verumProof := by
  intro Δ a b ρ τ d h
  have := isVerumStep_of_stepOf h rfl
  simp [isVerumStep] at this

/-- be5ab56 check: in SatNat's projection-only environment, at a single white-box n (bounded range) with the handed
  t within U, the gate is OFF and 算完 HOLDS; no round 1 exists. So the clause is not empty by shape. -/
theorem be5ab56_check (x k t : ℕ) (ht : t ≤ polyBound x k) :
    ¬ EnvSupplies cnfLangS ∧ ¬ SecondCompressionTaskG cnfLangS (fun _ => x) (fun _ => k) ∧
      lastMeetAtP cnfLangS (fun _ => x) (fun _ => k) (fun _ => t) ∧
      ∀ W', ¬ MeetRoundP cnfLangS (fun _ => x) (fun _ => k) (fun _ => t) 1 W' := by
  have hoff : ¬ SecondCompressionTaskG cnfLangS (fun _ => x) (fun _ => k) :=
    fun h => not_secondCompressionTask_closed x k h.2
  refine ⟨not_envSupplies_cnf, hoff, (lastMeetAtP_iff _ _ _ _).2 ⟨hoff, fun _ => ht⟩, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact hoff hR

/-- the gate is on under SatNat's language exactly where the (iii) task is (命题 A at fixed k). -/
theorem gateG_cnf_iff (xa kb : (ℕ → ℕ) → ℕ) :
    SecondCompressionTaskG cnfLangS xa kb ↔ SecondCompressionTask xa kb :=
  ⟨fun h => h.2, fun h => ⟨not_envSupplies_cnf, h⟩⟩

theorem gateG_cnf_on (k : ℕ) : SecondCompressionTaskG cnfLangS (fun f => f 0) (fun _ => k) :=
  ⟨not_envSupplies_cnf, secondCompressionTask_of_propA k⟩

end GateP

/-! ## every Boolean relation of every arity m is pp-definable from 3-clauses.

  Doc. An environment's structure is fully captured by its pp-closure: polymorphisms are preserved by
  pp-definitions (`pp_closed`), so whatever structure an environment offers is a property shared by every relation
  pp-definable in it. The pp-closure of the 3-SAT language is EVERY Boolean relation of every arity
  (`every_relation_pp_threeSAT`, CNF + splitting each long clause with auxiliary existential variables). So there is
  no hidden environment structure for any procedure to draw on beyond what every relation has (and the common
  polymorphisms of all relations are the projections). An unknown machine's speedup is therefore its own process:
  by 1.2 it is computation (not skipped), and by 1.3 its steps count within n^k + k — that requirement is the second
  compression itself. This is a statement about the environment and the target's requirement; it is not a machine
  lower bound and does not say any computation exceeds polynomial time. -/

section PPAll

/-- pp-definability of a Prop-valued relation (same notion as `PPDefinable`). -/
def PPDefP {w : ℕ} (L : Lang) (P : (Fin w → Bool) → Prop) : Prop :=
  ∃ (a : ℕ) (atoms : List (Atom (w + a))),
    (∀ A ∈ atoms, (⟨A.w, A.rel⟩ : Σ v : ℕ, (Fin v → Bool) → Bool) ∈ L) ∧ ∀ t, P t ↔ ppRel atoms t

theorem ppDefinable_iff_P {w : ℕ} (L : Lang) (R : (Fin w → Bool) → Bool) :
    PPDefinable L R ↔ PPDefP L (fun t => R t = true) := Iff.rfl

theorem ppDefP_congr {w : ℕ} {L : Lang} {P Q : (Fin w → Bool) → Prop} (h : ∀ t, P t ↔ Q t)
    (hP : PPDefP L P) : PPDefP L Q := by
  obtain ⟨a, atoms, hm, hi⟩ := hP
  exact ⟨a, atoms, hm, fun t => (h t).symm.trans (hi t)⟩

theorem ppDefP_true {w : ℕ} (L : Lang) : PPDefP L (fun _ : Fin w → Bool => True) :=
  ⟨0, [], by simp, fun t => by simp [ppRel]⟩

/-- re-index an atom along a map of variables. -/
def Atom.remap {N M : ℕ} (g : Fin N → Fin M) (A : Atom N) : Atom M := ⟨A.w, A.rel, g ∘ A.scope⟩

def emb1 (w a1 a2 : ℕ) : Fin (w + a1) → Fin (w + (a1 + a2)) :=
  Fin.addCases (fun j => Fin.castAdd _ j) (fun k => Fin.natAdd w (Fin.castAdd a2 k))
def emb2 (w a1 a2 : ℕ) : Fin (w + a2) → Fin (w + (a1 + a2)) :=
  Fin.addCases (fun j => Fin.castAdd _ j) (fun k => Fin.natAdd w (Fin.natAdd a1 k))

lemma append_emb1 {w a1 a2 : ℕ} (t : Fin w → Bool) (aux : Fin (a1 + a2) → Bool) (x : Fin (w + a1)) :
    Fin.append t aux (emb1 w a1 a2 x) = Fin.append t (fun k => aux (Fin.castAdd a2 k)) x := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) x <;> simp [emb1]

lemma append_emb2 {w a1 a2 : ℕ} (t : Fin w → Bool) (aux : Fin (a1 + a2) → Bool) (x : Fin (w + a2)) :
    Fin.append t aux (emb2 w a1 a2 x) = Fin.append t (fun k => aux (Fin.natAdd a1 k)) x := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) x <;> simp [emb2]

theorem ppDefP_and {w : ℕ} {L : Lang} {P Q : (Fin w → Bool) → Prop} (hP : PPDefP L P) (hQ : PPDefP L Q) :
    PPDefP L (fun t => P t ∧ Q t) := by
  obtain ⟨a1, at1, hm1, hi1⟩ := hP
  obtain ⟨a2, at2, hm2, hi2⟩ := hQ
  refine ⟨a1 + a2, at1.map (Atom.remap (emb1 w a1 a2)) ++ at2.map (Atom.remap (emb2 w a1 a2)), ?_, fun t => ?_⟩
  · intro A hA
    simp only [List.mem_append, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩
    · exact hm1 B hB
    · exact hm2 B hB
  · show P t ∧ Q t ↔ _
    rw [hi1, hi2]
    simp only [ppRel, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨⟨x1, h1⟩, ⟨x2, h2⟩⟩
      refine ⟨Fin.append x1 x2, fun A hA => ?_⟩
      rcases hA with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩
      · simpa [Atom.remap, append_emb1] using h1 B hB
      · simpa [Atom.remap, append_emb2] using h2 B hB
    · rintro ⟨x, h⟩
      refine ⟨⟨fun k => x (Fin.castAdd a2 k), fun B hB => ?_⟩, ⟨fun k => x (Fin.natAdd a1 k), fun B hB => ?_⟩⟩
      · simpa [Atom.remap, append_emb1] using h _ (Or.inl ⟨B, hB, rfl⟩)
      · simpa [Atom.remap, append_emb2] using h _ (Or.inr ⟨B, hB, rfl⟩)

theorem ppDefP_forall_list {w : ℕ} {L : Lang} {ι : Type} (l : List ι) (C : ι → (Fin w → Bool) → Prop)
    (hC : ∀ i, PPDefP L (C i)) : PPDefP L (fun t => ∀ i ∈ l, C i t) := by
  induction l with
  | nil => exact ppDefP_congr (fun t => by simp) (ppDefP_true L)
  | cons i l ih => exact ppDefP_congr (fun t => by simp) (ppDefP_and (hC i) ih)

lemma clauseRel_true_iff {w : ℕ} (s t : Fin w → Bool) : clauseRel s t = true ↔ ∃ j, t j = s j := by
  simp [clauseRel, List.any_eq_true]

/-- a 3-clause atom with scope (x, y, z) (variables may repeat). -/
def atom3 {N : ℕ} (s : Fin 3 → Bool) (x y z : Fin N) : Atom N := ⟨3, clauseRel s, ![x, y, z]⟩

lemma atom3_eval {N : ℕ} (s : Fin 3 → Bool) (x y z : Fin N) (g : Fin N → Bool) :
    (atom3 s x y z).rel (fun j => g ((atom3 s x y z).scope j)) = true ↔ g x = s 0 ∨ g y = s 1 ∨ g z = s 2 := by
  simp [atom3, clauseRel_true_iff, Fin.exists_fin_succ]

/-- splitting one clause of any width m with m + 1 auxiliaries z_0 … z_m:
  ¬z_0, z_m, and (¬z_{i+1} ∨ z_i ∨ ℓ_i) for each i — all 3-clauses. -/
theorem ppDefP_clause {m : ℕ} (s : Fin m → Bool) : PPDefP threeSATLang (fun t => ∃ j, t j = s j) := by
  let z : Fin (m + 1) → Fin (m + (m + 1)) := fun i => Fin.natAdd m i
  let v : Fin m → Fin (m + (m + 1)) := fun j => Fin.castAdd (m + 1) j
  refine ⟨m + 1, atom3 ![false, false, false] (z 0) (z 0) (z 0) :: atom3 ![true, true, true]
      (z (Fin.last m)) (z (Fin.last m)) (z (Fin.last m)) ::
      (List.finRange m).map (fun i => atom3 ![false, true, s i] (z i.succ) (z i.castSucc) (v i)), ?_, fun t => ?_⟩
  · intro A hA
    simp only [List.mem_cons, List.mem_map] at hA
    rcases hA with rfl | rfl | ⟨i, -, rfl⟩ <;> exact clause_mem_threeSAT _
  · simp only [ppRel, List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, true_implies]
    simp only [atom3_eval, z, v, Fin.append_right, Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, or_self]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨fun i => decide (∃ j : Fin m, j.val < i.val ∧ t j = s j), ?_, ?_, fun i => ?_⟩
      · simp
      · simp only [decide_eq_true_eq, Fin.val_last]; exact ⟨j, j.isLt, hj⟩
      · by_cases h : ∃ j : Fin m, j.val < i.val + 1 ∧ t j = s j
        · obtain ⟨j', hj'1, hj'2⟩ := h
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj'1 with hlt | heq
          · right; left; simp only [Fin.coe_castSucc, decide_eq_true_eq]; exact ⟨j', hlt, hj'2⟩
          · right; right; have : j' = i := Fin.ext heq; subst this; exact hj'2
        · left; simp only [Fin.val_succ, decide_eq_false_iff_not]; exact h
    · rintro ⟨aux, h0, hm, hstep⟩
      by_contra hno
      push_neg at hno
      have key : ∀ i (hi : i < m + 1), aux ⟨i, hi⟩ = false := by
        intro i
        induction i with
        | zero => intro hi; exact h0
        | succ i ih =>
          intro hi
          have hs := hstep ⟨i, by omega⟩
          have e1 : (⟨i, by omega⟩ : Fin m).succ = ⟨i + 1, hi⟩ := rfl
          have e2 : (⟨i, by omega⟩ : Fin m).castSucc = ⟨i, by omega⟩ := rfl
          rw [e1, e2, ih (by omega)] at hs
          rcases hs with hs | hs | hs
          · exact hs
          · exact absurd hs (by simp)
          · exact absurd hs (hno _)
      have := key m (by omega)
      rw [show (⟨m, _⟩ : Fin (m + 1)) = Fin.last m from rfl] at this
      rw [this] at hm; exact absurd hm (by simp)

/-- every Boolean relation of every arity m is pp-definable from the 3-SAT language
  (CNF over the excluded tuples, each long clause split with auxiliary existential variables). -/
theorem every_relation_pp_threeSAT {m : ℕ} (R : (Fin m → Bool) → Bool) : PPDefinable threeSATLang R := by
  classical
  let us := ((Finset.univ : Finset (Fin m → Bool)).filter (fun u => R u = false)).toList
  refine (ppDefinable_iff_P _ _).2 (ppDefP_congr (fun t => ?_)
    (ppDefP_forall_list us (fun u t => ∃ j, t j = !u j) (fun u => ppDefP_clause _)))
  rw [rel_eq_conj_clauses]
  simp only [us, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, clauseRel_true_iff]

/-- the 3-SAT pp-closure is every relation: any polymorphism of threeSATLang preserves every relation of every arity. -/
theorem threeSAT_pol_preserves_all {w m : ℕ} (f : (Fin m → Bool) → Bool) (hf : ClosedL threeSATLang f)
    (R : (Fin w → Bool) → Bool) : Closed R f := by
  obtain ⟨a, atoms, hmem, hiff⟩ := every_relation_pp_threeSAT R
  intro ts hts
  have hc := pp_closed atoms f (fun A hA => hf _ (hmem A hA)) ts (fun i => (hiff (ts i)).1 (hts i))
  exact (hiff _).2 hc

end PPAll


/-! ## DRAFT (scratch): first-step judgment, proved on both sides; step two as clause.
  Copy of checks/clay_gateP.lean (7aeb45f) + this section. Not for the paper until . -/

section Judgment

/-! ### (1) The judgment: the environment supplies one of the six closure operations. -/

/-- one direction: supplying a closure operation gives a non-projection polymorphism. -/
theorem not_only_of_envSupplies {Γ : LangS} (h : EnvSupplies Γ) : ¬ OnlyProjectionsS Γ := by
  intro hO
  rcases h with h | h | h | h | h | h
  · exact not_closed_of_only hO _ op0_not_proj h
  · exact not_closed_of_only hO _ op1_not_proj h
  · exact not_closed_of_only hO _ opAnd_not_proj h
  · exact not_closed_of_only hO _ opOr_not_proj' h
  · exact not_closed_of_only hO _ opMaj_not_proj h
  · exact not_closed_of_only hO _ opMin_not_proj' h

/-- the plain negation of the gate, for comparison: some non-projection polymorphism. -/
def SomeNonProj (Γ : LangS) : Prop := ∃ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS Γ f ∧ ∀ i : Fin m, ∃ t, f t ≠ t i

/-- SomeNonProj IS ¬OnlyProjectionsS (the gate under another name). -/
theorem someNonProj_iff (Γ : LangS) : SomeNonProj Γ ↔ ¬ OnlyProjectionsS Γ := by
  constructor
  · rintro ⟨m, f, hf, hnp⟩ hO; exact not_closed_of_only hO f hnp hf
  · intro h
    by_contra hc
    apply h
    intro m f hf
    by_contra hni
    push_neg at hni
    exact hc ⟨m, f, hf, fun i => by
      have := hni i
      by_contra hx; push_neg at hx; exact this (funext hx)⟩

/-! NAE-3SAT: closed under negation (a non-projection polymorphism) but none of the six; NP-complete (Schaefer).
  So ¬OnlyProjections does NOT mean "the environment supplies the first step": EnvSupplies is a separate notion. -/

def naeRel : (Fin 3 → Bool) → Bool := fun t => !((t 0 == t 1) && (t 1 == t 2))
def naeLangS : LangS := {R | R = ⟨3, naeRel⟩}
def opNeg : (Fin 1 → Bool) → Bool := fun t => !t 0

theorem nae_closed_neg : Closed naeRel opNeg := by unfold Closed naeRel opNeg; decide
theorem opNeg_not_proj : ∀ i : Fin 1, ∃ t, opNeg t ≠ t i := by unfold opNeg; decide

theorem not_onlyProjections_nae : ¬ OnlyProjectionsS naeLangS := fun h =>
  not_closed_of_only h _ opNeg_not_proj (fun R hR => by rw [hR]; exact nae_closed_neg)

theorem not_envSupplies_nae : ¬ EnvSupplies naeLangS := by
  have mem : (⟨3, naeRel⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ naeLangS := rfl
  rintro (h | h | h | h | h | h) <;> have := h _ mem <;> revert this <;>
    simp only [Closed, naeRel, op0, op1, opAnd, opOr, opMaj, opMin] <;> decide

/-- EnvSupplies is strictly stronger than ¬OnlyProjections (NAE separates them). -/
theorem envSupplies_ne_someNonProj : ¬ (∀ Γ : LangS, EnvSupplies Γ ↔ ¬ OnlyProjectionsS Γ) :=
  fun h => not_envSupplies_nae ((h naeLangS).2 not_onlyProjections_nae)

/-! ### (2) Can “task ⇔ ¬EnvSupplies” be a theorem? The rule-level task is language-blind. -/

/-- at the free instance with k fixed the rule-level task (命题 A (iii)) holds, whatever the environment. -/
theorem task_language_blind (k : ℕ) :
    EnvSupplies twoLangS ∧ SecondCompressionTask (fun f => f 0) (fun _ => k) :=
  ⟨envSupplies_2SAT, secondCompressionTask_of_propA k⟩

/-- hence the bridge cannot be a theorem with the rule-level task: it would make 2-SAT both supplied and tasked. -/
theorem bridge_not_theorem (k : ℕ) :
    ¬ (∀ Γ : LangS, SecondCompressionTask (fun f => f 0) (fun _ => k) ↔ ¬ EnvSupplies Γ) :=
  fun h => ((h twoLangS).1 (secondCompressionTask_of_propA k)) envSupplies_2SAT

/-! ### (3) Endpoint with an abstract environment switch E (E := ¬EnvSupplies Γ): the clause is explicit. -/

def TaskE (E : Prop) (xa kb : (ℕ → ℕ) → ℕ) : Prop := E ∧ SecondCompressionTask xa kb

inductive MeetRoundE (E : Prop) (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundE E xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundE E xa kb t0 i W → meets xa kb W → TaskE E xa kb → (∀ f, j f < stepU xa kb f) →
      MeetRoundE E xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def lastMeetAtE (E : Prop) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundE E xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundE E xa kb t0 (i + 1) W'

theorem meetRoundE_residual {E : Prop} {xa kb t0 : (ℕ → ℕ) → ℕ} {i : ℕ} {W : (ℕ → ℕ) → ℕ}
    (h : MeetRoundE E xa kb t0 (i + 1) W) : ∀ f, 0 < W f ∧ W f ≤ stepU xa kb f := by
  cases h with
  | again j _ _ _ hj =>
    intro f
    have := (step_t_not_written_out (kb f) 0).2.1 (xa f) (j f) (hj f)
    exact ⟨this.1, this.2.1⟩

theorem no_lastMeetAtE {E : Prop} {xa kb t0 : (ℕ → ℕ) → ℕ} (hR : TaskE E xa kb) : ¬ lastMeetAtE E xa kb t0 := by
  rintro ⟨i, W, h, hm, hlast⟩
  have h' := MeetRoundE.again (fun _ => 0) h hm hR (fun f => polyBound_pos _ _)
  exact hlast _ h'

theorem lastMeetAtE_iff (E : Prop) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    lastMeetAtE E xa kb t0 ↔ ¬ TaskE E xa kb ∧ meets xa kb t0 := by
  constructor
  · rintro ⟨i, W, h, hm, hlast⟩
    have hR : ¬ TaskE E xa kb := fun hR => no_lastMeetAtE hR ⟨i, W, h, hm, hlast⟩
    refine ⟨hR, ?_⟩
    cases h with
    | start => exact hm
    | again _ _ _ hR' _ => exact (hR hR').elim
  · rintro ⟨hR, hm⟩
    refine ⟨0, t0, .start, hm, fun W' h => ?_⟩
    cases h with
    | again _ _ _ hR' _ => exact hR hR'

def ClayStepsE (E : Prop) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          lastMeetAtE E (exsData a b τ).1 (exsData a b τ).2.1 (exsData a b τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation →
          lastMeetAtE E (allData a b).1 (allData a b).2.1 (allData a b).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          lastMeetAtE E (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

/-- the judgment's output enters step two through E; the switch is a clause of the definition (see report). -/
def ClayDerivesJ (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsE (¬ EnvSupplies Γ) q.val

theorem clay_eq_endJ (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesJ cnfLangS σ_SAT := by
  rintro ⟨p, q, hE, -, -⟩
  obtain ⟨Δ, m, k0, ρ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
  exact no_lastMeetAtE ⟨not_envSupplies_cnf, secondCompressionTask_exs m k0 τ hk⟩
    (hE Δ &m (Rew.bShift k0) ρ τ d hd)

theorem clay_ne_endJ (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesJ cnfLangS (∼σ_SAT) := by
  rintro ⟨p, q, -, -, hT⟩
  obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
  exact (lastMeetAtE_iff _ _ _ _).1 (hT Δ w x d hd) |>.1 ⟨not_envSupplies_cnf, secondCompressionTask_target (w 0)⟩

theorem clay_coreJ (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesJ satTarget.lang satTarget.sentence ∧ ¬ ClayDerivesJ satTarget.lang (∼satTarget.sentence) :=
  ⟨clay_eq_endJ hCon, clay_ne_endJ hCon⟩

/-- 2-SAT: the judgment says supplied, so step two never arises; what remains is rule 1.3's one-step count. -/
theorem clayStepsE_off_iff {E : Prop} (hE : ¬ E) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) :
    ClayStepsE E p ↔ HandsWithin p := by
  have key : ∀ xa kb t0, lastMeetAtE E xa kb t0 ↔ meets xa kb t0 := fun xa kb t0 =>
    (lastMeetAtE_iff _ _ _ _).trans ⟨fun h => h.2, fun h => ⟨fun g => hE g.1, h⟩⟩
  constructor
  · intro h Δ a b ρ τ d hd; exact (key _ _ _).1 (h.1 Δ a b ρ τ d hd)
  · intro h
    exact ⟨fun Δ a b ρ τ d hd => (key _ _ _).2 (h Δ a b ρ τ d hd),
      fun _ _ _ _ _ _ => (key _ _ _).2 (fun _ => le_rfl), fun _ _ _ _ _ => (key _ _ _).2 (fun _ => le_rfl)⟩

theorem twoSAT_not_blockedJ (p : 𝗣𝗔.Proof twoSATTarget.sentence) (h : HandsWithin (hauptsatzForm p).val) :
    ClayDerivesJ twoSATTarget.lang twoSATTarget.sentence :=
  ⟨p, hauptsatzForm p, (clayStepsE_off_iff (not_not.2 envSupplies_2SAT) _).2 h⟩

theorem clayDerivesJ_verum (Γ : LangS) : ClayDerivesJ Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_, ?_⟩
  · intro Δ a b ρ τ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ a b ρ s h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- be5ab56 check: SatNat's environment (judgment: not supplied), single white-box n, handed t within U:
  step two does not arise and 算完 holds. -/
theorem be5ab56_checkJ (x k t : ℕ) (ht : t ≤ polyBound x k) :
    ¬ EnvSupplies cnfLangS ∧ lastMeetAtE (¬ EnvSupplies cnfLangS) (fun _ => x) (fun _ => k) (fun _ => t) :=
  ⟨not_envSupplies_cnf, (lastMeetAtE_iff _ _ _ _).2 ⟨fun h => not_secondCompressionTask_closed x k h.2, fun _ => ht⟩⟩

/-! ### derivation-layer switch. U classifies the given cut-free proof ("uses an environment-supplied
  construction"); step two is switched by ¬U q. Whatever U is, the 3-SAT side only needs U false on every
  cut-free proof of σ_SAT; the 2-SAT side needs U true on the proof at hand. -/

def ClayDerivesU (U : ∀ {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ), Prop) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsE (¬ U q.val) q.val

theorem clay_eq_endU (U : ∀ {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ), Prop)
    (hU : ∀ (p : 𝗣𝗔.Proof σ_SAT), LK.Derivation.IsCutFree p.derivation → ¬ U p) (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesU U σ_SAT := by
  rintro ⟨p, q, hE, -, -⟩
  obtain ⟨Δ, m, k0, ρ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
  exact no_lastMeetAtE ⟨hU q.val q.property.1, secondCompressionTask_exs m k0 τ hk⟩
    (hE Δ &m (Rew.bShift k0) ρ τ d hd)

theorem derivesU_of_uses (U : ∀ {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ), Prop) {φ : Sentence ℒₒᵣ}
    (p : 𝗣𝗔.Proof φ) (hu : U (hauptsatzForm p).val) (h : HandsWithin (hauptsatzForm p).val) :
    ClayDerivesU U φ :=
  ⟨p, hauptsatzForm p, (clayStepsE_off_iff (not_not.2 hu) _).2 h⟩

end Judgment


/-! ## DRAFT: same goal, two discharge sources; language-free ClayDerivesF. -/

section Necessity
open Cslib.Logic.PL Cslib.Complexity

/-- (1) the first-step goal is universal: at the free instance with k fixed, 命题 A (iii) holds; no language. -/
theorem goal_universal (k : ℕ) : SecondCompressionTask (fun f => f 0) (fun _ => k) :=
  secondCompressionTask_of_propA k

/-- (2) source 1, the environment: the target's decision predicate IS SAT(Γ) for some Γ whose own rules
  supply a closure operation. Read off the target's semantics; no machine is quantified. -/
def DischargedEnv (ρ : ArithmeticSemisentence 1) : Prop :=
  ∃ Γ : LangS, (∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) ∧ EnvSupplies Γ

/-- any environment presenting the general SAT predicate contains every 3-clause relation. -/
lemma clause3_mem {Γ : LangS} (h : ∀ x, SATΓ cnfLangS x ↔ SATΓ Γ x) (s : Fin 3 → Bool) :
    (⟨3, clauseRel s⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ Γ := by
  let c : Clause ℕ := [(0, s 0), (1, s 1), (2, s 2)]
  let φ : CNF ℕ := [c]
  have hsat : SATΓ cnfLangS (Encodable.encode (encCNF φ)) := by
    refine ⟨_, Encodable.encodek _, φ, rfl, fun c' _ => ⟨_, _, rfl⟩, fun _ => s 0, ?_⟩
    simp [φ, c, CNF.eval, Clause.eval, Literal.eval]
  obtain ⟨w, hw, φ', he, hin, -⟩ := (h _).1 hsat
  rw [Encodable.encodek] at hw
  cases Option.some.inj hw
  cases encCNF.injective he
  have hm := hin c (by simp [φ])
  have hc : clauseRelOf c = ⟨3, clauseRel s⟩ := by
    unfold clauseRelOf clauseSign
    show (⟨3, clauseRel (fun j : Fin 3 => (c.get j).2)⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) = ⟨3, clauseRel s⟩
    congr 2; funext j; fin_cases j <;> rfl
  rwa [hc] at hm

/-- whatever Γ presents σ_SAT's predicate is projection-only (Γ ⊇ 3-SAT, `pol_threeSAT_proj`). -/
theorem envOf_sat_only (Γ : LangS) (h : ∀ x, satFormula.Evalb ![x] ↔ SATΓ Γ x) : OnlyProjectionsS Γ := by
  have h' : ∀ x, SATΓ cnfLangS x ↔ SATΓ Γ x := fun x => (satTarget.spec x).symm.trans (h x)
  refine onlyProjectionsS_mono ?_ ((onlyProjectionsS_ofLang _).2 onlyProjections_threeSAT)
  intro R hR
  simp only [ofLang, threeSATLang, Set.mem_ofPred_eq, List.mem_map] at hR
  obtain ⟨i, -, rfl⟩ := hR
  exact clause3_mem h' _

theorem not_dischargedEnv_sat : ¬ DischargedEnv satFormula :=
  fun ⟨Γ, h, hE⟩ => not_only_of_envSupplies hE (envOf_sat_only Γ h)

theorem dischargedEnv_2sat : DischargedEnv sat2Formula := ⟨twoLangS, sat2Formula_spec, envSupplies_2SAT⟩

/-- source 2, the shortcut's own process: the SAME goal, delivered by the shortcut's own counted rounds
  (1.2: its process is computation; 1.1/1.3: counted within U). A round follows while the goal is open. -/
def OwnProcessDelivers (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop := lastMeetAtE True xa kb t0

/-- the goal is delivered: by the environment, or by the shortcut's own counted process. -/
def GoalDelivered (ρ : ArithmeticSemisentence 1) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  DischargedEnv ρ ∨ OwnProcessDelivers xa kb t0

/-- (3) judgment negative ⇒ the same goal must be delivered by the shortcut's own counted process. -/
theorem secondStep_necessary {ρ : ArithmeticSemisentence 1} (hn : ¬ DischargedEnv ρ) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    GoalDelivered ρ xa kb t0 ↔ OwnProcessDelivers xa kb t0 :=
  ⟨fun h => h.resolve_left hn, Or.inr⟩

/-- while the goal is open (n free, 命题 A (iii)), the own process has no last round. -/
theorem ownProcess_no_last {xa kb t0 : (ℕ → ℕ) → ℕ} (hg : SecondCompressionTask xa kb) :
    ¬ OwnProcessDelivers xa kb t0 :=
  no_lastMeetAtE ⟨trivial, hg⟩

/-- no shortcut is denied: on a single white-box n with t within U the own process delivers. -/
theorem ownProcess_bounded (x k t : ℕ) (ht : t ≤ polyBound x k) :
    OwnProcessDelivers (fun _ => x) (fun _ => k) (fun _ => t) :=
  (lastMeetAtE_iff _ _ _ _).2 ⟨fun h => not_secondCompressionTask_closed x k h.2, fun _ => ht⟩

/-- (4) language-free steps: every arising goal is delivered (no Γ parameter, no gate). -/
def ClayStepsF (ρ : ArithmeticSemisentence 1) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ψ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          GoalDelivered ρ (exsData a b τ).1 (exsData a b τ).2.1 (exsData a b τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ψ))⦄),
        StepOf (LK.Derivation.all s) p.derivation →
          GoalDelivered ρ (allData a b).1 (allData a b).2.1 (allData a b).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          GoalDelivered ρ (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

/-- ρ is the target's decision formula (part of the sentence), not a language. -/
def ClayDerivesF (ρ : ArithmeticSemisentence 1) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsF ρ q.val

theorem clay_eq_endF (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesF satFormula σ_SAT := by
  rintro ⟨p, q, hE, -, -⟩
  obtain ⟨Δ, m, k0, ψ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
  exact ownProcess_no_last (secondCompressionTask_exs m k0 τ hk)
    ((secondStep_necessary not_dischargedEnv_sat _ _ _).1 (hE Δ &m (Rew.bShift k0) ψ τ d hd))

theorem clay_ne_endF (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesF satFormula (∼σ_SAT) := by
  rintro ⟨p, q, -, -, hT⟩
  obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
  exact ownProcess_no_last (secondCompressionTask_target (w 0))
    ((secondStep_necessary not_dischargedEnv_sat _ _ _).1 (hT Δ w x d hd))

theorem clay_coreF (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesF satFormula σ_SAT ∧ ¬ ClayDerivesF satFormula (∼σ_SAT) :=
  ⟨clay_eq_endF hCon, clay_ne_endF hCon⟩

/-- environment-discharged targets: derivable from any PA proof (no HandsWithin needed). -/
theorem derivesF_of_discharged {ρ : ArithmeticSemisentence 1} (hD : DischargedEnv ρ) {φ : Sentence ℒₒᵣ}
    (p : 𝗣𝗔.Proof φ) : ClayDerivesF ρ φ :=
  ⟨p, hauptsatzForm p, fun _ _ _ _ _ _ _ => Or.inl hD, fun _ _ _ _ _ _ => Or.inl hD, fun _ _ _ _ _ => Or.inl hD⟩

theorem twoSAT_derivesF (p : 𝗣𝗔.Proof twoSATTarget.sentence) : ClayDerivesF sat2Formula twoSATTarget.sentence :=
  derivesF_of_discharged dischargedEnv_2sat p

/-- collapse check: on the environment-discharged side, ClayDerivesF IS PA provability. -/
theorem clayDerivesF_iff_of_discharged {ρ : ArithmeticSemisentence 1} (hD : DischargedEnv ρ) (φ : Sentence ℒₒᵣ) :
    ClayDerivesF ρ φ ↔ Nonempty (𝗣𝗔.Proof φ) :=
  ⟨fun ⟨p, _⟩ => ⟨p⟩, fun ⟨p⟩ => derivesF_of_discharged hD p⟩

theorem clayDerivesF_verum (ρ : ArithmeticSemisentence 1) : ClayDerivesF ρ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_, ?_⟩
  · intro Δ a b ψ τ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ a b ψ s h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- be5ab56 check: σ_SAT's environment does not discharge, yet on a single white-box n the own process delivers. -/
theorem be5ab56_checkF (x k t : ℕ) (ht : t ≤ polyBound x k) :
    ¬ DischargedEnv satFormula ∧ GoalDelivered satFormula (fun _ => x) (fun _ => k) (fun _ => t) :=
  ⟨not_dischargedEnv_sat, Or.inr (ownProcess_bounded x k t ht)⟩

end Necessity


/-! ## DRAFT: all-ones target; one-step discharge (finite scan); σ_SAT side. -/

section OneStep
open Encodable
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Semiformula
open Cslib.Logic.PL Cslib.Complexity

/-- the target sentence of a decision formula ρ (σ_SAT = targetSentence satFormula). -/
noncomputable def targetSentence (ρ : ArithmeticSemisentence 1) : ArithmeticSentence :=
  σL ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (ρ /[#1]))

theorem targetSentence_sat : targetSentence satFormula = σ_SAT := rfl

/-! ### (1) all-ones target. -/

def AllOnes (x : ℕ) : Prop := ∃ w : List Bool, decode (α := List Bool) x = some w ∧ ∀ b ∈ w, b = true

def onesCheck (x : ℕ) : Bool := Option.casesOn (decode (α := List Bool) x) false (fun w => w.all id)

lemma primrec_onesCheck : Primrec onesCheck := by
  have hp : Primrec₂ (fun (_ : List Bool) (b : Bool) => id b) := Primrec.snd
  have hall : Primrec (fun w : List Bool => w.all id) := (Primrec.list_all Primrec.id hp).of_eq fun _ => rfl
  exact (Primrec.option_casesOn (Primrec.decode (α := List Bool)) (Primrec.const false)
    (show Primrec₂ (fun (_ : ℕ) (w : List Bool) => w.all id) from hall.comp Primrec.snd)).of_eq fun _ => rfl

theorem onesCheck_eq_true_iff (x : ℕ) : onesCheck x = true ↔ AllOnes x := by
  unfold onesCheck AllOnes
  cases decode (α := List Bool) x with
  | none => simp
  | some w => simp

def onesChar (v : List.Vector ℕ 1) : ℕ := cond (onesCheck (v.get 0)) 1 0

lemma partrec'_onesChar : Nat.Partrec' (fun v : List.Vector ℕ 1 => Part.some (onesChar v)) :=
  Nat.Partrec'.of_part <| (Primrec.to_comp
    ((Primrec.cond (primrec_onesCheck.comp (Primrec.vector_get.comp Primrec.id (Primrec.const 0)))
      (Primrec.const 1) (Primrec.const 0)).of_eq fun _ => rfl)).partrec.of_eq fun _ => rfl

noncomputable def onesGraph : ArithmeticSemisentence 2 := codeOfPartrec' (fun v => Part.some (onesChar v))
noncomputable def onesFormula : ArithmeticSemisentence 1 := onesGraph /[‘1’, #0]

theorem onesFormula_spec (x : ℕ) : onesFormula.Evalb ![x] ↔ AllOnes x := by
  have hgraph : onesFormula.Evalb ![x] ↔ onesGraph.Evalb (1 :> ![x]) := by
    simp [onesFormula, Semiformula.eval_substs]
  refine hgraph.trans ?_
  have hs : onesGraph.Evalb (1 :> ![x]) ↔ 1 = onesChar (List.Vector.ofFn ![x]) := by
    simpa [onesGraph] using codeOfPartrec'_spec partrec'_onesChar (y := 1) (v := ![x])
  have hc : onesChar (List.Vector.ofFn ![x]) = cond (onesCheck x) 1 0 := by simp [onesChar]
  rw [hs, hc, ← onesCheck_eq_true_iff]
  cases onesCheck x <;> simp

/-- all-ones is not presented as SAT(Γ) for any Γ: the word [true] is all ones but no CNF encoding. -/
theorem not_dischargedEnv_ones : ¬ DischargedEnv onesFormula := by
  rintro ⟨Γ, h, -⟩
  have h1 : AllOnes (Encodable.encode [true]) := ⟨[true], Encodable.encodek _, by simp⟩
  obtain ⟨w, hw, φ, he, -, -⟩ := (h _).1 ((onesFormula_spec _).2 h1)
  rw [Encodable.encodek] at hw
  cases Option.some.inj hw
  have := isEncCNF_encCNF φ
  rw [he] at this
  revert this; decide +kernel

/-- generic = end under the 1485 definition: any target the environment does not discharge is blocked. -/
theorem blockedF_of_not_discharged (ρ : ArithmeticSemisentence 1) (hD : ¬ DischargedEnv ρ)
    (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesF ρ (targetSentence ρ) := by
  rintro ⟨p, q, hE, -, -⟩
  obtain ⟨Δ, m, k0, ψ, τ, hk, d, hd⟩ := descent_eq_dataL _ hCon q.val q.property.1
  exact ownProcess_no_last (secondCompressionTask_exs m k0 τ hk)
    ((secondStep_necessary hD _ _ _).1 (hE Δ &m (Rew.bShift k0) ψ τ d hd))

/-- (1) CONFIRMED: under ClayDerivesF (27c5a13) the all-ones target is blocked, whatever PA proof. -/
theorem ones_blockedF (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesF onesFormula (targetSentence onesFormula) :=
  blockedF_of_not_discharged _ not_dischargedEnv_ones hCon

/-! ### (2) one-step discharge: a finite-state scan, one bounded update per input cell (the n → n+1 step adds one
  cell and a bounded amount of counted work). Existential (an upper bound), target-side. -/

def FiniteScan (P : ℕ → Prop) : Prop :=
  ∃ (q : ℕ) (s0 : Fin q) (δ : Fin q → Bool → Fin q) (acc : Fin q → Bool),
    ∀ x, P x ↔ ∃ w : List Bool, decode (α := List Bool) x = some w ∧ acc (w.foldl δ s0) = true

def onesδ : Fin 2 → Bool → Fin 2 := fun s b => if b then s else 0

lemma onesδ_zero (w : List Bool) : w.foldl onesδ 0 = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [List.foldl, onesδ] using ih

lemma onesδ_one (w : List Bool) : w.foldl onesδ 1 = 1 ↔ ∀ b ∈ w, b = true := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b
    · simp [List.foldl, onesδ, onesδ_zero]
    · simpa [List.foldl, onesδ] using ih

theorem finiteScan_ones : FiniteScan AllOnes := by
  refine ⟨2, 1, onesδ, fun s => decide (s = 1), fun x => ?_⟩
  unfold AllOnes
  constructor
  · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by simpa using (onesδ_one w).2 h⟩
  · rintro ⟨w, hw, h⟩; exact ⟨w, hw, (onesδ_one w).1 (by simpa using h)⟩

/-- the generalized first-step judgment: discharged in one step by the environment's closure operation OR by
  the target's own finite-scan rule. -/
def OneStep (ρ : ArithmeticSemisentence 1) : Prop :=
  DischargedEnv ρ ∨ FiniteScan (fun x => ρ.Evalb ![x])

theorem oneStep_ones : OneStep onesFormula :=
  Or.inr (by
    obtain ⟨q, s0, δ, acc, h⟩ := finiteScan_ones
    exact ⟨q, s0, δ, acc, fun x => (onesFormula_spec x).trans (h x)⟩)

theorem oneStep_2sat : OneStep sat2Formula := Or.inl dischargedEnv_2sat

/-- steps with an abstract discharge source D (D := OneStep ρ). -/
def ClayStepsG (D : Prop) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ψ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          D ∨ OwnProcessDelivers (exsData a b τ).1 (exsData a b τ).2.1 (exsData a b τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ψ))⦄),
        StepOf (LK.Derivation.all s) p.derivation →
          D ∨ OwnProcessDelivers (allData a b).1 (allData a b).2.1 (allData a b).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          D ∨ OwnProcessDelivers (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerives1 (ρ : ArithmeticSemisentence 1) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsG (OneStep ρ) q.val

theorem derives1_of_oneStep {ρ : ArithmeticSemisentence 1} (h : OneStep ρ) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) :
    ClayDerives1 ρ φ :=
  ⟨p, hauptsatzForm p, fun _ _ _ _ _ _ _ => Or.inl h, fun _ _ _ _ _ _ => Or.inl h, fun _ _ _ _ _ => Or.inl h⟩

/-- all-ones: not blocked under the generalized judgment, from any PA proof. -/
theorem ones_derives1 (p : 𝗣𝗔.Proof (targetSentence onesFormula)) : ClayDerives1 onesFormula (targetSentence onesFormula) :=
  derives1_of_oneStep oneStep_ones p

theorem twoSAT_derives1 (p : 𝗣𝗔.Proof twoSATTarget.sentence) : ClayDerives1 sat2Formula twoSATTarget.sentence :=
  derives1_of_oneStep oneStep_2sat p

theorem clayDerives1_iff_of_oneStep {ρ : ArithmeticSemisentence 1} (h : OneStep ρ) (φ : Sentence ℒₒᵣ) :
    ClayDerives1 ρ φ ↔ Nonempty (𝗣𝗔.Proof φ) :=
  ⟨fun ⟨p, _⟩ => ⟨p⟩, fun ⟨p⟩ => derives1_of_oneStep h p⟩

/-- generic: any target with no one-step discharge is blocked at the = end (hCon only). -/
theorem blocked1_of_not (ρ : ArithmeticSemisentence 1) (h : ¬ OneStep ρ) (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives1 ρ (targetSentence ρ) := by
  rintro ⟨p, q, hE, -, -⟩
  obtain ⟨Δ, m, k0, ψ, τ, hk, d, hd⟩ := descent_eq_dataL _ hCon q.val q.property.1
  exact ownProcess_no_last (secondCompressionTask_exs m k0 τ hk)
    ((hE Δ &m (Rew.bShift k0) ψ τ d hd).resolve_left h)

/-! ### (3) σ_SAT: the environment half is a theorem; the scan half is an extra premise. -/

theorem not_oneStep_sat_iff : ¬ OneStep satFormula ↔ ¬ FiniteScan (fun x => satFormula.Evalb ![x]) :=
  ⟨fun h hs => h (Or.inr hs), fun h hs => hs.elim not_dischargedEnv_sat h⟩

theorem clay_core1 (hScan : ¬ FiniteScan (fun x => satFormula.Evalb ![x])) (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives1 satFormula σ_SAT ∧ ¬ ClayDerives1 satFormula (∼σ_SAT) := by
  have h : ¬ OneStep satFormula := not_oneStep_sat_iff.2 hScan
  refine ⟨blocked1_of_not _ h hCon, ?_⟩
  rintro ⟨p, q, -, -, hT⟩
  obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
  exact ownProcess_no_last (secondCompressionTask_target (w 0)) ((hT Δ w x d hd).resolve_left h)

theorem clayDerives1_verum (ρ : ArithmeticSemisentence 1) : ClayDerives1 ρ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_, ?_⟩
  · intro Δ a b ψ τ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ a b ψ s h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

theorem be5ab56_check1 (x k t : ℕ) (ht : t ≤ polyBound x k) :
    ¬ DischargedEnv satFormula ∧ (OneStep satFormula ∨ OwnProcessDelivers (fun _ => x) (fun _ => k) (fun _ => t)) :=
  ⟨not_dischargedEnv_sat, Or.inr (ownProcess_bounded x k t ht)⟩

/-! ### stability. OneStep is predicate-level: rewriting the defining formula cannot switch it. -/

theorem dischargedEnv_congr {ρ ρ' : ArithmeticSemisentence 1} (h : ∀ x : ℕ, ρ.Evalb (![x] : Fin 1 → ℕ) ↔ ρ'.Evalb (![x] : Fin 1 → ℕ)) :
    DischargedEnv ρ ↔ DischargedEnv ρ' :=
  ⟨fun ⟨Γ, hΓ, hE⟩ => ⟨Γ, fun x => (h x).symm.trans (hΓ x), hE⟩,
   fun ⟨Γ, hΓ, hE⟩ => ⟨Γ, fun x => (h x).trans (hΓ x), hE⟩⟩

theorem oneStep_congr {ρ ρ' : ArithmeticSemisentence 1} (h : ∀ x : ℕ, ρ.Evalb (![x] : Fin 1 → ℕ) ↔ ρ'.Evalb (![x] : Fin 1 → ℕ)) :
    OneStep ρ ↔ OneStep ρ' := by
  unfold OneStep FiniteScan
  rw [dischargedEnv_congr h]
  constructor
  · rintro (hD | ⟨q, s0, δ, acc, hs⟩)
    · exact Or.inl hD
    · exact Or.inr ⟨q, s0, δ, acc, fun x => (h x).symm.trans (hs x)⟩
  · rintro (hD | ⟨q, s0, δ, acc, hs⟩)
    · exact Or.inl hD
    · exact Or.inr ⟨q, s0, δ, acc, fun x => (h x).trans (hs x)⟩

/-- any formula presenting SatNat is not environment-discharged (formula-invariant SAT side, environment half). -/
theorem not_dischargedEnv_of_presents_sat {ρ : ArithmeticSemisentence 1} (h : ∀ x : ℕ, ρ.Evalb (![x] : Fin 1 → ℕ) ↔ SatNat x) :
    ¬ DischargedEnv ρ :=
  fun hD => not_dischargedEnv_sat ((dischargedEnv_congr fun x => (h x).trans (satFormula_spec x).symm).1 hD)

end OneStep


/-! ## DRAFT: J7 link 2 (B4) as a theorem. The round's task is built from the solution-side state. -/

section Bridge

variable {n : ℕ}

/-- one round of round maps (link 1, CLASSIFICATION only: a step-2 fit for a target in environment Γ is read as
  combining candidates by Γ's polymorphisms; this is not claimed for all algorithms). -/
def roundStep (Γ : LangS) (S : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {t | t ∈ S ∨ ∃ (m : ℕ) (f : (Fin m → Bool) → Bool) (ts : Fin m → Fin n → Bool),
      ClosedS Γ f ∧ (∀ i, ts i ∈ S) ∧ t = fun j => f (fun i => ts i j)}

def roundSet (Γ : LangS) (S : Set (Fin n → Bool)) : ℕ → Set (Fin n → Bool)
  | 0 => S
  | i + 1 => roundStep Γ (roundSet Γ S i)

/-- B2 (one round): in SAT's environment a round generates nothing new. -/
theorem roundStep_cnf (S : Set (Fin n → Bool)) : roundStep cnfLangS S = S := by
  ext t
  constructor
  · rintro (h | ⟨m, f, ts, hf, hts, rfl⟩)
    · exact h
    · obtain ⟨i, rfl⟩ := onlyProjections_cnf m f hf
      exact hts i
  · exact Or.inl

theorem roundSet_cnf (S : Set (Fin n → Bool)) (i : ℕ) : roundSet cnfLangS S i = S := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [roundSet, ih, roundStep_cnf]

/-- B3: in 2-SAT's environment a round can generate something new (majority of 100, 010, 001 is 000). -/
def candS : Set (Fin 3 → Bool) := {![true, false, false], ![false, true, false], ![false, false, true]}
def goalG : Set (Fin 3 → Bool) := {![false, false, false]}

theorem maj_mem_round_two : ![false, false, false] ∈ roundSet twoLangS candS 1 := by
  refine Or.inr ⟨3, opMaj, ![![true, false, false], ![false, true, false], ![false, false, true]],
    fun R hR => by obtain ⟨s, rfl⟩ := hR; exact twoClause_maj s, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [roundSet, candS]
  · funext j; fin_cases j <;> rfl

theorem not_mem_candS : ![false, false, false] ∉ candS := by
  simp only [candS, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrFun h 0 <;> have := congrFun h 1 <;> simp_all

/-- the round's task content: the part of the goal not yet produced (built from the solution-side state). -/
def residual (G S : Set (Fin n → Bool)) : Set (Fin n → Bool) := G \ S

/-- the round's time task: open while the residual is nonempty and the window task (命题 A (iii)) holds. -/
def RoundTaskOpen (Γ : LangS) (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) : Prop :=
  (residual G (roundSet Γ S i)).Nonempty ∧ SecondCompressionTask xa kb

/-- equal round state ⇒ equal task (congruence). -/
theorem roundTask_congr {Γ Γ' : LangS} {G S S' : Set (Fin n → Bool)} {xa kb : (ℕ → ℕ) → ℕ} {i i' : ℕ}
    (h : roundSet Γ S i = roundSet Γ' S' i') : RoundTaskOpen Γ G S xa kb i ↔ RoundTaskOpen Γ' G S' xa kb i' := by
  unfold RoundTaskOpen; rw [h]

/-- B4 AS A THEOREM: in SAT's environment every round carries the same task as round 0. -/
theorem roundTask_same_cnf (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) :
    RoundTaskOpen cnfLangS G S xa kb (i + 1) ↔ RoundTaskOpen cnfLangS G S xa kb i :=
  roundTask_congr (by rw [roundSet_cnf, roundSet_cnf])

/-- not constant by definition: in 2-SAT's environment the task is open at round 0 and closed at round 1. -/
theorem roundTask_changes_two (xa kb : (ℕ → ℕ) → ℕ) (hT : SecondCompressionTask xa kb) :
    RoundTaskOpen twoLangS goalG candS xa kb 0 ∧ ¬ RoundTaskOpen twoLangS goalG candS xa kb 1 := by
  refine ⟨⟨⟨![false, false, false], rfl, not_mem_candS⟩, hT⟩, ?_⟩
  rintro ⟨⟨t, ht, hn⟩, -⟩
  simp only [goalG, Set.mem_singleton_iff] at ht
  subst ht
  exact hn maj_mem_round_two

/-- the round loop with the round-indexed task. -/
inductive MeetRoundS (Γ : LangS) (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundS Γ G S xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundS Γ G S xa kb t0 i W → meets xa kb W → RoundTaskOpen Γ G S xa kb i →
      (∀ f, j f < stepU xa kb f) → MeetRoundS Γ G S xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def lastMeetAtS (Γ : LangS) (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundS Γ G S xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundS Γ G S xa kb t0 (i + 1) W'

/-- in SAT's environment the round-indexed loop IS the existing gated loop (E := residual nonempty), so the
  existing lemmas apply. -/
theorem meetRoundS_cnf_iff (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) (i : ℕ) (W : (ℕ → ℕ) → ℕ) :
    MeetRoundS cnfLangS G S xa kb t0 i W ↔ MeetRoundE (residual G S).Nonempty xa kb t0 i W := by
  have key : ∀ i, RoundTaskOpen cnfLangS G S xa kb i ↔ TaskE (residual G S).Nonempty xa kb := fun i => by
    unfold RoundTaskOpen TaskE; rw [roundSet_cnf]
  constructor
  · intro h
    induction h with
    | start => exact .start
    | again j _ hm hR hj ih => exact .again j ih hm ((key _).1 hR) hj
  · intro h
    induction h with
    | start => exact .start
    | again j _ hm hR hj ih => exact .again j ih hm ((key _).2 hR) hj

theorem lastMeetAtS_cnf_iff (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    lastMeetAtS cnfLangS G S xa kb t0 ↔ lastMeetAtE (residual G S).Nonempty xa kb t0 := by
  unfold lastMeetAtS lastMeetAtE
  simp only [meetRoundS_cnf_iff]

/-- SAT side: goal not yet produced + window task open (命题 A (iii)) ⇒ no last round (existing lemma). -/
theorem no_lastMeetAtS_cnf {G S : Set (Fin n → Bool)} {xa kb t0 : (ℕ → ℕ) → ℕ}
    (hG : (residual G S).Nonempty) (hT : SecondCompressionTask xa kb) : ¬ lastMeetAtS cnfLangS G S xa kb t0 := by
  rw [lastMeetAtS_cnf_iff]; exact no_lastMeetAtE ⟨hG, hT⟩

/-- at the free instance with k fixed (命题 A (iii)). -/
theorem no_lastMeetAtS_cnf_free (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) :
    ¬ lastMeetAtS cnfLangS goalG candS (fun f => f 0) (fun _ => k) t0 :=
  no_lastMeetAtS_cnf ⟨![false, false, false], rfl, not_mem_candS⟩ (secondCompressionTask_of_propA k)

/-- 2-SAT side, SAME data, SAME window task open: the round closes the residual and the loop has a last round. -/
theorem lastMeetAtS_two (xa kb t0 : (ℕ → ℕ) → ℕ) (hT : SecondCompressionTask xa kb) (ht0 : meets xa kb t0) :
    lastMeetAtS twoLangS goalG candS xa kb t0 := by
  obtain ⟨h0, h1⟩ := roundTask_changes_two xa kb hT
  have hr : MeetRoundS twoLangS goalG candS xa kb t0 1 (fun f => stepU xa kb f - 0) :=
    .again (fun _ => 0) .start ht0 h0 (fun f => polyBound_pos _ _)
  refine ⟨1, _, hr, fun f => Nat.sub_le _ _, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact h1 hR

theorem two_vs_cnf_free (k : ℕ) :
    lastMeetAtS twoLangS goalG candS (fun f => f 0) (fun _ => k) (fun f => stepU (fun f => f 0) (fun _ => k) f) ∧
    ¬ lastMeetAtS cnfLangS goalG candS (fun f => f 0) (fun _ => k) (fun f => stepU (fun f => f 0) (fun _ => k) f) :=
  ⟨lastMeetAtS_two _ _ _ (secondCompressionTask_of_propA k) (fun _ => le_rfl), no_lastMeetAtS_cnf_free k _⟩

/-- be5ab56-type: a single white-box n (window task closed) gives a last round in SAT's environment too. -/
theorem lastMeetAtS_cnf_bounded (G S : Set (Fin n → Bool)) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    lastMeetAtS cnfLangS G S (fun _ => x) (fun _ => k) (fun _ => t) := by
  rw [lastMeetAtS_cnf_iff]
  exact (lastMeetAtE_iff _ _ _ _).2 ⟨fun h => not_secondCompressionTask_closed x k h.2, fun _ => ht⟩

/-- goal already produced: a last round in SAT's environment too (the solution-side state matters). -/
theorem lastMeetAtS_cnf_done (G S : Set (Fin n → Bool)) (hGS : G ⊆ S) (xa kb t0 : (ℕ → ℕ) → ℕ)
    (ht0 : meets xa kb t0) : lastMeetAtS cnfLangS G S xa kb t0 := by
  rw [lastMeetAtS_cnf_iff]
  exact (lastMeetAtE_iff _ _ _ _).2 ⟨fun h => by obtain ⟨⟨t, htG, htS⟩, -⟩ := h; exact htS (hGS htG), ht0⟩

end Bridge


/-! ## DRAFT: the delivery dichotomy by cases on a rule-level object. -/

section Dichotomy

/-- a counted round on candidate tuples: one counted step per cell (1.1), the same bit rule g at every cell. -/
def applyRound {m n : ℕ} (g : (Fin m → Bool) → Bool) (ts : Fin m → Fin n → Bool) : Fin n → Bool :=
  fun j => g (fun i => ts i j)

/-- Clay count of one round: n cells, one step each (1.1/1.3 bookkeeping). -/
def roundCount (n : ℕ) : ℕ := n

/-- the round is sound for EVERY instance of the target's language: its output stays in each relation of Γ
  whenever its inputs do. (This is literally `ClosedS`: environment-supplied = uniformly sound.) -/
def UniformlySound {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) : Prop :=
  ∀ R ∈ Γ, ∀ ts : Fin m → Fin R.1 → Bool, (∀ i, R.2 (ts i) = true) → R.2 (applyRound g ts) = true

theorem uniformlySound_iff {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) : UniformlySound Γ g ↔ ClosedS Γ g :=
  Iff.rfl

/-- the dichotomy, by cases (excluded middle on uniform soundness). -/
theorem delivery_dichotomy {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) :
    UniformlySound Γ g ∨ ¬ UniformlySound Γ g := em _

/-- content 1: in SAT's environment a uniformly sound round hands back one input unchanged. -/
theorem sound_round_proj_cnf {m n : ℕ} (g : (Fin m → Bool) → Bool) (hg : UniformlySound cnfLangS g)
    (ts : Fin m → Fin n → Bool) : ∃ i, applyRound g ts = ts i := by
  obtain ⟨i, rfl⟩ := onlyProjections_cnf m g hg
  exact ⟨i, rfl⟩

/-- content 2: in SAT's environment any round that produces something new is NOT uniformly sound (own work). -/
theorem new_imp_own_cnf {m n : ℕ} (g : (Fin m → Bool) → Bool) (ts : Fin m → Fin n → Bool)
    (hnew : ∀ i, applyRound g ts ≠ ts i) : ¬ UniformlySound cnfLangS g :=
  fun hg => by obtain ⟨i, hi⟩ := sound_round_proj_cnf g hg ts; exact hnew i hi

/-- content 3: in 2-SAT's environment a uniformly sound round produces something new (majority). -/
theorem sound_new_two :
    UniformlySound twoLangS opMaj ∧
      ∀ i, applyRound opMaj ![![true, false, false], ![false, true, false], ![false, false, true]] ≠
        (![![true, false, false], ![false, true, false], ![false, false, true]] : Fin 3 → Fin 3 → Bool) i := by
  refine ⟨fun R hR => by obtain ⟨s, rfl⟩ := hR; exact twoClause_maj s, ?_⟩
  intro i h
  have := congrFun h i
  fin_cases i <;> simp [applyRound, opMaj] at this

/-- content 4: the own branch is not empty: AND, OR, majority, minority are own work in SAT's environment. -/
theorem own_nonempty_cnf :
    ¬ UniformlySound cnfLangS opAnd ∧ ¬ UniformlySound cnfLangS opOr ∧
      ¬ UniformlySound cnfLangS opMaj ∧ ¬ UniformlySound cnfLangS opMin :=
  ⟨not_closed_of_only onlyProjections_cnf _ opAnd_not_proj, not_closed_of_only onlyProjections_cnf _ opOr_not_proj',
   not_closed_of_only onlyProjections_cnf _ opMaj_not_proj, not_closed_of_only onlyProjections_cnf _ opMin_not_proj'⟩

/-- content 5 (honesty): at ONE instance an own round can produce the goal outright (AND of 100, 010 = 000).
  So the rules alone do not force the own branch to carry the same task: only uniform soundness does. -/
theorem own_round_can_deliver :
    ¬ UniformlySound cnfLangS opAnd ∧
      applyRound opAnd ![![true, false, false], ![false, true, false]] = (![false, false, false] : Fin 3 → Bool) ∧
      (![false, false, false] : Fin 3 → Bool) ∉ candS := by
  refine ⟨own_nonempty_cnf.1, ?_, not_mem_candS⟩
  funext j; fin_cases j <;> rfl

/-- content 6: an own round is unsound on some instance of the language: some relation of Γ and inputs in it
  whose output leaves it (unfolded ¬ClosedS; per-instance checking is then the own process's counted work). -/
theorem own_unsound_somewhere {m : ℕ} {Γ : LangS} {g : (Fin m → Bool) → Bool} (h : ¬ UniformlySound Γ g) :
    ∃ R ∈ Γ, ∃ ts : Fin m → Fin R.1 → Bool, (∀ i, R.2 (ts i) = true) ∧ R.2 (applyRound g ts) = false := by
  unfold UniformlySound at h
  push_neg at h
  obtain ⟨R, hR, ts, hts, hout⟩ := h
  exact ⟨R, hR, ts, hts, by simpa using hout⟩

/-- the uniformly sound rounds are exactly Bridge's round maps: the env branch has the round structure
  (roundTask_same_cnf) by theorem. -/
theorem roundStep_eq_sound (Γ : LangS) {n : ℕ} (S : Set (Fin n → Bool)) :
    roundStep Γ S = {t | t ∈ S ∨ ∃ (m : ℕ) (g : (Fin m → Bool) → Bool) (ts : Fin m → Fin n → Bool),
      UniformlySound Γ g ∧ (∀ i, ts i ∈ S) ∧ t = applyRound g ts} := rfl

end Dichotomy


/-! ## DRAFT: own bit rule at free n: unsound instances at every size; the link to the task. -/

section OwnLoop

/-- the solution set, over n variables, of a one-constraint instance: relation R placed on variables emb. -/
def CylSol {n : ℕ} (R : Σ w : ℕ, (Fin w → Bool) → Bool) (emb : Fin R.1 → Fin n) : Set (Fin n → Bool) :=
  {t | R.2 (t ∘ emb) = true}

/-- a round with bit rule g is sound on a solution set: it maps solutions to solutions. -/
def SoundOn {m n : ℕ} (g : (Fin m → Bool) → Bool) (Sol : Set (Fin n → Bool)) : Prop :=
  ∀ ts : Fin m → Fin n → Bool, (∀ i, ts i ∈ Sol) → applyRound g ts ∈ Sol

/-- pad a width-w tuple to n ≥ w variables (extra variables set to false). -/
def padT {w n : ℕ} (t : Fin w → Bool) : Fin n → Bool := fun j => if h : (j : ℕ) < w then t ⟨j, h⟩ else false

lemma padT_comp {w n : ℕ} (hwn : w ≤ n) (t : Fin w → Bool) : (padT t : Fin n → Bool) ∘ Fin.castLE hwn = t := by
  funext j; simp [padT, Fin.castLE, j.isLt]

lemma applyRound_comp {m w n : ℕ} (g : (Fin m → Bool) → Bool) (ts : Fin m → Fin n → Bool) (e : Fin w → Fin n) :
    applyRound g ts ∘ e = applyRound g (fun i => ts i ∘ e) := rfl

/-- own bit rule (fixed, independent of n) in SAT's environment: unsound instances at EVERY size n ≥ w0.
  The bad instance is placed inside n variables (padding). -/
theorem own_unsound_every_size {m : ℕ} {g : (Fin m → Bool) → Bool} (h : ¬ UniformlySound cnfLangS g) :
    ∃ w0, ∀ n, w0 ≤ n → ∃ R ∈ cnfLangS, ∃ emb : Fin R.1 → Fin n, ¬ SoundOn g (CylSol R emb) := by
  obtain ⟨R, hR, ts, hts, hout⟩ := own_unsound_somewhere h
  refine ⟨R.1, fun n hn => ⟨R, hR, Fin.castLE hn, fun hs => ?_⟩⟩
  have hin : ∀ i, (padT (ts i) : Fin n → Bool) ∈ CylSol R (Fin.castLE hn) := fun i => by
    show R.2 (padT (ts i) ∘ Fin.castLE hn) = true
    rw [padT_comp]; exact hts i
  have := hs (fun i => padT (ts i)) hin
  change R.2 (applyRound g (fun i => padT (ts i)) ∘ Fin.castLE hn) = true at this
  rw [applyRound_comp] at this
  simp only [padT_comp] at this
  rw [hout] at this; exact Bool.false_ne_true this

/-- unbounded form: for every N there is an instance of size ≥ N on which the own rule must be checked. -/
theorem own_check_unbounded {m : ℕ} {g : (Fin m → Bool) → Bool} (h : ¬ UniformlySound cnfLangS g) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∃ R ∈ cnfLangS, ∃ emb : Fin R.1 → Fin n, ¬ SoundOn g (CylSol R emb) := by
  obtain ⟨w0, hw⟩ := own_unsound_every_size h
  exact ⟨max N w0, le_max_left _ _, hw _ (le_max_right _ _)⟩

/-- environment-supplied rule (2-SAT's majority): sound on every instance of every size; no check needed. -/
theorem env_sound_every_size {m : ℕ} {Γ : LangS} {g : (Fin m → Bool) → Bool} (h : UniformlySound Γ g) :
    ∀ n, ∀ R ∈ Γ, ∀ emb : Fin R.1 → Fin n, SoundOn g (CylSol R emb) := by
  intro n R hR emb ts hts
  show R.2 (applyRound g ts ∘ emb) = true
  rw [applyRound_comp]; exact h R hR _ hts

theorem twoSAT_no_check (n : ℕ) : ∀ R ∈ twoLangS, ∀ emb : Fin R.1 → Fin n, SoundOn opMaj (CylSol R emb) :=
  env_sound_every_size sound_new_two.1 n

/-- the per-instance check reads every cell of the candidate: n counted steps (1.1), unbounded in n. -/
theorem checkCount_unbounded (N : ℕ) : ∃ n, N ≤ n ∧ N ≤ roundCount n := ⟨N, le_rfl, le_rfl⟩

/-- the own process at free n: the check is needed at unboundedly large sizes AND the window task holds. -/
theorem own_task_free {m : ℕ} {g : (Fin m → Bool) → Bool} (h : ¬ UniformlySound cnfLangS g) (k : ℕ) :
    (∀ N, ∃ n, N ≤ n ∧ ∃ R ∈ cnfLangS, ∃ emb : Fin R.1 → Fin n, ¬ SoundOn g (CylSol R emb)) ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k) :=
  ⟨own_check_unbounded h, secondCompressionTask_of_propA k⟩

/-- honesty: the task half holds with NO assumption on g, so "check needed ⇒ task" adds no content to the task. -/
theorem task_free_unconditional {m : ℕ} (g : (Fin m → Bool) → Bool) (Γ : LangS) (k : ℕ) :
    (UniformlySound Γ g ∨ ¬ UniformlySound Γ g) → SecondCompressionTask (fun f => f 0) (fun _ => k) :=
  fun _ => secondCompressionTask_of_propA k

end OwnLoop


/-! ## (redirect): the SAT-side chain (1)–(4) composed in one theorem. -/

section Chain

/-- (1) projections only ⇒ the environment supplies nothing (any new work is own work, ¬DischargedEnv);
  (2) step 2 is given step 1's goal: the own process at a delivery step runs on THAT step's data (xa, kb)
      (OwnProcessDelivers takes the step's own data; paper 2.2.1 steps 3–4);
  (3) at free n that goal is SecondCompressionTask (命题 A (iii));
  (4) so the own process has no last round, and neither end is derivable. -/
theorem sat_side_chain (hCon : Entailment.Consistent 𝗣𝗔) :
    OnlyProjectionsS cnfLangS ∧
    (∀ (m n : ℕ) (g : (Fin m → Bool) → Bool) (ts : Fin m → Fin n → Bool),
        (∀ i, applyRound g ts ≠ ts i) → ¬ UniformlySound cnfLangS g) ∧
    ¬ DischargedEnv satFormula ∧
    (∀ (p : 𝗣𝗔.Proof σ_SAT) (q : CutFreeForm p),
      ∃ (Δ : LK.Sequent ℒₒᵣ) (m : ℕ) (k0 : SyntacticTerm ℒₒᵣ) (ψ : Semiproposition ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
            ⇜ ![#0, &m, Rew.bShift k0]) ⋏ ψ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) q.val.derivation ∧
        (GoalDelivered satFormula (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1
            (exsData &m (Rew.bShift k0) τ).2.2 ↔
          OwnProcessDelivers (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1
            (exsData &m (Rew.bShift k0) τ).2.2) ∧
        SecondCompressionTask (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 ∧
        ¬ OwnProcessDelivers (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1
            (exsData &m (Rew.bShift k0) τ).2.2) ∧
    ¬ ClayDerivesF satFormula σ_SAT ∧ ¬ ClayDerivesF satFormula (∼σ_SAT) := by
  refine ⟨onlyProjections_cnf, fun m n g ts h => new_imp_own_cnf g ts h, not_dischargedEnv_sat,
    fun p q => ?_, clay_eq_endF hCon, clay_ne_endF hCon⟩
  obtain ⟨Δ, m, k0, ψ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
  have hT := secondCompressionTask_exs m k0 τ hk
  exact ⟨Δ, m, k0, ψ, τ, d, hd, secondStep_necessary not_dischargedEnv_sat _ _ _, hT, ownProcess_no_last hT⟩

/-- 2-SAT escapes: its environment supplies majority (uniformly sound), DischargedEnv holds, any PA proof derives. -/
theorem twoSAT_side :
    UniformlySound twoLangS opMaj ∧ DischargedEnv sat2Formula ∧
      ∀ p : 𝗣𝗔.Proof twoSATTarget.sentence, ClayDerivesF sat2Formula twoSATTarget.sentence :=
  ⟨sound_new_two.1, dischargedEnv_2sat, twoSAT_derivesF⟩

/-- non-emptiness: on a single white-box n the goal is delivered (also in SAT's environment); ⊤ is derivable. -/
theorem nonempty_side (x k t : ℕ) (ht : t ≤ polyBound x k) :
    GoalDelivered satFormula (fun _ => x) (fun _ => k) (fun _ => t) ∧ ClayDerivesF satFormula ⊤ :=
  ⟨(be5ab56_checkF x k t ht).2, clayDerivesF_verum _⟩

end Chain


/-! ## DRAFT: delivery wired through the only interface (projection); no GoalDelivered disjunction. -/

section Interface

variable {n : ℕ}

/-- any connection g of a shortcut to SAT's environment, on candidates from T: either it hooks in (a polymorphism),
  then it hands back an input unchanged and the round changes nothing; or it does not hook in (own work). -/
theorem connection_dichotomy_cnf {m : ℕ} (g : (Fin m → Bool) → Bool) (T : Set (Fin n → Bool))
    (ts : Fin m → Fin n → Bool) (hts : ∀ i, ts i ∈ T) :
    (UniformlySound cnfLangS g ∧ applyRound g ts ∈ T ∧ roundStep cnfLangS T = T) ∨ ¬ UniformlySound cnfLangS g := by
  rcases delivery_dichotomy cnfLangS g with h | h
  · obtain ⟨i, hi⟩ := sound_round_proj_cnf g h ts
    exact Or.inl ⟨h, hi ▸ hts i, roundStep_cnf T⟩
  · exact Or.inr h

/-- the same goal at every round (from roundTask_same_cnf). -/
theorem same_goal_every_round (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) :
    RoundTaskOpen cnfLangS G S xa kb i ↔ RoundTaskOpen cnfLangS G S xa kb 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (roundTask_same_cnf G S xa kb i).trans ih

/-- interface steps: every delivery step is the single round loop (interface rounds = polymorphism rounds,
  counted own rounds = `again`), with no disjunction of sources. G, S: the delivery instance (not yet wired). -/
def ClayStepsI (Γ : LangS) (G S : Set (Fin n → Bool)) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ψ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          lastMeetAtS Γ G S (exsData a b τ).1 (exsData a b τ).2.1 (exsData a b τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ψ))⦄),
        StepOf (LK.Derivation.all s) p.derivation →
          lastMeetAtS Γ G S (allData a b).1 (allData a b).2.1 (allData a b).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          lastMeetAtS Γ G S (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerivesI (Γ : LangS) (G S : Set (Fin n → Bool)) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsI Γ G S q.val

/-- the SAT-side chain on the interface wiring. hG: the goal is not already among the starting candidates
  (the unwired delivery instance; with G ⊆ S every environment closes at round 0). -/
theorem sat_side_chain' (hCon : Entailment.Consistent 𝗣𝗔) (G S : Set (Fin n → Bool))
    (hG : (residual G S).Nonempty) :
    OnlyProjectionsS cnfLangS ∧
    (∀ (m : ℕ) (g : (Fin m → Bool) → Bool) (T : Set (Fin n → Bool)) (ts : Fin m → Fin n → Bool),
        (∀ i, ts i ∈ T) →
        (UniformlySound cnfLangS g ∧ applyRound g ts ∈ T ∧ roundStep cnfLangS T = T) ∨ ¬ UniformlySound cnfLangS g) ∧
    (∀ (p : 𝗣𝗔.Proof σ_SAT) (q : CutFreeForm p),
      ∃ (Δ : LK.Sequent ℒₒᵣ) (m : ℕ) (k0 : SyntacticTerm ℒₒᵣ) (ψ : Semiproposition ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
            ⇜ ![#0, &m, Rew.bShift k0]) ⋏ ψ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) q.val.derivation ∧
        (∀ i, RoundTaskOpen cnfLangS G S (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 i ↔
          RoundTaskOpen cnfLangS G S (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 0) ∧
        SecondCompressionTask (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 ∧
        ¬ lastMeetAtS cnfLangS G S (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1
            (exsData &m (Rew.bShift k0) τ).2.2) ∧
    ¬ ClayDerivesI cnfLangS G S σ_SAT ∧ ¬ ClayDerivesI cnfLangS G S (∼σ_SAT) := by
  refine ⟨onlyProjections_cnf, fun m g T ts hts => connection_dichotomy_cnf g T ts hts, fun p q => ?_, ?_, ?_⟩
  · obtain ⟨Δ, m, k0, ψ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
    have hT := secondCompressionTask_exs m k0 τ hk
    exact ⟨Δ, m, k0, ψ, τ, d, hd, same_goal_every_round G S _ _, hT, no_lastMeetAtS_cnf hG hT⟩
  · rintro ⟨p, q, hE, -, -⟩
    obtain ⟨Δ, m, k0, ψ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
    exact no_lastMeetAtS_cnf hG (secondCompressionTask_exs m k0 τ hk) (hE Δ &m (Rew.bShift k0) ψ τ d hd)
  · rintro ⟨p, q, -, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact no_lastMeetAtS_cnf hG (secondCompressionTask_target (w 0)) (hT Δ w x d hd)

/-- 2-SAT on the SAME interface clause: majority hooks in and closes the residual (sample instance). -/
theorem twoSAT_interface (k : ℕ) :
    UniformlySound twoLangS opMaj ∧
      lastMeetAtS twoLangS goalG candS (fun f => f 0) (fun _ => k) (fun f => stepU (fun f => f 0) (fun _ => k) f) :=
  ⟨sound_new_two.1, (two_vs_cnf_free k).1⟩

theorem clayDerivesI_verum (Γ : LangS) (G S : Set (Fin n → Bool)) : ClayDerivesI Γ G S ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_, ?_⟩
  · intro Δ a b ψ τ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ a b ψ s h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- non-emptiness on the interface clause: a single white-box n is delivered in SAT's environment. -/
theorem nonempty_interface (G S : Set (Fin n → Bool)) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    lastMeetAtS cnfLangS G S (fun _ => x) (fun _ => k) (fun _ => t) ∧ ClayDerivesI cnfLangS G S ⊤ :=
  ⟨lastMeetAtS_cnf_bounded G S x k t ht, clayDerivesI_verum _ _ _⟩

end Interface


/-! ## DRAFT: route invariance. The delivery condition depends only on the step data; every route
  (environment op or own bit rule) meets the same condition in SAT's environment. -/

section Route

variable {n : ℕ}

/-- a route's contribution counts at a free-n step only if it is sound on EVERY instance of every size. -/
def CertifiedFree {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) : Prop :=
  ∀ (n' : ℕ), ∀ R ∈ Γ, ∀ emb : Fin R.1 → Fin n', SoundOn g (CylSol R emb)

/-- certification at free n is exactly uniform soundness (both directions are theorems). -/
theorem certifiedFree_iff {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) :
    CertifiedFree Γ g ↔ UniformlySound Γ g := by
  constructor
  · intro h R hR ts hts
    have := h R.1 R hR id ts (fun i => by simpa [CylSol] using hts i)
    simpa [CylSol] using this
  · intro h n' R hR emb; exact env_sound_every_size h n' R hR emb

/-- one round along route g: the candidates grow by g's outputs only when g is certified at free n. -/
def routeStep {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) (T : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {t | t ∈ T ∨ (CertifiedFree Γ g ∧ ∃ ts : Fin m → Fin n → Bool, (∀ i, ts i ∈ T) ∧ t = applyRound g ts)}

def routeSet {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) (S : Set (Fin n → Bool)) : ℕ → Set (Fin n → Bool)
  | 0 => S
  | i + 1 => routeStep Γ g (routeSet Γ g S i)

/-- in SAT's environment EVERY route leaves the candidates unchanged: an environment op hands back an input
  (projection); an own rule is not certified at free n. -/
theorem routeStep_cnf {m : ℕ} (g : (Fin m → Bool) → Bool) (T : Set (Fin n → Bool)) : routeStep cnfLangS g T = T := by
  ext t
  constructor
  · rintro (h | ⟨hc, ts, hts, rfl⟩)
    · exact h
    · obtain ⟨i, hi⟩ := sound_round_proj_cnf g ((certifiedFree_iff _ _).1 hc) ts
      exact hi ▸ hts i
  · exact Or.inl

theorem routeSet_cnf {m : ℕ} (g : (Fin m → Bool) → Bool) (S : Set (Fin n → Bool)) (i : ℕ) :
    routeSet cnfLangS g S i = S := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [routeSet, ih, routeStep_cnf]

def RouteTaskOpen {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) (G S : Set (Fin n → Bool))
    (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) : Prop :=
  (residual G (routeSet Γ g S i)).Nonempty ∧ SecondCompressionTask xa kb

inductive MeetRoundR {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) (G S : Set (Fin n → Bool))
    (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundR Γ g G S xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundR Γ g G S xa kb t0 i W → meets xa kb W → RouteTaskOpen Γ g G S xa kb i →
      (∀ f, j f < stepU xa kb f) → MeetRoundR Γ g G S xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

/-- delivery along route g. -/
def DeliveredR {m : ℕ} (Γ : LangS) (g : (Fin m → Bool) → Bool) (G S : Set (Fin n → Bool))
    (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundR Γ g G S xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundR Γ g G S xa kb t0 (i + 1) W'

/-- the delivery condition as a function of the step data (xa, kb, t0) and the instance (G, S) only. -/
def GoalCond (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  lastMeetAtE (residual G S).Nonempty xa kb t0

/-- ROUTE INVARIANCE: in SAT's environment, for EVERY route g, DeliveredR ↔ GoalCond (same step data). -/
theorem route_invariance {m : ℕ} (g : (Fin m → Bool) → Bool) (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    DeliveredR cnfLangS g G S xa kb t0 ↔ GoalCond G S xa kb t0 := by
  have key : ∀ i, RouteTaskOpen cnfLangS g G S xa kb i ↔ TaskE (residual G S).Nonempty xa kb := fun i => by
    unfold RouteTaskOpen TaskE; rw [routeSet_cnf]
  have hM : ∀ i W, MeetRoundR cnfLangS g G S xa kb t0 i W ↔ MeetRoundE (residual G S).Nonempty xa kb t0 i W := by
    intro i W
    constructor
    · intro h
      induction h with
      | start => exact .start
      | again j _ hm hR hj ih => exact .again j ih hm ((key _).1 hR) hj
    · intro h
      induction h with
      | start => exact .start
      | again j _ hm hR hj ih => exact .again j ih hm ((key _).2 hR) hj
  unfold DeliveredR GoalCond lastMeetAtE
  simp only [hM]

/-- the own-work branch carries step 1's goal (theorem). -/
theorem own_branch_goal {m : ℕ} {g : (Fin m → Bool) → Bool} (_hown : ¬ UniformlySound cnfLangS g)
    (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    DeliveredR cnfLangS g G S xa kb t0 ↔ GoalCond G S xa kb t0 := route_invariance g G S xa kb t0

/-- the environment branch carries the same goal (theorem). -/
theorem env_branch_goal {m : ℕ} {g : (Fin m → Bool) → Bool} (_henv : UniformlySound cnfLangS g)
    (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    DeliveredR cnfLangS g G S xa kb t0 ↔ GoalCond G S xa kb t0 := route_invariance g G S xa kb t0

/-- GoalCond is not constant: closed when the goal is already produced, open (no last round) at free data. -/
theorem goalCond_not_constant (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets (fun f => f 0) (fun _ => k) t0) :
    GoalCond goalG goalG (fun f => f 0) (fun _ => k) t0 ∧ ¬ GoalCond goalG candS (fun f => f 0) (fun _ => k) t0 := by
  refine ⟨(lastMeetAtE_iff _ _ _ _).2 ⟨fun h => by obtain ⟨⟨t, h1, h2⟩, -⟩ := h; exact h2 h1, ht0⟩, ?_⟩
  exact no_lastMeetAtE ⟨⟨![false, false, false], rfl, not_mem_candS⟩, secondCompressionTask_of_propA k⟩

/-- 2-SAT: along majority the route MATTERS: it delivers where GoalCond does not (invariance is SAT-specific). -/
theorem twoSAT_route (k : ℕ) :
    DeliveredR twoLangS opMaj goalG candS (fun f => f 0) (fun _ => k) (fun f => stepU (fun f => f 0) (fun _ => k) f) ∧
      ¬ GoalCond goalG candS (fun f => f 0) (fun _ => k) (fun f => stepU (fun f => f 0) (fun _ => k) f) := by
  refine ⟨?_, (goalCond_not_constant k _ (fun _ => le_rfl)).2⟩
  have hc : CertifiedFree twoLangS opMaj := (certifiedFree_iff _ _).2 sound_new_two.1
  have hnew : ![false, false, false] ∈ routeSet twoLangS opMaj candS 1 := by
    refine Or.inr ⟨hc, ![![true, false, false], ![false, true, false], ![false, false, true]], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [routeSet, candS]
    · funext j; fin_cases j <;> rfl
  have h1 : ¬ RouteTaskOpen twoLangS opMaj goalG candS (fun f => f 0) (fun _ => k) 1 := by
    rintro ⟨⟨t, ht, hn⟩, -⟩
    simp only [goalG, Set.mem_singleton_iff] at ht
    subst ht; exact hn hnew
  have h0 : RouteTaskOpen twoLangS opMaj goalG candS (fun f => f 0) (fun _ => k) 0 :=
    ⟨⟨![false, false, false], rfl, not_mem_candS⟩, secondCompressionTask_of_propA k⟩
  refine ⟨1, _, .again (fun _ => 0) .start (fun _ => le_rfl) h0 (fun f => polyBound_pos _ _),
    fun f => Nat.sub_le _ _, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact h1 hR

/-- route-level steps: at every delivery step SOME route (any m, any bit rule) delivers. -/
def ClayStepsR (Γ : LangS) (G S : Set (Fin n → Bool)) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ψ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (m : ℕ) (g : (Fin m → Bool) → Bool),
            DeliveredR Γ g G S (exsData a b τ).1 (exsData a b τ).2.1 (exsData a b τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ψ))⦄),
        StepOf (LK.Derivation.all s) p.derivation →
          ∃ (m : ℕ) (g : (Fin m → Bool) → Bool),
            DeliveredR Γ g G S (allData a b).1 (allData a b).2.1 (allData a b).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (m : ℕ) (g : (Fin m → Bool) → Bool),
            DeliveredR Γ g G S (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerivesR (Γ : LangS) (G S : Set (Fin n → Bool)) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsR Γ G S q.val

/-- the SAT-side chain with the own-work branch closed by theorem (route invariance). hG: unwired instance. -/
theorem sat_side_chain'' (hCon : Entailment.Consistent 𝗣𝗔) (G S : Set (Fin n → Bool))
    (hG : (residual G S).Nonempty) :
    OnlyProjectionsS cnfLangS ∧
    (∀ (m : ℕ) (g : (Fin m → Bool) → Bool) (xa kb t0 : (ℕ → ℕ) → ℕ),
        DeliveredR cnfLangS g G S xa kb t0 ↔ GoalCond G S xa kb t0) ∧
    (∀ (p : 𝗣𝗔.Proof σ_SAT) (q : CutFreeForm p),
      ∃ (Δ : LK.Sequent ℒₒᵣ) (m : ℕ) (k0 : SyntacticTerm ℒₒᵣ) (ψ : Semiproposition ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
            ⇜ ![#0, &m, Rew.bShift k0]) ⋏ ψ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) q.val.derivation ∧
        SecondCompressionTask (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 ∧
        ∀ (m' : ℕ) (g : (Fin m' → Bool) → Bool),
          ¬ DeliveredR cnfLangS g G S (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1
            (exsData &m (Rew.bShift k0) τ).2.2) ∧
    ¬ ClayDerivesR cnfLangS G S σ_SAT ∧ ¬ ClayDerivesR cnfLangS G S (∼σ_SAT) := by
  have noRoute : ∀ {m' : ℕ} (g : (Fin m' → Bool) → Bool) {xa kb t0 : (ℕ → ℕ) → ℕ},
      SecondCompressionTask xa kb → ¬ DeliveredR cnfLangS g G S xa kb t0 :=
    fun g _ _ _ hT h => no_lastMeetAtE ⟨hG, hT⟩ ((route_invariance g G S _ _ _).1 h)
  refine ⟨onlyProjections_cnf, fun m g xa kb t0 => route_invariance g G S xa kb t0, fun p q => ?_, ?_, ?_⟩
  · obtain ⟨Δ, m, k0, ψ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
    have hT := secondCompressionTask_exs m k0 τ hk
    exact ⟨Δ, m, k0, ψ, τ, d, hd, hT, fun m' g => noRoute g hT⟩
  · rintro ⟨p, q, hE, -, -⟩
    obtain ⟨Δ, m, k0, ψ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
    obtain ⟨m', g, h⟩ := hE Δ &m (Rew.bShift k0) ψ τ d hd
    exact noRoute g (secondCompressionTask_exs m k0 τ hk) h
  · rintro ⟨p, q, -, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    obtain ⟨m', g, h⟩ := hT Δ w x d hd
    exact noRoute g (secondCompressionTask_target (w 0)) h

theorem clayDerivesR_verum (Γ : LangS) (G S : Set (Fin n → Bool)) : ClayDerivesR Γ G S ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_, ?_⟩
  · intro Δ a b ψ τ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ a b ψ s h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- non-emptiness: a single white-box n is delivered along any route in SAT's environment. -/
theorem nonempty_route {m : ℕ} (g : (Fin m → Bool) → Bool) (G S : Set (Fin n → Bool)) (x k t : ℕ)
    (ht : t ≤ polyBound x k) : DeliveredR cnfLangS g G S (fun _ => x) (fun _ => k) (fun _ => t) :=
  (route_invariance g G S _ _ _).2
    ((lastMeetAtE_iff _ _ _ _).2 ⟨fun h => not_secondCompressionTask_closed x k h.2, fun _ => ht⟩)

end Route


/-! ## DRAFT: wiring G and S. Instances, the local-consistency start, and what it gives. -/

section GS

/-- a constraint of an instance over n variables: a relation of Γ placed on variables emb. -/
structure Con (Γ : LangS) (n : ℕ) where
  R : Σ w : ℕ, (Fin w → Bool) → Bool
  mem : R ∈ Γ
  emb : Fin R.1 → Fin n

/-- G: the solution set of the instance. -/
def SolI {Γ : LangS} {n : ℕ} (I : List (Con Γ n)) : Set (Fin n → Bool) := {t | ∀ c ∈ I, c.R.2 (t ∘ c.emb) = true}

/-- the local-consistency family on FULL assignments: consistent with some constraint of the instance. -/
def LCfull {Γ : LangS} {n : ℕ} (I : List (Con Γ n)) : Set (Fin n → Bool) := {t | ∃ c ∈ I, c.R.2 (t ∘ c.emb) = true}

/-- every solution is locally consistent, so the local-consistency start (on full assignments) already contains G. -/
theorem sol_subset_lc {Γ : LangS} {n : ℕ} (I : List (Con Γ n)) (hI : I ≠ []) : SolI I ⊆ LCfull I := by
  intro t ht
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil I hI
  exact ⟨c, hc, ht c hc⟩

/-- hence with S := LCfull the residual is empty and the goal closes at round 0 in EVERY environment (also SAT's):
  hG cannot be a theorem for this S; the start must be over partial assignments (not built). -/
theorem lc_full_trivializes {n : ℕ} (I : List (Con cnfLangS n)) (hI : I ≠ []) (xa kb t0 : (ℕ → ℕ) → ℕ)
    (ht0 : meets xa kb t0) : GoalCond (SolI I) (LCfull I) xa kb t0 :=
  (lastMeetAtE_iff _ _ _ _).2 ⟨fun h => by obtain ⟨⟨t, h1, h2⟩, -⟩ := h; exact h2 (sol_subset_lc I hI h1), ht0⟩

/-- the 3-clause (x₀ ∨ x₁ ∨ x₂) placed in n ≥ 3 variables: an instance of SAT's language at every size. -/
def clauseInst (n : ℕ) (hn : 3 ≤ n) : Con cnfLangS n :=
  ⟨⟨3, clauseRel (fun _ => true)⟩, ⟨3, fun _ => true, rfl⟩, Fin.castLE hn⟩

theorem allTrue_sol (n : ℕ) (hn : 3 ≤ n) : (fun _ => true) ∈ SolI [clauseInst n hn] := by
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  simp [clauseInst, clauseRel]

/-- (1) with the empty start S := ∅ (no assignment is given before the work), hG is a THEOREM at every n ≥ 3. -/
theorem hG_empty_start (n : ℕ) (hn : 3 ≤ n) : (residual (SolI [clauseInst n hn]) (∅ : Set (Fin n → Bool))).Nonempty :=
  ⟨fun _ => true, allTrue_sol n hn, fun h => h⟩

/-- the SAT-side chain with G, S wired (G := solutions of the instance, S := ∅) and no hG premise. -/
theorem sat_side_chain_wired (hCon : Entailment.Consistent 𝗣𝗔) (n : ℕ) (hn : 3 ≤ n) :
    ¬ ClayDerivesR cnfLangS (SolI [clauseInst n hn]) ∅ σ_SAT ∧
      ¬ ClayDerivesR cnfLangS (SolI [clauseInst n hn]) ∅ (∼σ_SAT) :=
  let h := sat_side_chain'' hCon _ _ (hG_empty_start n hn)
  ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- but the empty start blocks 2-SAT too: no route produces anything from ∅ (no constant rule is certified in
  2-SAT's language), so (2) cannot use S := ∅. -/
theorem routeSet_two_empty {n m : ℕ} (g : (Fin m → Bool) → Bool) (i : ℕ) :
    routeSet twoLangS g (∅ : Set (Fin n → Bool)) i = ∅ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [routeSet, ih]
    ext t
    simp only [routeStep, Set.mem_empty_iff_false, false_or, iff_false]
    rintro ⟨hc, ts, hts, -⟩
    cases m with
    | succ m => exact hts 0
    | zero =>
      have hc' := (certifiedFree_iff _ _).1 hc
      have key : ∀ {w : ℕ} (u : Fin 0 → Fin w → Bool),
          applyRound g u = fun _ => g (fun i => i.elim0) := by
        intro w u; funext j; exact congrArg g (Subsingleton.elim _ _)
      have h1 := hc' ⟨2, clauseRel ![true, true]⟩ ⟨_, rfl⟩ (fun i => i.elim0) (fun i => i.elim0)
      have h2 := hc' ⟨2, clauseRel ![false, false]⟩ ⟨_, rfl⟩ (fun i => i.elim0) (fun i => i.elim0)
      rw [key] at h1 h2
      revert h1 h2
      generalize g (fun i => i.elim0) = b
      cases b <;> decide

/- (3) XOR (affine, x⊕y⊕z=b) is NOT covered by the local-consistency start: affine languages have unbounded
  width; local consistency does not settle them, they need Gaussian elimination (Mal'cev op x⊕y⊕z), which is a
  different start than S. Not modeled here. -/

end GS


/-! ## DRAFT: the free-n restriction as a theorem. The transition is RAW (no certification);
  "counted at free n" is the step's claim read at every assignment f (the ∀ f already in meets /
  SecondCompressionTask), and the equivalence with uniform soundness is proved. -/

section Free

/-- a concrete instance one constraint long, at a concrete size n': what a substitution of n produces. -/
abbrev InstC (Γ : LangS) := Σ n' : ℕ, Σ R : Γ, Fin R.1.1 → Fin n'

/-- the raw transition: g's outputs on candidates are added, with no validity condition. -/
def rawStep {m n : ℕ} (g : (Fin m → Bool) → Bool) (T : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {t | t ∈ T ∨ ∃ ts : Fin m → Fin n → Bool, (∀ i, ts i ∈ T) ∧ t = applyRound g ts}

def rawSet {m n : ℕ} (g : (Fin m → Bool) → Bool) (S : Set (Fin n → Bool)) : ℕ → Set (Fin n → Bool)
  | 0 => S
  | i + 1 => rawStep g (rawSet g S i)

/-- the step's contribution claim at the free assignment f: g keeps the solutions of the instance at f. -/
def FreeClaim {m : ℕ} {Γ : LangS} (g : (Fin m → Bool) → Bool) (inst : (ℕ → ℕ) → InstC Γ) (f : ℕ → ℕ) : Prop :=
  SoundOn g (CylSol (inst f).2.1.1 (inst f).2.2)

/-- free n: the substitutions reach every concrete instance (white-box n, every placement). -/
theorem exists_free_inst (Γ : LangS) (hΓ : Γ.Nonempty) : ∃ inst : (ℕ → ℕ) → InstC Γ, Function.Surjective inst := by
  obtain ⟨R, hR⟩ := hΓ
  haveI : Nonempty (InstC Γ) := ⟨⟨R.1, ⟨R, hR⟩, id⟩⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat (InstC Γ)
  exact ⟨fun f => s (f 0), fun y => by obtain ⟨a, rfl⟩ := hs y; exact ⟨fun _ => a, rfl⟩⟩

/-- THE THEOREM: a contribution whose claim holds at the free step (every assignment f) is exactly a uniformly
  sound rule, i.e. a polymorphism. -/
theorem freeStep_requires_certified {m : ℕ} {Γ : LangS} (g : (Fin m → Bool) → Bool) (inst : (ℕ → ℕ) → InstC Γ)
    (hs : Function.Surjective inst) : (∀ f, FreeClaim g inst f) ↔ UniformlySound Γ g := by
  constructor
  · intro h R hR ts hts
    obtain ⟨f, hf⟩ := hs ⟨R.1, ⟨R, hR⟩, id⟩
    have := h f
    unfold FreeClaim at this
    rw [hf] at this
    simpa [CylSol] using this ts (fun i => by simpa [CylSol] using hts i)
  · intro h f
    exact env_sound_every_size h _ _ (inst f).2.1.2 _

/-- under a sound rule SAT's raw transition changes nothing (projection hands back an input). -/
theorem rawStep_cnf {m n : ℕ} (g : (Fin m → Bool) → Bool) (hg : UniformlySound cnfLangS g)
    (T : Set (Fin n → Bool)) : rawStep g T = T := by
  ext t
  constructor
  · rintro (h | ⟨ts, hts, rfl⟩)
    · exact h
    · obtain ⟨i, hi⟩ := sound_round_proj_cnf g hg ts; exact hi ▸ hts i
  · exact Or.inl

theorem rawSet_cnf {m n : ℕ} (g : (Fin m → Bool) → Bool) (hg : UniformlySound cnfLangS g)
    (S : Set (Fin n → Bool)) (i : ℕ) : rawSet g S i = S := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [rawSet, ih, rawStep_cnf g hg]

inductive MeetRoundW {m n : ℕ} (g : (Fin m → Bool) → Bool) (G S : Set (Fin n → Bool))
    (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundW g G S xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundW g G S xa kb t0 i W → meets xa kb W →
      (residual G (rawSet g S i)).Nonempty ∧ SecondCompressionTask xa kb →
      (∀ f, j f < stepU xa kb f) → MeetRoundW g G S xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

/-- delivery at a free-n step: the contribution's claim holds at every assignment f of the step (the same ∀ f as
  meets), and the raw rounds reach a last round. No certification inside the transition. -/
def DeliveredW {m n : ℕ} {Γ : LangS} (g : (Fin m → Bool) → Bool) (inst : (ℕ → ℕ) → InstC Γ)
    (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  (∀ f, FreeClaim g inst f) ∧
    ∃ i W, MeetRoundW g G S xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundW g G S xa kb t0 (i + 1) W'

theorem meetRoundW_cnf_iff {m n : ℕ} (g : (Fin m → Bool) → Bool) (hg : UniformlySound cnfLangS g)
    (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) (i : ℕ) (W : (ℕ → ℕ) → ℕ) :
    MeetRoundW g G S xa kb t0 i W ↔ MeetRoundE (residual G S).Nonempty xa kb t0 i W := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | again j _ hm hR hj ih => exact .again j ih hm (by rw [rawSet_cnf g hg] at hR; exact hR) hj
  · intro h
    induction h with
    | start => exact .start
    | again j _ hm hR hj ih => exact .again j ih hm (by rw [rawSet_cnf g hg]; exact hR) hj

/-- ROUTE INVARIANCE on the raw step: in SAT's environment a route delivers at a free-n step iff its claim holds
  at every f (= it is sound, by freeStep_requires_certified) and the goal condition holds; the goal condition
  depends on the step data only. -/
theorem route_invariance_raw {m n : ℕ} (g : (Fin m → Bool) → Bool) (inst : (ℕ → ℕ) → InstC cnfLangS)
    (hs : Function.Surjective inst) (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    DeliveredW g inst G S xa kb t0 ↔ UniformlySound cnfLangS g ∧ GoalCond G S xa kb t0 := by
  rw [DeliveredW, freeStep_requires_certified g inst hs]
  constructor
  · rintro ⟨hg, rest⟩
    refine ⟨hg, ?_⟩
    unfold GoalCond lastMeetAtE
    simpa only [meetRoundW_cnf_iff g hg] using rest
  · rintro ⟨hg, rest⟩
    refine ⟨hg, ?_⟩
    unfold GoalCond lastMeetAtE at rest
    simpa only [meetRoundW_cnf_iff g hg] using rest

theorem no_route_raw {m n : ℕ} (g : (Fin m → Bool) → Bool) (inst : (ℕ → ℕ) → InstC cnfLangS)
    (hs : Function.Surjective inst) (G S : Set (Fin n → Bool)) (hG : (residual G S).Nonempty)
    {xa kb t0 : (ℕ → ℕ) → ℕ} (hT : SecondCompressionTask xa kb) : ¬ DeliveredW g inst G S xa kb t0 :=
  fun h => no_lastMeetAtE ⟨hG, hT⟩ ((route_invariance_raw g inst hs G S xa kb t0).1 h).2

def ClayStepsW (Γ : LangS) (inst : (ℕ → ℕ) → InstC Γ) {n : ℕ} (G S : Set (Fin n → Bool)) {φ : Sentence ℒₒᵣ}
    (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ψ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (m : ℕ) (g : (Fin m → Bool) → Bool),
            DeliveredW g inst G S (exsData a b τ).1 (exsData a b τ).2.1 (exsData a b τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ψ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ψ))⦄),
        StepOf (LK.Derivation.all s) p.derivation →
          ∃ (m : ℕ) (g : (Fin m → Bool) → Bool),
            DeliveredW g inst G S (allData a b).1 (allData a b).2.1 (allData a b).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (m : ℕ) (g : (Fin m → Bool) → Bool),
            DeliveredW g inst G S (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerivesW (Γ : LangS) (inst : (ℕ → ℕ) → InstC Γ) {n : ℕ} (G S : Set (Fin n → Bool))
    (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsW Γ inst G S q.val

/-- the SAT-side chain on the raw step (hG premise version). -/
theorem sat_side_chain_raw (hCon : Entailment.Consistent 𝗣𝗔) (inst : (ℕ → ℕ) → InstC cnfLangS)
    (hs : Function.Surjective inst) {n : ℕ} (G S : Set (Fin n → Bool)) (hG : (residual G S).Nonempty) :
    ¬ ClayDerivesW cnfLangS inst G S σ_SAT ∧ ¬ ClayDerivesW cnfLangS inst G S (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -, -⟩
    obtain ⟨Δ, m, k0, ψ, τ, hk, d, hd⟩ := descent_eq_dataK hCon q.val q.property.1
    obtain ⟨m', g, h⟩ := hE Δ &m (Rew.bShift k0) ψ τ d hd
    exact no_route_raw g inst hs G S hG (secondCompressionTask_exs m k0 τ hk) h
  · rintro ⟨p, q, -, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    obtain ⟨m', g, h⟩ := hT Δ w x d hd
    exact no_route_raw g inst hs G S hG (secondCompressionTask_target (w 0)) h

theorem cnf_nonempty : cnfLangS.Nonempty := ⟨⟨3, clauseRel (fun _ => true)⟩, 3, fun _ => true, rfl⟩

/-- the canonical free-n instance map (a surjection onto all concrete instances). -/
noncomputable def freeInst (Γ : LangS) (hΓ : Γ.Nonempty) : (ℕ → ℕ) → InstC Γ :=
  Classical.choose (exists_free_inst Γ hΓ)

theorem freeInst_surj (Γ : LangS) (hΓ : Γ.Nonempty) : Function.Surjective (freeInst Γ hΓ) :=
  Classical.choose_spec (exists_free_inst Γ hΓ)

/-- wired: G := solutions of x₀∨x₁∨x₂ at size n, S := ∅, free instance map canonical; no hG, no certification
  in any transition. -/
theorem sat_side_chain_raw_wired (hCon : Entailment.Consistent 𝗣𝗔) (n : ℕ) (hn : 3 ≤ n) :
    ¬ ClayDerivesW cnfLangS (freeInst _ cnf_nonempty) (SolI [clauseInst n hn]) ∅ σ_SAT ∧
      ¬ ClayDerivesW cnfLangS (freeInst _ cnf_nonempty) (SolI [clauseInst n hn]) ∅ (∼σ_SAT) :=
  sat_side_chain_raw hCon _ (freeInst_surj _ _) _ _ (hG_empty_start n hn)

/-- raw step on an unsound rule DOES produce new candidates in SAT's language (the raw step is not trivial):
  majority adds 000 from {100,010,001}; it is not counted at free n because its claim is not valid at every f. -/
theorem raw_not_trivial :
    (![false, false, false] : Fin 3 → Bool) ∈ rawSet opMaj candS 1 ∧ ¬ UniformlySound cnfLangS opMaj := by
  refine ⟨Or.inr ⟨![![true, false, false], ![false, true, false], ![false, false, true]], ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [rawSet, candS]
  · funext j; fin_cases j <;> rfl
  · intro h
    obtain ⟨i, hi⟩ := onlyProjections_cnf 3 opMaj h
    have a0 := congrFun hi ![false, true, true]
    have a1 := congrFun hi ![true, false, true]
    have a2 := congrFun hi ![true, true, false]
    fin_cases i
    · revert a0; decide
    · revert a1; decide
    · revert a2; decide

/-- 2-SAT on the raw step: majority's claim holds at every f, and it delivers the instance. -/
theorem twoSAT_route_raw (k : ℕ) (inst : (ℕ → ℕ) → InstC twoLangS) (hs : Function.Surjective inst) :
    DeliveredW opMaj inst goalG candS (fun f => f 0) (fun _ => k) (fun f => stepU (fun f => f 0) (fun _ => k) f) := by
  refine ⟨(freeStep_requires_certified _ inst hs).2 sound_new_two.1, ?_⟩
  have hnew : ![false, false, false] ∈ rawSet opMaj candS 1 := raw_not_trivial.1
  have h1 : ¬ ((residual goalG (rawSet opMaj candS 1)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k)) := by
    rintro ⟨⟨t, ht, hn⟩, -⟩
    simp only [goalG, Set.mem_singleton_iff] at ht
    subst ht; exact hn hnew
  have h0 : (residual goalG (rawSet opMaj candS 0)).Nonempty ∧ SecondCompressionTask (fun f => f 0) (fun _ => k) :=
    ⟨⟨![false, false, false], rfl, not_mem_candS⟩, secondCompressionTask_of_propA k⟩
  refine ⟨1, _, .again (fun _ => 0) .start (fun _ => le_rfl) h0 (fun f => polyBound_pos _ _),
    fun f => Nat.sub_le _ _, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact h1 hR

/-- the all-ones environment: the unary relation x = 1 (1-valid). -/
def onesLangS : LangS := {⟨1, fun t => t 0⟩}

/-- the constant-1 rule (arity 0). -/
def opOne : (Fin 0 → Bool) → Bool := fun _ => true

theorem sound_opOne : UniformlySound onesLangS opOne := by
  intro R hR ts _
  simp only [onesLangS, Set.mem_singleton_iff] at hR
  subst hR; rfl

/-- all-ones on the raw step from the EMPTY start: the constant-1 rule's claim holds at every f, and it produces
  the all-ones assignment in one round, so the step is delivered (the empty start does not block it). -/
theorem ones_route_raw (n k : ℕ) (inst : (ℕ → ℕ) → InstC onesLangS) (hs : Function.Surjective inst) :
    DeliveredW opOne inst ({fun _ => true} : Set (Fin n → Bool)) ∅ (fun f => f 0) (fun _ => k)
      (fun f => stepU (fun f => f 0) (fun _ => k) f) := by
  refine ⟨(freeStep_requires_certified _ inst hs).2 sound_opOne, ?_⟩
  have hnew : (fun _ => true : Fin n → Bool) ∈ rawSet opOne (∅ : Set (Fin n → Bool)) 1 :=
    Or.inr ⟨fun i => i.elim0, fun i => i.elim0, rfl⟩
  have h1 : ¬ ((residual ({fun _ => true} : Set (Fin n → Bool)) (rawSet opOne ∅ 1)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k)) := by
    rintro ⟨⟨t, ht, hn⟩, -⟩
    simp only [Set.mem_singleton_iff] at ht
    subst ht; exact hn hnew
  have h0 : (residual ({fun _ => true} : Set (Fin n → Bool)) (rawSet opOne ∅ 0)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k) :=
    ⟨⟨fun _ => true, rfl, fun h => h⟩, secondCompressionTask_of_propA k⟩
  refine ⟨1, _, .again (fun _ => 0) .start (fun _ => le_rfl) h0 (fun f => polyBound_pos _ _),
    fun f => Nat.sub_le _ _, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact h1 hR

theorem clayDerivesW_verum (Γ : LangS) (inst : (ℕ → ℕ) → InstC Γ) {n : ℕ} (G S : Set (Fin n → Bool)) :
    ClayDerivesW Γ inst G S ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_, ?_⟩
  · intro Δ a b ψ τ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ a b ψ s h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- non-emptiness: a single white-box n is delivered along a projection route. -/
theorem nonempty_route_raw {n : ℕ} (inst : (ℕ → ℕ) → InstC cnfLangS) (hs : Function.Surjective inst)
    (G S : Set (Fin n → Bool)) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    DeliveredW (fun t : Fin 1 → Bool => t 0) inst G S (fun _ => x) (fun _ => k) (fun _ => t) := by
  have hg : UniformlySound cnfLangS (fun t : Fin 1 → Bool => t 0) := fun R _ ts hts => by
    have : applyRound (fun t : Fin 1 → Bool => t 0) ts = ts 0 := rfl
    rw [this]; exact hts 0
  exact (route_invariance_raw _ inst hs G S _ _ _).2 ⟨hg,
    (lastMeetAtE_iff _ _ _ _).2 ⟨fun h => not_secondCompressionTask_closed x k h.2, fun _ => ht⟩⟩

/-- the LK side of freeness, from Foundation (unchanged): a derivation at free variables yields one for every
  substitution of them (LK.Derivation.rewrite). Recorded as the syntactic counterpart of the ∀ f reading. -/
example {Γ : LK.Sequent ℒₒᵣ} (d : ⊢ᴸᴷ¹ Γ) (f : ℕ → SyntacticTerm ℒₒᵣ) :
    Nonempty (⊢ᴸᴷ¹ Γ.map (Rew.rewrite f ▹ ·)) := ⟨d.rewrite f⟩

end Free


/-! ## DRAFT: the round claim as a formula with free n, and what the derivation alone yields
  (syntactic substitution only; no models, no completeness, no soundness). -/

section Claim
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Semiformula

/-- (1) arithmetization template: any partial-recursive 0/1 check χ of the round claim on an instance code y
  becomes an arithmetic formula with one free slot (same construction as onesFormula / sat2Formula). -/
noncomputable def claimFormula (χ : List.Vector ℕ 1 → ℕ) : ArithmeticSemisentence 1 :=
  (codeOfPartrec' (fun v => Part.some (χ v)) : ArithmeticSemisentence 2) /[‘1’, #0]

theorem claimFormula_spec (χ : List.Vector ℕ 1 → ℕ) (hχ : Nat.Partrec' (fun v => Part.some (χ v))) (y : ℕ) :
    (claimFormula χ).Evalb ![y] ↔ χ (List.Vector.ofFn ![y]) = 1 := by
  have hgraph : (claimFormula χ).Evalb ![y] ↔
      (codeOfPartrec' (fun v => Part.some (χ v)) : ArithmeticSemisentence 2).Evalb (1 :> ![y]) := by
    simp [claimFormula, Semiformula.eval_substs]
  refine hgraph.trans ?_
  rw [codeOfPartrec'_spec hχ]
  simp [eq_comm]

/-- (2a) syntactic, from the derivation: the σ_SAT delivery step (at the free &m) stays derivable under EVERY
  substitution e of its free variables (LK.Derivation.rewrite). Only hCon and the proof are used. -/
theorem delivery_step_every_substitution (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Γ : LK.Sequent ℒₒᵣ) (m : ℕ) (k0 : SyntacticTerm ℒₒᵣ) (ρ : Semiproposition ℒₒᵣ 1)
      (τ : SyntacticTerm ℒₒᵣ),
      ∃ d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
            ⇜ ![#0, &m, Rew.bShift k0]) ⋏ ρ)/[τ]⦄,
        StepOf (LK.Derivation.exs d) p.derivation ∧
        ∀ e : ℕ → SyntacticTerm ℒₒᵣ,
          Nonempty (⊢ᴸᴷ¹ (Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
            Semiproposition ℒₒᵣ 3) ⇜ ![#0, &m, Rew.bShift k0]) ⋏ ρ)/[τ]⦄).map (Rew.rewrite e ▹ ·)) := by
  obtain ⟨Γ, m, k0, ρ, τ, -, d, hd⟩ := descent_eq_dataK hCon p hp
  exact ⟨Γ, m, k0, ρ, τ, d, hd, fun e => ⟨d.rewrite e⟩⟩

/-- (2b) syntactic: a derived claim with free n (as ∀¹) gives a PA proof of the claim at every closed term
  (Foundation's `specialize`, LK only). -/
theorem claim_every_instance {φ : ArithmeticSemisentence 1} (h : 𝗣𝗔 ⊢ ∀¹ φ) (t : ClosedTerm ℒₒᵣ) :
    𝗣𝗔 ⊢ Semiformula.subst φ ![t] :=
  (FFL.FirstOrder.Theory.Proof.specialize φ t) ⨀ h

end Claim


/-! ## DRAFT part (3): Inv–Pol Galois connection for Boolean relations (both directions; Geiger /
  Bodnarchuk–Kaluzhnin–Kotov–Romov for the two-element domain). pp-definitions with equality. -/

section Galois

def eqRel2 : (Fin 2 → Bool) → Bool := fun u => u 0 == u 1

/-- the R-tuples, listed. -/
noncomputable def tupEquiv {w : ℕ} (R : (Fin w → Bool) → Bool) :
    Fin (Fintype.card {t : Fin w → Bool // R t = true}) ≃ {t : Fin w → Bool // R t = true} :=
  (Fintype.equivFin _).symm

noncomputable def vecEquiv (k : ℕ) : Fin (Fintype.card (Fin k → Bool)) ≃ (Fin k → Bool) :=
  (Fintype.equivFin _).symm

/-- the constraint atoms saying "the aux block (indexed by Bool^k) is a k-ary polymorphism of L". -/
noncomputable def polAtoms (L : Lang) (w k : ℕ) : List (Atom (w + Fintype.card (Fin k → Bool))) :=
  L.flatMap fun S =>
    ((Finset.univ.filter fun ts : Fin k → Fin S.1 → Bool => ∀ i, S.2 (ts i) = true).toList).map fun ts =>
      ⟨S.1, S.2, fun j => Fin.natAdd w ((vecEquiv k).symm (fun i => ts i j))⟩

/-- equality atoms tying free variable j to the aux variable of column j. -/
noncomputable def eqAtoms {w : ℕ} (k : ℕ) (c : Fin w → Fin k → Bool) : List (Atom (w + Fintype.card (Fin k → Bool))) :=
  (List.finRange w).map fun j => ⟨2, eqRel2, ![Fin.castAdd _ j, Fin.natAdd w ((vecEquiv k).symm (c j))]⟩

lemma polAtoms_iff (L : Lang) (w k : ℕ) (t : Fin w → Bool) (aux : Fin (Fintype.card (Fin k → Bool)) → Bool) :
    (∀ A ∈ polAtoms L w k, A.rel (fun j => Fin.append t aux (A.scope j)) = true) ↔
      ClosedL L (fun v : Fin k → Bool => aux ((vecEquiv k).symm v)) := by
  constructor
  · intro h S hS ts hts
    have := h ⟨S.1, S.2, fun j => Fin.natAdd w ((vecEquiv k).symm (fun i => ts i j))⟩
      (List.mem_flatMap.2 ⟨S, hS, List.mem_map.2 ⟨ts, by simpa using hts, rfl⟩⟩)
    simpa [Fin.append_right] using this
  · intro h A hA
    obtain ⟨S, hS, hA⟩ := List.mem_flatMap.1 hA
    obtain ⟨ts, hts, rfl⟩ := List.mem_map.1 hA
    have := h S hS ts (by simpa using hts)
    simpa [Fin.append_right] using this

lemma eqAtoms_iff {w k : ℕ} (c : Fin w → Fin k → Bool) (t : Fin w → Bool)
    (aux : Fin (Fintype.card (Fin k → Bool)) → Bool) :
    (∀ A ∈ eqAtoms k c, A.rel (fun j => Fin.append t aux (A.scope j)) = true) ↔
      ∀ j, t j = aux ((vecEquiv k).symm (c j)) := by
  constructor
  · intro h j
    have := h _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
    simpa [eqRel2, Fin.append_left, Fin.append_right] using this
  · intro h A hA
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
    simp [eqRel2, Fin.append_left, Fin.append_right, h j]

/-- HARD DIRECTION (Inv Pol ⊆ ⟨Γ, =⟩): if every polymorphism of L preserves R, R is pp-definable from L with
  equality. Only the |R|-ary polymorphisms are used. -/
theorem pp_of_pol {w : ℕ} (L : Lang) (R : (Fin w → Bool) → Bool)
    (h : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedL L f → Closed R f) :
    PPDefinable (⟨2, eqRel2⟩ :: L) R := by
  classical
  set k := Fintype.card {t : Fin w → Bool // R t = true}
  let r : Fin k → Fin w → Bool := fun i => (tupEquiv R i).1
  let c : Fin w → Fin k → Bool := fun j i => r i j
  refine ⟨Fintype.card (Fin k → Bool), eqAtoms k c ++ polAtoms L w k, ?_, ?_⟩
  · intro A hA
    rcases List.mem_append.1 hA with hA | hA
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA; exact List.mem_cons_self
    · obtain ⟨S, hS, hA⟩ := List.mem_flatMap.1 hA
      obtain ⟨ts, -, rfl⟩ := List.mem_map.1 hA
      exact List.mem_cons_of_mem _ hS
  · intro t
    unfold ppRel
    simp only [List.mem_append, or_imp, forall_and]
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := (tupEquiv R).surjective ⟨t, ht⟩
      refine ⟨fun x => (vecEquiv k x) i, (eqAtoms_iff c t _).2 (fun j => ?_), (polAtoms_iff L w k t _).2 ?_⟩
      · simp [c, r, hi]
      · intro S _ ts hts
        simpa using hts i
    · rintro ⟨aux, he, hp⟩
      have hpol := (polAtoms_iff L w k t aux).1 hp
      have hR := h k _ hpol r (fun i => (tupEquiv R i).2)
      have ht : (fun j => aux ((vecEquiv k).symm (fun i => r i j))) = t :=
        funext fun j => ((eqAtoms_iff c t aux).1 he j).symm
      rw [ht] at hR; exact hR

/-- equality is preserved by every operation, so adding it changes no polymorphism. -/
theorem closed_eqRel2 {m : ℕ} (f : (Fin m → Bool) → Bool) : Closed eqRel2 f := by
  intro ts hts
  have : ∀ i, ts i 0 = ts i 1 := fun i => by simpa [eqRel2] using hts i
  simp [eqRel2, this]

/-- THE GALOIS CONNECTION (Boolean domain): R ∈ ⟨L, =⟩ ⟺ every polymorphism of L preserves R. -/
theorem galois_inv_pol {w : ℕ} (L : Lang) (R : (Fin w → Bool) → Bool) :
    PPDefinable (⟨2, eqRel2⟩ :: L) R ↔ ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedL L f → Closed R f := by
  constructor
  · intro hR m f hf
    refine closed_of_pp _ f ?_ R hR
    intro S hS
    rcases List.mem_cons.1 hS with rfl | hS
    · exact closed_eqRel2 f
    · exact hf S hS
  · exact pp_of_pol L R

end Galois


/-! ## DRAFT part (1): syntactic access. At the delivery step of a cut-free derivation of σ_SAT the
  principal formula is an instance of the end formula's own matrix, built only from the rule components
  (polyBoundGraph, acceptsWithinFormula) and the environment component (satFormula). -/

section Access

/-- the matrix as a function of its three components (rules: P, A; environment: S). -/
noncomputable def accessMatrix (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1) :
    ArithmeticSemisentence 4 :=
  P /[#0, #1, #2] ⋏ ((A /[#3, #1, #0]) 🡘 (S /[#1]))

theorem σ_SAT_matrix_access : σ_SAT_matrix = accessMatrix polyBoundGraph acceptsWithinFormula satFormula := rfl

/-- the step formula built from the components and the step's terms only. -/
noncomputable def accessForm (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1)
    (w : Fin 3 → SyntacticTerm ℒₒᵣ) (τ : SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ :=
  (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ accessMatrix P A S : Semiproposition ℒₒᵣ 1)/[τ]

def StopEqA (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ), w 0 = &m ∧ m ∉ (w 1).freeVariables ∧
    ψ = (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ σ_SAT_matrix : Semiproposition ℒₒᵣ 1)

theorem ancEqA_moves :
    (∀ θ, AncEqK θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncEqK θ → AncEqK (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEqK (∃¹ ψ) → StopEqA ψ ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncEqK (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEqK (∀¹ ψ) → False ∨ AncEqK (Rewriting.free ψ)) := by
  obtain ⟨h1, h2, -, h4⟩ := ancEqK_moves
  refine ⟨h1, h2, ?_, h4⟩
  rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, ⟨m, hm, hk⟩, h⟩)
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
    exact ⟨w, m, hm, hk, rfl⟩

/-- ACCESS THEOREM (= end): every cut-free proof of σ_SAT has a delivery step whose principal formula is
  accessForm polyBoundGraph acceptsWithinFormula satFormula w τ: rule components + environment component, and
  the step's terms. Nothing else enters the step's formula. -/
theorem deliveryStep_access (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
      m ∉ (w 1).freeVariables ∧ ∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
        StepOf (LK.Derivation.exs d) p.derivation := by
  classical
  obtain ⟨hq, hsh, hex, hal⟩ := ancEqA_moves
  rcases family_or_drop AncEqK StopEqA (fun _ => False) hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, ⟨w, m, h0, hk, rfl⟩, hs⟩ | ⟨Δ, ψ, s, hF, hs⟩ | ⟨e⟩
  · exact ⟨Δ, w, m, t, h0, hk, s, hs⟩
  · exact hF.elim
  · exact (not_drop_family hCon p AncEqK (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim

/-- ACCESS (≠ end): the step negating the target is built from the same three components. -/
theorem negTarget_access (w : Fin 2 → SyntacticTerm ℒₒᵣ) :
    negTargetBody w = (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹
      (∼(∃¹ accessMatrix polyBoundGraph acceptsWithinFormula satFormula) : ArithmeticSemisentence 3) :
        Semiproposition ℒₒᵣ 1) := rfl

/-- the environment component is the SAT predicate of the clause language (formula spec, unchanged). -/
theorem env_component (x : ℕ) : SatNat x ↔ SATΓ cnfLangS x := satNat_iff_SATΓ x

end Access

/-! ## DRAFT part (2): the rule part supplies no relation on the instance's bits and no closure;
  its only content at the step is the count (meets / stepU) and the no-last-round loop. -/

section Rules

variable {n : ℕ}

/-- candidates forced by the accessible relations: t is forced from T if every relation pp-definable from the
  accessible components (with equality) that holds on all of T holds on t. -/
def relClosure (L : Lang) (T : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {t | ∀ R : (Fin n → Bool) → Bool, PPDefinable (⟨2, eqRel2⟩ :: L) R → (∀ s ∈ T, R s = true) → R t = true}

/-- (2) the rule components add no relation on the instance's bits: accessible = environment's (L ++ []). The rule
  loop alone: an open task has no last round; with no task the step closes iff it meets the clock. -/
theorem rules_supply_no_compression (L : Lang) (T : Set (Fin n → Bool)) :
    relClosure (L ++ []) T = relClosure L T ∧
    (∀ (E : Prop) (xa kb t0 : (ℕ → ℕ) → ℕ), TaskE E xa kb → ¬ lastMeetAtE E xa kb t0) ∧
    (∀ (E : Prop) (xa kb t0 : (ℕ → ℕ) → ℕ), lastMeetAtE E xa kb t0 ↔ ¬ TaskE E xa kb ∧ meets xa kb t0) :=
  ⟨by rw [List.append_nil], fun _ _ _ _ h => no_lastMeetAtE h, lastMeetAtE_iff⟩

end Rules

/-! ## DRAFT: gluing. Delivery = closing the goal with what the step can access (relations); by the
  Galois connection this EQUALS route-based delivery along polymorphisms (a theorem, not a definition). -/

section Glue

variable {n : ℕ}

def polClosure (L : Lang) (T : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {t | ∃ (m : ℕ) (f : (Fin m → Bool) → Bool) (ts : Fin m → Fin n → Bool),
    ClosedL L f ∧ (∀ i, ts i ∈ T) ∧ t = applyRound f ts}

theorem closedL_cons_eq {m : ℕ} (L : Lang) (f : (Fin m → Bool) → Bool) :
    ClosedL (⟨2, eqRel2⟩ :: L) f ↔ ClosedL L f := by
  constructor
  · intro h S hS; exact h S (List.mem_cons_of_mem _ hS)
  · intro h S hS
    rcases List.mem_cons.1 hS with rfl | hS
    · exact closed_eqRel2 f
    · exact h S hS

theorem closedL_proj {m : ℕ} (L : Lang) (i : Fin m) : ClosedL L (fun v : Fin m → Bool => v i) :=
  fun _ _ ts hts => hts i

theorem polClosure_sub_rel (L : Lang) (T : Set (Fin n → Bool)) : polClosure L T ⊆ relClosure L T := by
  rintro t ⟨m, f, ts, hf, hts, rfl⟩ R hR hT
  exact closed_of_pp _ f ((closedL_cons_eq L f).2 hf) R hR ts (fun i => hT _ (hts i))

theorem rel_sub_polClosure (L : Lang) (T : Set (Fin n → Bool)) : relClosure L T ⊆ polClosure L T := by
  classical
  intro t ht
  haveI : Fintype T := Fintype.ofFinite _
  let k := Fintype.card T
  let e : Fin k ≃ T := (Fintype.equivFin T).symm
  let r : Fin k → Fin n → Bool := fun i => (e i).1
  let Rs : (Fin n → Bool) → Bool := fun u => decide (∃ f : (Fin k → Bool) → Bool, ClosedL L f ∧ u = applyRound f r)
  have hpp : PPDefinable (⟨2, eqRel2⟩ :: L) Rs := by
    apply pp_of_pol
    intro m g hg us hus
    have hus' : ∀ i, ∃ f : (Fin k → Bool) → Bool, ClosedL L f ∧ us i = applyRound f r :=
      fun i => by simpa [Rs] using hus i
    choose fs hfs hus2 using hus'
    simp only [Rs, decide_eq_true_eq]
    refine ⟨fun v => g (fun i => fs i v), ?_, ?_⟩
    · intro S hS vs hvs
      exact hg S hS (fun i j => fs i (fun l => vs l j)) (fun i => hfs i S hS vs hvs)
    · funext j
      simp only [applyRound]
      congr 1; funext i
      rw [hus2 i]; rfl
  have hT : ∀ s ∈ T, Rs s = true := by
    intro s hs
    simp only [Rs, decide_eq_true_eq]
    refine ⟨fun v => v (e.symm ⟨s, hs⟩), closedL_proj L _, ?_⟩
    funext j; simp [applyRound, r]
  have := ht Rs hpp hT
  simp only [Rs, decide_eq_true_eq] at this
  obtain ⟨f, hf, rfl⟩ := this
  exact ⟨k, f, r, hf, fun i => (e i).2, rfl⟩

/-- GLUE THEOREM: closing with the accessible relations = closing along polymorphisms (Galois). -/
theorem relClosure_eq_polClosure (L : Lang) (T : Set (Fin n → Bool)) : relClosure L T = polClosure L T :=
  Set.Subset.antisymm (rel_sub_polClosure L T) (polClosure_sub_rel L T)

/-- in SAT's environment the polymorphism closure hands back T (projections only). -/
theorem polClosure_threeSAT (T : Set (Fin n → Bool)) : polClosure threeSATLang T = T := by
  ext t
  constructor
  · rintro ⟨m, f, ts, hf, hts, rfl⟩
    obtain ⟨i, hi⟩ := pol_threeSAT_proj f hf
    have : applyRound f ts = ts i := by funext j; simp [applyRound, hi]
    rw [this]; exact hts i
  · intro ht
    exact ⟨1, fun v => v 0, fun _ => t, closedL_proj _ 0, fun _ => ht, rfl⟩

theorem relClosure_threeSAT (T : Set (Fin n → Bool)) : relClosure threeSATLang T = T := by
  rw [relClosure_eq_polClosure, polClosure_threeSAT]

def relSet (L : Lang) (S : Set (Fin n → Bool)) : ℕ → Set (Fin n → Bool)
  | 0 => S
  | i + 1 => relClosure L (relSet L S i)

def polSet (L : Lang) (S : Set (Fin n → Bool)) : ℕ → Set (Fin n → Bool)
  | 0 => S
  | i + 1 => polClosure L (polSet L S i)

theorem relSet_eq_polSet (L : Lang) (S : Set (Fin n → Bool)) (i : ℕ) : relSet L S i = polSet L S i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [relSet, polSet, ih, relClosure_eq_polClosure]

theorem relSet_threeSAT (S : Set (Fin n → Bool)) (i : ℕ) : relSet threeSATLang S i = S := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [relSet, ih, relClosure_threeSAT]

/-- rounds where the step closes its goal using what it can access (relations), with no operation named. -/
inductive MeetRoundA (L : Lang) (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundA L G S xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundA L G S xa kb t0 i W → meets xa kb W →
      (residual G (relSet L S i)).Nonempty ∧ SecondCompressionTask xa kb →
      (∀ f, j f < stepU xa kb f) → MeetRoundA L G S xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def DeliveredA (L : Lang) (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundA L G S xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundA L G S xa kb t0 (i + 1) W'

/-- the same rounds along polymorphism routes. -/
inductive MeetRoundPol (L : Lang) (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundPol L G S xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundPol L G S xa kb t0 i W → meets xa kb W →
      (residual G (polSet L S i)).Nonempty ∧ SecondCompressionTask xa kb →
      (∀ f, j f < stepU xa kb f) → MeetRoundPol L G S xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def DeliveredPol (L : Lang) (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundPol L G S xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundPol L G S xa kb t0 (i + 1) W'

/-- DERIVED: access-based delivery equals route-based delivery, in EVERY environment L. -/
theorem deliveredA_iff_route (L : Lang) (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    DeliveredA L G S xa kb t0 ↔ DeliveredPol L G S xa kb t0 := by
  have hM : ∀ i W, MeetRoundA L G S xa kb t0 i W ↔ MeetRoundPol L G S xa kb t0 i W := by
    intro i W
    constructor
    · intro h
      induction h with
      | start => exact .start
      | again j _ hm hR hj ih => exact .again j ih hm (by rw [← relSet_eq_polSet]; exact hR) hj
    · intro h
      induction h with
      | start => exact .start
      | again j _ hm hR hj ih => exact .again j ih hm (by rw [relSet_eq_polSet]; exact hR) hj
  unfold DeliveredA DeliveredPol
  simp only [hM]

/-- route invariance for access-based delivery in SAT's environment: only the goal condition matters. -/
theorem route_invariance_access (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    DeliveredA threeSATLang G S xa kb t0 ↔ GoalCond G S xa kb t0 := by
  have hM : ∀ i W, MeetRoundA threeSATLang G S xa kb t0 i W ↔ MeetRoundE (residual G S).Nonempty xa kb t0 i W := by
    intro i W
    constructor
    · intro h
      induction h with
      | start => exact .start
      | again j _ hm hR hj ih => exact .again j ih hm (by rw [relSet_threeSAT] at hR; exact hR) hj
    · intro h
      induction h with
      | start => exact .start
      | again j _ hm hR hj ih => exact .again j ih hm (by rw [relSet_threeSAT]; exact hR) hj
  unfold DeliveredA GoalCond lastMeetAtE
  simp only [hM]

def ClayStepsA (L : Lang) (G S : Set (Fin n → Bool)) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          DeliveredA L G S (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1
            (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          DeliveredA L G S (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerivesA (L : Lang) (G S : Set (Fin n → Bool)) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsA L G S q.val

theorem no_access_delivery (G S : Set (Fin n → Bool)) (hG : (residual G S).Nonempty)
    {xa kb t0 : (ℕ → ℕ) → ℕ} (hT : SecondCompressionTask xa kb) : ¬ DeliveredA threeSATLang G S xa kb t0 :=
  fun h => no_lastMeetAtE ⟨hG, hT⟩ ((route_invariance_access G S xa kb t0).1 h)

/-- the SAT-side chain on access-based delivery, wired (G := solutions of x₀∨x₁∨x₂, S := ∅), no hG premise, no
  route g and no per-substitution item in any definition. -/
theorem sat_side_chain_access_wired (hCon : Entailment.Consistent 𝗣𝗔) (n : ℕ) (hn : 3 ≤ n) :
    ¬ ClayDerivesA threeSATLang (SolI [clauseInst n hn]) ∅ σ_SAT ∧
      ¬ ClayDerivesA threeSATLang (SolI [clauseInst n hn]) ∅ (∼σ_SAT) := by
  have hG := hG_empty_start n hn
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact no_access_delivery _ _ hG (secondCompressionTask_exs m (w 1) τ hk) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact no_access_delivery _ _ hG (secondCompressionTask_target (w 0)) (hT Δ w x d hd)

end Glue


/-! ## DRAFT: non-triviality of access-based delivery. -/

section NonTriv

theorem twoSAT_access (k : ℕ) :
    DeliveredA twoSATLang goalG candS (fun f => f 0) (fun _ => k) (fun f => stepU (fun f => f 0) (fun _ => k) f) := by
  have hnew : ![false, false, false] ∈ relSet twoSATLang candS 1 := by
    show _ ∈ relClosure twoSATLang candS
    apply polClosure_sub_rel
    refine ⟨3, opMaj, ![![true, false, false], ![false, true, false], ![false, false, true]],
      twoSAT_closedL_maj, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [candS]
    · funext j; fin_cases j <;> rfl
  have h1 : ¬ ((residual goalG (relSet twoSATLang candS 1)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k)) := by
    rintro ⟨⟨t, ht, hn⟩, -⟩
    simp only [goalG, Set.mem_singleton_iff] at ht
    subst ht; exact hn hnew
  have h0 : (residual goalG (relSet twoSATLang candS 0)).Nonempty ∧ SecondCompressionTask (fun f => f 0) (fun _ => k) :=
    ⟨⟨![false, false, false], rfl, not_mem_candS⟩, secondCompressionTask_of_propA k⟩
  refine ⟨1, _, .again (fun _ => 0) .start (fun _ => le_rfl) h0 (fun f => polyBound_pos _ _),
    fun f => Nat.sub_le _ _, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact h1 hR

/-- the all-ones environment as a language: x = 1. -/
def onesLang : Lang := [⟨1, fun t => t 0⟩]

theorem ones_access (n k : ℕ) :
    DeliveredA onesLang ({fun _ => true} : Set (Fin n → Bool)) ∅ (fun f => f 0) (fun _ => k)
      (fun f => stepU (fun f => f 0) (fun _ => k) f) := by
  have hc : ClosedL onesLang opOne := by
    intro S hS ts _
    simp only [onesLang, List.mem_singleton] at hS
    subst hS; rfl
  have hnew : (fun _ => true : Fin n → Bool) ∈ relSet onesLang (∅ : Set (Fin n → Bool)) 1 := by
    show _ ∈ relClosure onesLang ∅
    exact polClosure_sub_rel _ _ ⟨0, opOne, fun i => i.elim0, hc, fun i => i.elim0, rfl⟩
  have h1 : ¬ ((residual ({fun _ => true} : Set (Fin n → Bool)) (relSet onesLang ∅ 1)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k)) := by
    rintro ⟨⟨t, ht, hn⟩, -⟩
    simp only [Set.mem_singleton_iff] at ht
    subst ht; exact hn hnew
  have h0 : (residual ({fun _ => true} : Set (Fin n → Bool)) (relSet onesLang ∅ 0)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k) :=
    ⟨⟨fun _ => true, rfl, fun h => h⟩, secondCompressionTask_of_propA k⟩
  refine ⟨1, _, .again (fun _ => 0) .start (fun _ => le_rfl) h0 (fun f => polyBound_pos _ _),
    fun f => Nat.sub_le _ _, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact h1 hR

/-- non-emptiness: a single white-box n is delivered in SAT's environment by access-based delivery. -/
theorem nonempty_access {n : ℕ} (G S : Set (Fin n → Bool)) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    DeliveredA threeSATLang G S (fun _ => x) (fun _ => k) (fun _ => t) :=
  (route_invariance_access G S _ _ _).2
    ((lastMeetAtE_iff _ _ _ _).2 ⟨fun h => not_secondCompressionTask_closed x k h.2, fun _ => ht⟩)

theorem clayDerivesA_verum (L : Lang) {n : ℕ} (G S : Set (Fin n → Bool)) : ClayDerivesA L G S ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- the access closure from ∅ is empty in SAT's environment (no constant is forced), and nonempty for all-ones. -/
theorem access_empty_start {n : ℕ} : relClosure threeSATLang (∅ : Set (Fin n → Bool)) = ∅ :=
  relClosure_threeSAT ∅

end NonTriv


/-! ## DRAFT part (A): the environment's relational language is read off satFormula by its evaluation
  (formula spec only; no provable→true transfer). -/

section EnvA

/-- satFormula's predicate IS satisfiability of the decoded instance as a CSP over the clause language. -/
theorem satFormula_csp (x : ℕ) : satFormula.Evalb ![x] ↔ SATΓ cnfLangS x := satTarget.spec x

/-- a CSP presentation of satFormula: any clause language Γ whose CSP is satFormula's predicate. -/
def PresentsSat (Γ : LangS) : Prop := ∀ x, satFormula.Evalb ![x] ↔ SATΓ Γ x

theorem presentsSat_cnf : PresentsSat cnfLangS := satFormula_csp

/-- EVERY presentation of satFormula contains all 3-clause relations (derived from the formula, not chosen). -/
theorem threeSAT_sub_of_presents {Γ : LangS} (h : PresentsSat Γ) : ofLang threeSATLang ⊆ Γ := by
  have h' : ∀ x, SATΓ cnfLangS x ↔ SATΓ Γ x := fun x => (satTarget.spec x).symm.trans (h x)
  intro R hR
  simp only [ofLang, threeSATLang, Set.mem_ofPred_eq, List.mem_map] at hR
  obtain ⟨i, -, rfl⟩ := hR
  exact clause3_mem h' _

/-- and so its polymorphisms are projections only. -/
theorem presents_onlyProjections {Γ : LangS} (h : PresentsSat Γ) : OnlyProjectionsS Γ := envOf_sat_only Γ h

end EnvA


/-! ## DRAFT part (B): admissible delivery operators and the upper bound. Quantified over delivery
  operators D (functions of the accessible language and the candidates), never over machines. -/

section Admissible

/-- pp-definable from a (set) language Γ with equality. -/
def PPDefS {w : ℕ} (Γ : LangS) (R : (Fin w → Bool) → Bool) : Prop :=
  ∃ (a : ℕ) (atoms : List (Atom (w + a))),
    (∀ A ∈ atoms, (⟨A.w, A.rel⟩ : Σ v : ℕ, (Fin v → Bool) → Bool) ∈ insert ⟨2, eqRel2⟩ Γ) ∧
      ∀ t, R t = true ↔ ppRel atoms t

theorem closedS_insert_eq {m : ℕ} {Γ : LangS} {f : (Fin m → Bool) → Bool} (h : ClosedS Γ f) :
    ClosedS (insert ⟨2, eqRel2⟩ Γ) f := by
  intro R hR
  rcases hR with rfl | hR
  · exact closed_eqRel2 f
  · exact h R hR

theorem closed_of_ppS {w m : ℕ} {Γ : LangS} {f : (Fin m → Bool) → Bool} (hf : ClosedS Γ f)
    {R : (Fin w → Bool) → Bool} (hR : PPDefS Γ R) : Closed R f := by
  obtain ⟨a, atoms, hmem, hiff⟩ := hR
  intro ts hts
  exact (hiff _).2 (pp_closed atoms f (fun A hA => closedS_insert_eq hf _ (hmem A hA)) ts
    (fun i => (hiff (ts i)).1 (hts i)))

/-- a member relation is pp-definable (one atom). -/
theorem ppDefS_mem {Γ : LangS} {R : Σ w : ℕ, (Fin w → Bool) → Bool} (hR : R ∈ Γ) : PPDefS Γ R.2 := by
  refine ⟨0, [⟨R.1, R.2, Fin.castAdd 0⟩], ?_, fun t => ?_⟩
  · intro A hA
    simp only [List.mem_singleton] at hA
    subst hA; exact Set.mem_insert_of_mem _ hR
  · simp only [ppRel, List.mem_singleton, forall_eq]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      have e : (fun j => Fin.append t (Fin.elim0 : Fin 0 → Bool) (Fin.castAdd 0 j)) = t :=
        funext fun j => Fin.append_left t _ j
      rw [e]; exact h
    · rintro ⟨aux, h⟩
      have e : (fun j => Fin.append t aux (Fin.castAdd 0 j)) = t := funext fun j => Fin.append_left t _ j
      rw [e] at h; exact h

/-- pp-definitions from the 3-clauses lift to any language containing them. -/
theorem ppDefS_of_threeSAT {w : ℕ} {Γ : LangS} (hΓ : ofLang threeSATLang ⊆ Γ) {R : (Fin w → Bool) → Bool}
    (hR : PPDefinable (⟨2, eqRel2⟩ :: threeSATLang) R) : PPDefS Γ R := by
  obtain ⟨a, atoms, hmem, hiff⟩ := hR
  refine ⟨a, atoms, fun A hA => ?_, hiff⟩
  rcases List.mem_cons.1 (hmem A hA) with h | h
  · rw [h]; exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (hΓ h)

/-- a delivery operator: from the accessible language and the current candidates, the candidates it delivers. -/
abbrev DOp := (Γ : LangS) → (n : ℕ) → Set (Fin n → Bool) → Set (Fin n → Bool)

/-- (i) D depends on the language only through its accessible relations (its pp-closure). -/
def DInvariant (D : DOp) : Prop :=
  ∀ Γ Γ' : LangS, (∀ (w : ℕ) (R : (Fin w → Bool) → Bool), PPDefS Γ R ↔ PPDefS Γ' R) → D Γ = D Γ'

/-- (ii) D is correct: for every instance over the accessible language (its solution set is a pp-definable
  relation, auxiliary variables allowed), if the candidates are solutions, so is everything D delivers. This is
  the target's own requirement that the reading agree with the predicate. -/
def DCorrect (D : DOp) : Prop :=
  ∀ (Γ : LangS) (n : ℕ) (T : Set (Fin n → Bool)) (R : (Fin n → Bool) → Bool),
    PPDefS Γ R → (∀ s ∈ T, R s = true) → ∀ t ∈ D Γ n T, R t = true

def Admissible (D : DOp) : Prop := DInvariant D ∧ DCorrect D

def relClosureS (Γ : LangS) {n : ℕ} (T : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {t | ∀ R : (Fin n → Bool) → Bool, PPDefS Γ R → (∀ s ∈ T, R s = true) → R t = true}

/-- UPPER BOUND: an admissible D delivers only what the accessible relations force. -/
theorem admissible_le_forced {D : DOp} (hD : Admissible D) (Γ : LangS) (n : ℕ) (T : Set (Fin n → Bool)) :
    D Γ n T ⊆ relClosureS Γ T :=
  fun t ht R hR hT => hD.2 Γ n T R hR hT t ht

/-- in any presentation of satFormula the forced candidates are the given ones (Galois + projections only). -/
theorem forced_presents {Γ : LangS} (hΓ : PresentsSat Γ) {n : ℕ} (T : Set (Fin n → Bool)) :
    relClosureS Γ T ⊆ T := by
  intro t ht
  have : t ∈ relClosure threeSATLang T :=
    fun R hR hT => ht R (ppDefS_of_threeSAT (threeSAT_sub_of_presents hΓ) hR) hT
  rwa [relClosure_threeSAT] at this

theorem admissible_sat {D : DOp} (hD : Admissible D) {Γ : LangS} (hΓ : PresentsSat Γ) {n : ℕ}
    (T : Set (Fin n → Bool)) : D Γ n T ⊆ T :=
  (admissible_le_forced hD Γ n T).trans (forced_presents hΓ T)

def DSet (D : DOp) (Γ : LangS) {n : ℕ} (S : Set (Fin n → Bool)) : ℕ → Set (Fin n → Bool)
  | 0 => S
  | i + 1 => D Γ n (DSet D Γ S i)

theorem dSet_sat {D : DOp} (hD : Admissible D) {Γ : LangS} (hΓ : PresentsSat Γ) {n : ℕ}
    (S : Set (Fin n → Bool)) (i : ℕ) : DSet D Γ S i ⊆ S := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (admissible_sat hD hΓ _).trans ih

inductive MeetRoundD (D : DOp) (Γ : LangS) {n : ℕ} (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundD D Γ G S xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundD D Γ G S xa kb t0 i W → meets xa kb W →
      (residual G (DSet D Γ S i)).Nonempty ∧ SecondCompressionTask xa kb →
      (∀ f, j f < stepU xa kb f) → MeetRoundD D Γ G S xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def DeliveredD (D : DOp) (Γ : LangS) {n : ℕ} (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundD D Γ G S xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundD D Γ G S xa kb t0 (i + 1) W'

/-- in a presentation of satFormula, NO admissible D closes an open goal: no last round. -/
theorem no_deliveredD_sat {D : DOp} (hD : Admissible D) {Γ : LangS} (hΓ : PresentsSat Γ) {n : ℕ}
    (G S : Set (Fin n → Bool)) (hG : (residual G S).Nonempty) {xa kb t0 : (ℕ → ℕ) → ℕ}
    (hT : SecondCompressionTask xa kb) : ¬ DeliveredD D Γ G S xa kb t0 := by
  rintro ⟨i, W, h, hm, hlast⟩
  obtain ⟨t, htG, htS⟩ := hG
  exact hlast _ (.again (fun _ => 0) h hm ⟨⟨t, htG, fun h' => htS (dSet_sat hD hΓ S i h')⟩, hT⟩
    (fun f => polyBound_pos _ _))

def ClayStepsD (D : DOp) (Γ : LangS) {n : ℕ} (G S : Set (Fin n → Bool)) {φ : Sentence ℒₒᵣ}
    (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          DeliveredD D Γ G S (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1
            (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          DeliveredD D Γ G S (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerivesD (D : DOp) (Γ : LangS) {n : ℕ} (G S : Set (Fin n → Bool)) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsD D Γ G S q.val

/-- THE CHAIN: for EVERY presentation Γ of satFormula and EVERY admissible delivery operator D, neither end is
  derivable (G := solutions of x₀∨x₁∨x₂, S := ∅). Only hCon. -/
theorem sat_side_chain_admissible (hCon : Entailment.Consistent 𝗣𝗔) (n : ℕ) (hn : 3 ≤ n)
    (Γ : LangS) (hΓ : PresentsSat Γ) (D : DOp) (hD : Admissible D) :
    ¬ ClayDerivesD D Γ (SolI [clauseInst n hn]) ∅ σ_SAT ∧
      ¬ ClayDerivesD D Γ (SolI [clauseInst n hn]) ∅ (∼σ_SAT) := by
  have hG := hG_empty_start n hn
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact no_deliveredD_sat hD hΓ _ _ hG (secondCompressionTask_exs m (w 1) τ hk) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact no_deliveredD_sat hD hΓ _ _ hG (secondCompressionTask_target (w 0)) (hT Δ w x d hd)

/-- the operator that adds f's outputs when f preserves the language (a closure op the environment supplies). -/
def opD {m : ℕ} (f : (Fin m → Bool) → Bool) : DOp := fun Γ n T =>
  {t | t ∈ T ∨ (ClosedS Γ f ∧ ∃ ts : Fin m → Fin n → Bool, (∀ i, ts i ∈ T) ∧ t = applyRound f ts)}

theorem closedS_congr {m : ℕ} (f : (Fin m → Bool) → Bool) {Γ Γ' : LangS}
    (h : ∀ (w : ℕ) (R : (Fin w → Bool) → Bool), PPDefS Γ R ↔ PPDefS Γ' R) : ClosedS Γ f ↔ ClosedS Γ' f :=
  ⟨fun hf R hR => closed_of_ppS hf ((h _ _).2 (ppDefS_mem hR)),
   fun hf R hR => closed_of_ppS hf ((h _ _).1 (ppDefS_mem hR))⟩

theorem opD_admissible {m : ℕ} (f : (Fin m → Bool) → Bool) : Admissible (opD f) := by
  refine ⟨fun Γ Γ' h => ?_, fun Γ n T R hR hT t ht => ?_⟩
  · funext n T; ext t
    simp only [opD, Set.mem_setOf_eq, closedS_congr f h]
  · rcases ht with ht | ⟨hf, ts, hts, rfl⟩
    · exact hT t ht
    · exact closed_of_ppS hf hR ts (fun i => hT _ (hts i))

/-- the identity operator (adds nothing) is admissible. -/
def idD : DOp := fun _ _ T => T

theorem idD_admissible : Admissible idD := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ hT t ht => hT t ht⟩

/-- 2-SAT: majority's operator is admissible and delivers the sample. -/
theorem twoSAT_admissible_delivers (k : ℕ) :
    DeliveredD (opD opMaj) twoLangS goalG candS (fun f => f 0) (fun _ => k)
      (fun f => stepU (fun f => f 0) (fun _ => k) f) := by
  have hnew : ![false, false, false] ∈ DSet (opD opMaj) twoLangS candS 1 := by
    refine Or.inr ⟨sound_new_two.1, ![![true, false, false], ![false, true, false], ![false, false, true]], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [DSet, candS]
    · funext j; fin_cases j <;> rfl
  have h1 : ¬ ((residual goalG (DSet (opD opMaj) twoLangS candS 1)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k)) := by
    rintro ⟨⟨t, ht, hn⟩, -⟩
    simp only [goalG, Set.mem_singleton_iff] at ht
    subst ht; exact hn hnew
  have h0 : (residual goalG (DSet (opD opMaj) twoLangS candS 0)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k) :=
    ⟨⟨![false, false, false], rfl, not_mem_candS⟩, secondCompressionTask_of_propA k⟩
  refine ⟨1, _, .again (fun _ => 0) .start (fun _ => le_rfl) h0 (fun f => polyBound_pos _ _),
    fun f => Nat.sub_le _ _, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact h1 hR

/-- all-ones: the constant-1 operator is admissible and delivers from the EMPTY start. -/
theorem ones_admissible_delivers (n k : ℕ) :
    DeliveredD (opD opOne) onesLangS ({fun _ => true} : Set (Fin n → Bool)) ∅ (fun f => f 0) (fun _ => k)
      (fun f => stepU (fun f => f 0) (fun _ => k) f) := by
  have hnew : (fun _ => true : Fin n → Bool) ∈ DSet (opD opOne) onesLangS (∅ : Set (Fin n → Bool)) 1 :=
    Or.inr ⟨sound_opOne, fun i => i.elim0, fun i => i.elim0, rfl⟩
  have h1 : ¬ ((residual ({fun _ => true} : Set (Fin n → Bool)) (DSet (opD opOne) onesLangS ∅ 1)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k)) := by
    rintro ⟨⟨t, ht, hn⟩, -⟩
    simp only [Set.mem_singleton_iff] at ht
    subst ht; exact hn hnew
  have h0 : (residual ({fun _ => true} : Set (Fin n → Bool)) (DSet (opD opOne) onesLangS ∅ 0)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k) :=
    ⟨⟨fun _ => true, rfl, fun h => h⟩, secondCompressionTask_of_propA k⟩
  refine ⟨1, _, .again (fun _ => 0) .start (fun _ => le_rfl) h0 (fun f => polyBound_pos _ _),
    fun f => Nat.sub_le _ _, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact h1 hR

/-- non-emptiness: a single white-box n is delivered by an admissible operator in SAT's environment. -/
theorem nonempty_admissible {n : ℕ} (G S : Set (Fin n → Bool)) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    DeliveredD idD cnfLangS G S (fun _ => x) (fun _ => k) (fun _ => t) := by
  refine ⟨0, _, .start, fun _ => ht, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact not_secondCompressionTask_closed x k hR.2

theorem clayDerivesD_verum (D : DOp) (Γ : LangS) {n : ℕ} (G S : Set (Fin n → Bool)) :
    ClayDerivesD D Γ G S ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- the admissible class is not empty and not trivial: majority is admissible and adds a candidate in 2-SAT. -/
theorem admissible_nontrivial : Admissible (opD opMaj) ∧
    ¬ (opD opMaj twoLangS 3 candS ⊆ candS) := by
  refine ⟨opD_admissible _, fun h => not_mem_candS (h ?_)⟩
  refine Or.inr ⟨sound_new_two.1, ![![true, false, false], ![false, true, false], ![false, false, true]], ?_, ?_⟩
  · intro i; fin_cases i <;> simp [candS]
  · funext j; fin_cases j <;> rfl

end Admissible


/-! ## DRAFT: can instance-blindness be derived from x being free at the delivery step?
  Syntactic facts (proved) + the trap check (proved witness): the answer is no; the clause stays definitional. -/

section Blind

/-- (S1) syntactic: rewriting the free variables of the delivery step's formula only changes its TERM slots; the
  three formula components (rules: P, A; environment: S) are untouched. x enters only through terms. -/
theorem access_terms_only (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1)
    (w : Fin 3 → SyntacticTerm ℒₒᵣ) (τ : SyntacticTerm ℒₒᵣ) (e : ℕ → SyntacticTerm ℒₒᵣ) :
    Rew.rewrite e ▹ accessForm P A S w τ =
      (Rew.embSubsts (Rew.rewrite (Rew.bShift ∘ e) ∘ (#0 :> Rew.bShift ∘ w)) ▹ accessMatrix P A S :
        Semiproposition ℒₒᵣ 1)/[Rew.rewrite e τ] := by
  unfold accessForm
  rw [LawfulSyntacticRewriting.rewrite_subst_eq, app_embSubsts]

/-- (S2) syntactic: the delivery step stays derivable under every substitution of its free variables. -/
theorem access_step_every_substitution (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
      ∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
        StepOf (LK.Derivation.exs d) p.derivation ∧
        ∀ e : ℕ → SyntacticTerm ℒₒᵣ,
          Nonempty (⊢ᴸᴷ¹ (Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄).map
            (Rew.rewrite e ▹ ·)) := by
  obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon p hp
  exact ⟨Δ, w, m, τ, h0, d, hd, fun e => ⟨d.rewrite e⟩⟩

/-- (S3) but the rewritten step formula DOES depend on the substituted value: its x slot becomes the substituted
  term (here: the formula at &m differs from the formula at any other free variable). Uniform in x is not
  independent of x. -/
theorem step_formula_varies (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1)
    (w : Fin 3 → SyntacticTerm ℒₒᵣ) (τ : SyntacticTerm ℒₒᵣ) (e : ℕ → SyntacticTerm ℒₒᵣ) :
    Rew.rewrite e ▹ accessForm P A S w τ = accessForm P A S (Rew.rewrite e ∘ w) (Rew.rewrite e τ) := by
  rw [access_terms_only]
  unfold accessForm
  have hc : (Rew.rewrite (Rew.bShift ∘ e)).comp Rew.bShift = Rew.bShift.comp (Rew.rewrite e) := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  have hv : (Rew.rewrite (Rew.bShift ∘ e) ∘ (#0 :> Rew.bShift ∘ w) : Fin 4 → SyntacticSemiterm ℒₒᵣ 1) =
      (#0 :> Rew.bShift ∘ (Rew.rewrite e ∘ w)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have := congrArg (fun ω : Rew ℒₒᵣ ℕ 0 ℕ 1 => ω (w i)) hc
      simpa [Rew.comp_app] using this
  rw [hv]

/-! ### The trap check: an instance-aware operator (input includes the instance) -/

variable {n0 : ℕ}

/-- an operator that ALSO reads the instance I (a function of x's value): it adds I's solutions. -/
def solD (I : List (Con cnfLangS n0)) : DOp := fun _ n T =>
  {t | t ∈ T ∨ ∃ h : n0 = n, (fun j => t (Fin.cast h j)) ∈ SolI I}

/-- it is correct on ITS instance: everything it delivers from solutions of I is a solution of I. -/
theorem solD_correct_on_instance (I : List (Con cnfLangS n0)) (T : Set (Fin n0 → Bool)) (hT : T ⊆ SolI I) :
    solD I cnfLangS n0 T ⊆ SolI I := by
  rintro t (ht | ⟨h, ht⟩)
  · exact hT ht
  · simpa using ht

/-- and it delivers SAT's free-n data in one round (the round model counts no inner steps of the operator). -/
theorem solD_delivers (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    DeliveredD (solD [clauseInst n hn]) cnfLangS (SolI [clauseInst n hn]) ∅ (fun f => f 0) (fun _ => k)
      (fun f => stepU (fun f => f 0) (fun _ => k) f) := by
  have h1 : ¬ ((residual (SolI [clauseInst n hn]) (DSet (solD [clauseInst n hn]) cnfLangS ∅ 1)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k)) := by
    rintro ⟨⟨t, ht, hn'⟩, -⟩
    exact hn' (Or.inr ⟨rfl, by simpa using ht⟩)
  have h0 : (residual (SolI [clauseInst n hn]) (DSet (solD [clauseInst n hn]) cnfLangS ∅ 0)).Nonempty ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k) :=
    ⟨hG_empty_start n hn, secondCompressionTask_of_propA k⟩
  refine ⟨1, _, .again (fun _ => 0) .start (fun _ => le_rfl) h0 (fun f => polyBound_pos _ _),
    fun f => Nat.sub_le _ _, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ => exact h1 hR

/-- the empty relation (clause of width 0) is accessible in SAT's language. -/
theorem ppDefS_false {n : ℕ} : PPDefS cnfLangS (fun _ : Fin n → Bool => false) := by
  refine ⟨0, [⟨0, clauseRel (fun i => i.elim0 : Fin 0 → Bool), fun i => i.elim0⟩], ?_, fun t => ?_⟩
  · intro A hA
    simp only [List.mem_singleton] at hA
    subst hA; exact Set.mem_insert_of_mem _ ⟨0, fun i => i.elim0, rfl⟩
  · simp [ppRel, clauseRel, List.finRange]

/-- so solD is NOT admissible: it is correct only on its own instance. The clause is exactly what separates it. -/
theorem solD_not_correct (n : ℕ) (hn : 3 ≤ n) : ¬ DCorrect (solD [clauseInst n hn]) := by
  intro h
  have := h cnfLangS n ∅ _ ppDefS_false (fun _ hs => hs.elim) (fun _ => true)
    (Or.inr ⟨rfl, by simpa using allTrue_sol n hn⟩)
  simp at this

/-- TRAP WITNESS: without the input restriction (an operator may read the instance, i.e. depend on x's value),
  the SAT-side conclusion is not available: such an operator, correct on its instance, delivers. Any upper bound
  covering all such operators would be a claim about all uniform procedures of x. -/
theorem trap_witness (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    (∀ T, T ⊆ SolI [clauseInst n hn] → solD [clauseInst n hn] cnfLangS n T ⊆ SolI [clauseInst n hn]) ∧
    DeliveredD (solD [clauseInst n hn]) cnfLangS (SolI [clauseInst n hn]) ∅ (fun f => f 0) (fun _ => k)
      (fun f => stepU (fun f => f 0) (fun _ => k) f) ∧
    ¬ Admissible (solD [clauseInst n hn]) :=
  ⟨fun T hT => solD_correct_on_instance _ T hT, solD_delivers n hn k, fun h => solD_not_correct n hn h.2⟩

end Blind


/-! ## DRAFT: operators MAY read the instance. Reclassified by 1.1–1.3: the x-independent part goes
  through the delivery entry; the x-dependent part is counted work in the rule loop (MeetRound / lastMeetAt). -/

section Counted

/-- (a) a general operator: it may read the instance (the constraint list decoded from x). -/
abbrev OpX := (Γ : LangS) → (n : ℕ) → List (Con Γ n) → Set (Fin n → Bool) → Set (Fin n → Bool)

/-- the target's correctness requirement, per instance only (no ∀-instance strengthening). -/
def CorrectOnInstance (O : OpX) : Prop :=
  ∀ (Γ : LangS) (n : ℕ) (I : List (Con Γ n)) (T : Set (Fin n → Bool)), T ⊆ SolI I → O Γ n I T ⊆ SolI I

/-- (c) the delivery entry: what O delivers without depending on which instance it reads. -/
def entryOf (O : OpX) : DOp := fun Γ n T => {t | ∀ I : List (Con Γ n), t ∈ O Γ n I T}

/-- the x-dependent part: what O delivers at I beyond the entry (counted work by 1.1–1.3). -/
def countedPart (O : OpX) (Γ : LangS) (n : ℕ) (I : List (Con Γ n)) (T : Set (Fin n → Bool)) :
    Set (Fin n → Bool) :=
  O Γ n I T \ entryOf O Γ n T

theorem op_split (O : OpX) (Γ : LangS) (n : ℕ) (I : List (Con Γ n)) (T : Set (Fin n → Bool)) :
    O Γ n I T = entryOf O Γ n T ∪ countedPart O Γ n I T := by
  ext t
  constructor
  · intro ht
    by_cases he : t ∈ entryOf O Γ n T
    · exact Or.inl he
    · exact Or.inr ⟨ht, he⟩
  · rintro (he | ⟨ht, -⟩)
    · exact he I
    · exact ht

/-- an operator that does not read the instance has no counted part. -/
theorem countedPart_empty_of_blind (O : OpX) (Γ : LangS) (n : ℕ) (T : Set (Fin n → Bool))
    (h : ∀ I I' : List (Con Γ n), O Γ n I T = O Γ n I' T) (I : List (Con Γ n)) : countedPart O Γ n I T = ∅ := by
  ext t
  simp only [countedPart, Set.mem_diff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro ht I'
  rw [h I' I]; exact ht

/-- the entry inherits correctness on EVERY instance from per-instance correctness (derived, not stipulated). -/
theorem entry_correct {O : OpX} (hO : CorrectOnInstance O) (Γ : LangS) (n : ℕ) (T : Set (Fin n → Bool))
    (I : List (Con Γ n)) (hT : T ⊆ SolI I) : entryOf O Γ n T ⊆ SolI I :=
  fun _ ht => hO Γ n I T hT (ht I)

/-- in SAT's language every candidate set is exactly the solution set of some instance (one width-n clause per
  excluded assignment). -/
theorem cnf_exact (n : ℕ) (T : Set (Fin n → Bool)) : ∃ I : List (Con cnfLangS n), SolI I = T := by
  classical
  refine ⟨((Finset.univ.filter fun u : Fin n → Bool => u ∉ T).toList).map fun u =>
    ⟨⟨n, clauseRel (fun j => !u j)⟩, ⟨n, _, rfl⟩, id⟩, ?_⟩
  ext t
  simp only [SolI, Set.mem_setOf_eq, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    by_contra ht
    obtain ⟨j, hj⟩ := (clauseRel_true_iff _ _).1 (h t ht)
    cases htj : t j <;> simp [htj] at hj
  · intro ht u hu
    refine (clauseRel_true_iff _ _).2 ?_
    by_contra hne
    push_neg at hne
    apply hu
    have : t = u := funext fun j => by
      have := hne j
      cases htj : t j <;> cases huj : u j <;> simp_all
    exact this ▸ ht

/-- so in SAT's environment the entry of ANY per-instance-correct operator adds nothing. -/
theorem entry_sat {O : OpX} (hO : CorrectOnInstance O) (n : ℕ) (T : Set (Fin n → Bool)) :
    entryOf O cnfLangS n T ⊆ T := by
  obtain ⟨I, hI⟩ := cnf_exact n T
  have := entry_correct hO cnfLangS n T I (hI ▸ le_rfl)
  rwa [hI] at this

/-- the counted loop's no-last-round uses ONLY the step data (no operator appears). -/
theorem counted_loop_data_only {xa kb t0 : (ℕ → ℕ) → ℕ} (hT : SecondCompressionTask xa kb) :
    ¬ lastMeetAt xa kb t0 :=
  fun h => ((lastMeetAt_iff _ _ _).1 h).1 hT

/-- delivery of a step by O: its entry closes the goal in entry rounds, or its counted work closes in the rule
  loop (1.1–1.3: counted within the clock, a further round while the target hands the second compression). -/
def DeliveredO (O : OpX) (Γ : LangS) {n : ℕ} (G S : Set (Fin n → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  DeliveredD (entryOf O) Γ G S xa kb t0 ∨ lastMeetAt xa kb t0

theorem eSet_sat {O : OpX} (hO : CorrectOnInstance O) {n : ℕ} (S : Set (Fin n → Bool)) (i : ℕ) :
    DSet (entryOf O) cnfLangS S i ⊆ S := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (entry_sat hO n _).trans ih

theorem no_deliveredO_sat {O : OpX} (hO : CorrectOnInstance O) {n : ℕ} (G S : Set (Fin n → Bool))
    (hG : (residual G S).Nonempty) {xa kb t0 : (ℕ → ℕ) → ℕ} (hT : SecondCompressionTask xa kb) :
    ¬ DeliveredO O cnfLangS G S xa kb t0 := by
  rintro (⟨i, W, h, hm, hlast⟩ | h)
  · obtain ⟨t, htG, htS⟩ := hG
    exact hlast _ (.again (fun _ => 0) h hm ⟨⟨t, htG, fun h' => htS (eSet_sat hO S i h')⟩, hT⟩
      (fun f => polyBound_pos _ _))
  · exact counted_loop_data_only hT h

def ClayStepsO (O : OpX) (Γ : LangS) {n : ℕ} (G S : Set (Fin n → Bool)) {φ : Sentence ℒₒᵣ}
    (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          DeliveredO O Γ G S (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1
            (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          DeliveredO O Γ G S (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerivesO (O : OpX) (Γ : LangS) {n : ℕ} (G S : Set (Fin n → Bool)) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsO O Γ G S q.val

/-- (d) THE CHAIN for ALL operators (instance-reading allowed), per-instance correct, only hCon. -/
theorem sat_side_chain_counted (hCon : Entailment.Consistent 𝗣𝗔) (n : ℕ) (hn : 3 ≤ n)
    (O : OpX) (hO : CorrectOnInstance O) :
    ¬ ClayDerivesO O cnfLangS (SolI [clauseInst n hn]) ∅ σ_SAT ∧
      ¬ ClayDerivesO O cnfLangS (SolI [clauseInst n hn]) ∅ (∼σ_SAT) := by
  have hG := hG_empty_start n hn
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact no_deliveredO_sat hO _ _ hG (secondCompressionTask_exs m (w 1) τ hk) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact no_deliveredO_sat hO _ _ hG (secondCompressionTask_target (w 0)) (hT Δ w x d hd)

/-! ### non-triviality: no shortcut is denied -/

/-- the instance-reading operator (adds the instance's solutions). -/
def solX : OpX := fun _ _ I T => T ∪ SolI I

theorem solX_correct : CorrectOnInstance solX := fun _ _ I T hT t ht => ht.elim (fun h => hT h) id

/-- its contribution is counted work: at the wired SAT instance from ∅ the counted part contains a solution. -/
theorem solX_counted (n : ℕ) (hn : 3 ≤ n) :
    (fun _ => true) ∈ countedPart solX cnfLangS n [clauseInst n hn] ∅ := by
  refine ⟨Or.inr (allTrue_sol n hn), fun h => ?_⟩
  obtain ⟨I, hI⟩ := cnf_exact n (∅ : Set (Fin n → Bool))
  have := h I
  rcases this with h1 | h2
  · exact h1
  · rw [hI] at h2; exact h2

/-- on a single white-box n the instance-reading operator DOES deliver (counted loop closes: reading fits). -/
theorem whitebox_solX_delivers {n : ℕ} (G S : Set (Fin n → Bool)) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    DeliveredO solX cnfLangS G S (fun _ => x) (fun _ => k) (fun _ => t) :=
  Or.inr ((lastMeetAt_iff _ _ _).2 ⟨not_secondCompressionTask_closed x k, fun _ => ht⟩)

/-- an operator ignoring the instance: its entry is the operator itself. -/
def blindX (D : DOp) : OpX := fun Γ n _ T => D Γ n T

theorem entry_blindX (D : DOp) : entryOf (blindX D) = D := by
  funext Γ n T; ext t
  exact ⟨fun h => h [], fun h _ => h⟩

theorem twoSAT_counted_delivers (k : ℕ) :
    DeliveredO (blindX (opD opMaj)) twoLangS goalG candS (fun f => f 0) (fun _ => k)
      (fun f => stepU (fun f => f 0) (fun _ => k) f) :=
  Or.inl (by rw [entry_blindX]; exact twoSAT_admissible_delivers k)

theorem ones_counted_delivers (n k : ℕ) :
    DeliveredO (blindX (opD opOne)) onesLangS ({fun _ => true} : Set (Fin n → Bool)) ∅ (fun f => f 0) (fun _ => k)
      (fun f => stepU (fun f => f 0) (fun _ => k) f) :=
  Or.inl (by rw [entry_blindX]; exact ones_admissible_delivers n k)

/-- majority / constant are per-instance correct where the language is closed under them. -/
theorem opD_correct_on_instance {m : ℕ} (f : (Fin m → Bool) → Bool) :
    CorrectOnInstance (blindX (opD f)) := by
  intro Γ n I T hT t ht c hc
  rcases ht with ht | ⟨hf, ts, hts, rfl⟩
  · exact hT ht c hc
  · show c.R.2 (applyRound f ts ∘ c.emb) = true
    rw [applyRound_comp]
    exact hf c.R c.mem _ (fun i => hT (hts i) c hc)

theorem clayDerivesO_verum (O : OpX) (Γ : LangS) {n : ℕ} (G S : Set (Fin n → Bool)) :
    ClayDerivesO O Γ G S ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- STEP 0 check: the counted loop is language-blind; the same no-last-round holds for ANY target's free-n data
  (so the statement carries no SAT-vs-P content and cannot express ¬InP). -/
theorem counted_loop_language_blind (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) :
    ¬ lastMeetAt (fun f => f 0) (fun _ => k) t0 :=
  counted_loop_data_only (secondCompressionTask_of_propA k)

end Counted


/-! ## DRAFT part 1: partial assignments, the (2,3)-consistency family, and majority gluing
  (strict width 2 for binary Boolean constraints, Jeavons–Cohen–Cooper), general n. -/

section Partial

variable {n : ℕ}

/-- a pair-fragment family: F u w a b reads "the fragment u ↦ a, w ↦ b is allowed". -/
abbrev PairFam (n : ℕ) := Fin n → Fin n → Bool → Bool → Prop

/-- a partial assignment s on K is locally consistent: every pair inside K is an allowed fragment. -/
def PairOK (F : PairFam n) (K : Finset (Fin n)) (s : Fin n → Bool) : Prop :=
  ∀ u ∈ K, ∀ w ∈ K, F u w (s u) (s w)

/-- (2,3)-consistency (path consistency) of the family, with symmetry and diagonal. -/
structure PathCons (F : PairFam n) : Prop where
  path : ∀ i j k a b, F i j a b → ∃ c, F i k a c ∧ F j k b c
  symm : ∀ i j a b, F i j a b → F j i b a
  diag : ∀ i a b, F i i a b → a = b

def maj3 (a b c : Bool) : Bool := opMaj ![a, b, c]

/-- the gluing step: a property holding for two of three values holds for their majority. -/
theorem maj3_glue (P : Bool → Prop) (a b c : Bool) (h : (P a ∧ P b) ∨ (P a ∧ P c) ∨ (P b ∧ P c)) :
    P (maj3 a b c) := by
  cases a <;> cases b <;> cases c <;> simp [maj3, opMaj] at h ⊢ <;> tauto

/-- value x for v is compatible with s on K. -/
def Ext (F : PairFam n) (K : Finset (Fin n)) (s : Fin n → Bool) (v : Fin n) (x : Bool) : Prop :=
  ∀ u ∈ K, F u v (s u) x

theorem pairOK_insert {F : PairFam n} (hF : PathCons F) {K : Finset (Fin n)} {s : Fin n → Bool} {v : Fin n}
    {x : Bool} (hK : PairOK F K s) (hv : v ∉ K) (hx : Ext F K s v x) (hne : K.Nonempty) :
    PairOK F (insert v K) (Function.update s v x) := by
  obtain ⟨u0, hu0⟩ := hne
  have hvv : F v v x x := by
    obtain ⟨c, h1, h2⟩ := hF.path u0 v v (s u0) x (hx u0 hu0)
    have := hF.diag v x c h2
    subst this; exact h2
  have hs : ∀ u ∈ K, Function.update s v x u = s u := fun u hu => by
    rw [Function.update_of_ne]; rintro rfl; exact hv hu
  intro u hu w hw
  have hu' := Finset.mem_insert.1 hu
  have hw' := Finset.mem_insert.1 hw
  by_cases huv : u = v
  · subst huv
    by_cases hwv : w = u
    · subst hwv; simpa using hvv
    · have hwK : w ∈ K := hw'.resolve_left hwv
      rw [Function.update_self, hs w hwK]; exact hF.symm _ _ _ _ (hx w hwK)
  · have huK : u ∈ K := hu'.resolve_left huv
    by_cases hwv : w = v
    · subst hwv
      rw [Function.update_self, hs u huK]; exact hx u huK
    · have hwK : w ∈ K := hw'.resolve_left hwv
      rw [hs u huK, hs w hwK]; exact hK u huK w hwK

theorem pairOK_mono {F : PairFam n} {K K' : Finset (Fin n)} {s : Fin n → Bool} (h : K' ⊆ K)
    (hK : PairOK F K s) : PairOK F K' s := fun u hu w hw => hK u (h hu) w (h hw)

/-- EXTENSION THEOREM (majority gluing): every locally consistent fragment on a nonempty K extends to any new
  variable v; the new value is the MAJORITY of the values extending three sub-fragments. -/
theorem extend_maj {F : PairFam n} (hF : PathCons F) :
    ∀ (K : Finset (Fin n)) (s : Fin n → Bool) (v : Fin n), PairOK F K s → K.Nonempty → ∃ x, Ext F K s v x := by
  intro K
  induction K using Finset.strongInduction with
  | H K ih =>
    intro s v hK hne
    by_cases h3 : 3 ≤ K.card
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ : ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq h3
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hAc
        exact ⟨a, hA (by simp), b, hA (by simp), c, hA (by simp), hab, hac, hbc⟩
      have sub : ∀ y ∈ K, K.erase y ⊂ K := fun y hy => Finset.erase_ssubset hy
      have nonemp : ∀ y ∈ K, (K.erase y).Nonempty := fun y hy => by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hy]; omega
      obtain ⟨xa, hxa⟩ := ih _ (sub a ha) s v (pairOK_mono (Finset.erase_subset _ _) hK) (nonemp a ha)
      obtain ⟨xb, hxb⟩ := ih _ (sub b hb) s v (pairOK_mono (Finset.erase_subset _ _) hK) (nonemp b hb)
      obtain ⟨xc, hxc⟩ := ih _ (sub c hc) s v (pairOK_mono (Finset.erase_subset _ _) hK) (nonemp c hc)
      refine ⟨maj3 xa xb xc, fun u hu => maj3_glue (fun x => F u v (s u) x) xa xb xc ?_⟩
      have ea : u ≠ a → F u v (s u) xa := fun h => hxa u (Finset.mem_erase.2 ⟨h, hu⟩)
      have eb : u ≠ b → F u v (s u) xb := fun h => hxb u (Finset.mem_erase.2 ⟨h, hu⟩)
      have ec : u ≠ c → F u v (s u) xc := fun h => hxc u (Finset.mem_erase.2 ⟨h, hu⟩)
      by_cases hua : u = a
      · subst hua; exact Or.inr (Or.inr ⟨eb hab, ec hac⟩)
      · by_cases hub : u = b
        · subst hub; exact Or.inr (Or.inl ⟨ea hua, ec hbc⟩)
        · exact Or.inl ⟨ea hua, eb hub⟩
    · obtain ⟨u, hu⟩ := hne
      by_cases h1 : K.card = 1
      · obtain ⟨u', rfl⟩ := Finset.card_eq_one.1 h1
        obtain ⟨c, h1', -⟩ := hF.path u' u' v (s u') (s u') (hK u' (by simp) u' (by simp))
        exact ⟨c, fun w hw => by simp only [Finset.mem_singleton] at hw; subst hw; exact h1'⟩
      · have h2 : K.card = 2 := by
          have := Finset.card_pos.2 ⟨u, hu⟩; omega
        obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
        obtain ⟨c, h1', h2'⟩ := hF.path p q v (s p) (s q) (hK p (by simp) q (by simp))
        refine ⟨c, fun w hw => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact h1'
        · exact h2'

/-- FULL GLUING: a path-consistent family with one allowed fragment glues to a full assignment, consistent on
  every pair (built variable by variable, each new value by majority). -/
theorem glue_full {F : PairFam n} (hF : PathCons F) (i0 : Fin n) (a0 : Bool) (h0 : F i0 i0 a0 a0) :
    ∃ t : Fin n → Bool, PairOK F Finset.univ t := by
  classical
  have key : ∀ K : Finset (Fin n), ∃ s, PairOK F (insert i0 K) s := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => a0, fun u hu w hw => ?_⟩
      simp only [insert_empty_eq, Finset.mem_singleton] at hu hw
      subst hu; subst hw; exact h0
    | insert v K hvK ih =>
      obtain ⟨s, hs⟩ := ih
      by_cases hv : v ∈ insert i0 K
      · refine ⟨s, ?_⟩
        rw [Finset.insert_comm, Finset.insert_eq_of_mem hv]; exact hs
      · obtain ⟨x, hx⟩ := extend_maj hF _ s v hs ⟨i0, Finset.mem_insert_self _ _⟩
        refine ⟨Function.update s v x, ?_⟩
        rw [Finset.insert_comm]
        exact pairOK_insert hF hs hv hx ⟨i0, Finset.mem_insert_self _ _⟩
  obtain ⟨s, hs⟩ := key Finset.univ
  exact ⟨s, by simpa using hs⟩

/-! ### 2-SAT, any instance, any n: binary constraints read locally -/

/-- a binary instance: constraints r on scopes (u, w) (every 2-clause is one; every binary Boolean relation). -/
abbrev BinInst (n : ℕ) := List (Fin n × Fin n × (Bool → Bool → Bool))

def SolB (I : BinInst n) (t : Fin n → Bool) : Prop := ∀ c ∈ I, c.2.2 (t c.1) (t c.2.1) = true

/-- local reading: the fragments allowed by the constraints on exactly that pair (and equality on the diagonal). -/
def Allowed (I : BinInst n) : PairFam n := fun u w a b =>
  (u = w → a = b) ∧ ∀ c ∈ I, c.1 = u → c.2.1 = w → c.2.2 a b = true

/-- the (2,3)-consistency family: the greatest path-consistent subfamily of the locally allowed fragments
  (defined from the constraints only; no solution is referred to). -/
def GPC (I : BinInst n) : PairFam n := fun u w a b =>
  ∃ F : PairFam n, PathCons F ∧ (∀ u w a b, F u w a b → Allowed I u w a b) ∧ F u w a b

theorem gpc_pathCons (I : BinInst n) : PathCons (GPC I) where
  path := by
    rintro i j k a b ⟨F, hF, hle, h⟩
    obtain ⟨c, h1, h2⟩ := hF.path i j k a b h
    exact ⟨c, ⟨F, hF, hle, h1⟩, ⟨F, hF, hle, h2⟩⟩
  symm := by
    rintro i j a b ⟨F, hF, hle, h⟩
    exact ⟨F, hF, hle, hF.symm _ _ _ _ h⟩
  diag := by
    rintro i a b ⟨F, hF, -, h⟩
    exact hF.diag _ _ _ h

theorem gpc_allowed (I : BinInst n) {u w a b} (h : GPC I u w a b) : Allowed I u w a b := by
  obtain ⟨F, -, hle, h⟩ := h; exact hle _ _ _ _ h

/-- a full assignment consistent on every pair of the family is a solution. -/
theorem sol_of_pairOK (I : BinInst n) {t : Fin n → Bool} (ht : PairOK (GPC I) Finset.univ t) : SolB I t := by
  intro c hc
  exact (gpc_allowed I (ht c.1 (Finset.mem_univ _) c.2.1 (Finset.mem_univ _))).2 c hc rfl rfl

/-- the fragments of a solution form a path-consistent allowed family. -/
theorem solFam_pathCons (I : BinInst n) (t : Fin n → Bool) (ht : SolB I t) :
    PathCons (fun u w a b => t u = a ∧ t w = b) ∧
      ∀ u w a b, (t u = a ∧ t w = b) → Allowed I u w a b := by
  refine ⟨⟨fun i j k a b h => ⟨t k, ⟨h.1, rfl⟩, ⟨h.2, rfl⟩⟩, fun i j a b h => ⟨h.2, h.1⟩,
    fun i a b h => h.1.symm.trans h.2⟩, ?_⟩
  rintro u w a b ⟨rfl, rfl⟩
  exact ⟨fun h => by subst h; rfl, fun c hc h1 h2 => by subst h1; subst h2; exact ht c hc⟩

/-- 2-SAT IN GENERAL (any binary instance, any n): it has a solution iff its (2,3)-consistency family has a
  fragment; and then majority gluing from that family yields a solution. -/
theorem twoSAT_general (I : BinInst n) (i0 : Fin n) :
    (∃ t, SolB I t) ↔ ∃ a, GPC I i0 i0 a a := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hP, hA⟩ := solFam_pathCons I t ht
    exact ⟨t i0, _, hP, hA, rfl, rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨t, htt⟩ := glue_full (gpc_pathCons I) i0 a ha
    exact ⟨t, sol_of_pairOK I htt⟩

theorem twoSAT_glued_solution (I : BinInst n) (i0 : Fin n) (h : ∃ t, SolB I t) :
    ∃ t, PairOK (GPC I) Finset.univ t ∧ SolB I t := by
  obtain ⟨a, ha⟩ := (twoSAT_general I i0).1 h
  obtain ⟨t, htt⟩ := glue_full (gpc_pathCons I) i0 a ha
  exact ⟨t, htt, sol_of_pairOK I htt⟩

end Partial


/-! ## DRAFT part 2: the partial-assignment entry over the environment language (any arity).
  Local reading = pair fragments of each constraint; gluing ONLY by an environment polymorphism (majority). -/

section Entry

variable {n : ℕ}

/-- the greatest path-consistent subfamily of a family A (defined from A only). -/
def GPCof (A : PairFam n) : PairFam n := fun u w a b =>
  ∃ F : PairFam n, PathCons F ∧ (∀ u w a b, F u w a b → A u w a b) ∧ F u w a b

theorem gpcOf_pathCons (A : PairFam n) : PathCons (GPCof A) where
  path := by
    rintro i j k a b ⟨F, hF, hle, h⟩
    obtain ⟨c, h1, h2⟩ := hF.path i j k a b h
    exact ⟨c, ⟨F, hF, hle, h1⟩, ⟨F, hF, hle, h2⟩⟩
  symm := by
    rintro i j a b ⟨F, hF, hle, h⟩
    exact ⟨F, hF, hle, hF.symm _ _ _ _ h⟩
  diag := by
    rintro i a b ⟨F, hF, -, h⟩
    exact hF.diag _ _ _ h

theorem gpcOf_le {A : PairFam n} {u w a b} (h : GPCof A u w a b) : A u w a b := by
  obtain ⟨F, -, hle, h⟩ := h; exact hle _ _ _ _ h

/-- LOCAL READING of an instance: the fragment (u ↦ a, w ↦ b) is allowed by every constraint, each read on its
  own scope (some tuple of its relation agrees with the fragment where the scope meets u, w). -/
def Frag {Γ : LangS} (I : List (Con Γ n)) : PairFam n := fun u w a b =>
  (u = w → a = b) ∧ ∀ c ∈ I, ∃ r, c.R.2 r = true ∧ (∀ i, c.emb i = u → r i = a) ∧ (∀ j, c.emb j = w → r j = b)

/-- the (2,3)-consistency family of the instance (partial assignments of size 2, path-consistent). -/
def Fam23 {Γ : LangS} (I : List (Con Γ n)) : PairFam n := GPCof (Frag I)

/-- BAKER–PIXLEY (Boolean, majority, ANY arity): a majority-closed relation contains every tuple all of whose
  2-projections it contains. -/
theorem bp_majority {w : ℕ} {R : (Fin w → Bool) → Bool} (hR : Closed R opMaj) (hne : ∃ r, R r = true)
    (s : Fin w → Bool) (hs : ∀ i j, ∃ r, R r = true ∧ r i = s i ∧ r j = s j) : R s = true := by
  have key : ∀ K : Finset (Fin w), ∃ r, R r = true ∧ ∀ i ∈ K, r i = s i := by
    intro K
    induction K using Finset.strongInduction with
    | H K ih =>
      by_cases h3 : 3 ≤ K.card
      · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ : ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
          obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq h3
          obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hAc
          exact ⟨a, hA (by simp), b, hA (by simp), c, hA (by simp), hab, hac, hbc⟩
        obtain ⟨ra, hra, ea⟩ := ih _ (Finset.erase_ssubset ha)
        obtain ⟨rb, hrb, eb⟩ := ih _ (Finset.erase_ssubset hb)
        obtain ⟨rc, hrc, ec⟩ := ih _ (Finset.erase_ssubset hc)
        have hcl := hR ![ra, rb, rc] (fun i => by fin_cases i <;> assumption)
        refine ⟨_, hcl, fun u hu => ?_⟩
        have hm : (fun i => (![ra, rb, rc] : Fin 3 → Fin w → Bool) i u) = ![ra u, rb u, rc u] := by
          funext i; fin_cases i <;> rfl
        show opMaj (fun i => (![ra, rb, rc] : Fin 3 → Fin w → Bool) i u) = s u
        rw [hm]
        refine maj3_glue (fun x => x = s u) (ra u) (rb u) (rc u) ?_
        have xa : u ≠ a → ra u = s u := fun h => ea u (Finset.mem_erase.2 ⟨h, hu⟩)
        have xb : u ≠ b → rb u = s u := fun h => eb u (Finset.mem_erase.2 ⟨h, hu⟩)
        have xc : u ≠ c → rc u = s u := fun h => ec u (Finset.mem_erase.2 ⟨h, hu⟩)
        by_cases hua : u = a
        · subst hua; exact Or.inr (Or.inr ⟨xb hab, xc hac⟩)
        · by_cases hub : u = b
          · subst hub; exact Or.inr (Or.inl ⟨xa hua, xc hbc⟩)
          · exact Or.inl ⟨xa hua, xb hub⟩
      · by_cases h0 : K.card = 0
        · obtain ⟨r, hr⟩ := hne
          exact ⟨r, hr, fun i hi => by rw [Finset.card_eq_zero.1 h0] at hi; simp at hi⟩
        · by_cases h1 : K.card = 1
          · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
            obtain ⟨r, hr, h1', -⟩ := hs p p
            exact ⟨r, hr, fun i hi => by simp only [Finset.mem_singleton] at hi; subst hi; exact h1'⟩
          · obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.1 (show K.card = 2 by omega)
            obtain ⟨r, hr, hp, hq⟩ := hs p q
            refine ⟨r, hr, fun i hi => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · exact hp
            · exact hq
  obtain ⟨r, hr, e⟩ := key Finset.univ
  have : r = s := funext fun i => e i (Finset.mem_univ _)
  exact this ▸ hr

/-- the glued set: full assignments consistent with the (2,3)-family on every pair, each constraint locally
  readable. (Reading only; this set is NOT yet licensed as delivered.) -/
def Glued {Γ : LangS} (I : List (Con Γ n)) : Set (Fin n → Bool) :=
  {t | (∀ c ∈ I, ∃ r, c.R.2 r = true) ∧ PairOK (Fam23 I) Finset.univ t}

/-- THE ENTRY: gluing is licensed only by an environment polymorphism (majority). -/
def EntryP (Γ : LangS) (I : List (Con Γ n)) : Set (Fin n → Bool) :=
  {t | ClosedS Γ opMaj ∧ t ∈ Glued I}

/-- correctness of the entry (Baker–Pixley): every glued assignment it delivers is a solution. -/
theorem entryP_correct (Γ : LangS) (I : List (Con Γ n)) : EntryP Γ I ⊆ SolI I := by
  rintro t ⟨hmaj, hne, hpair⟩ c hc
  refine bp_majority (hmaj c.R c.mem) (hne c hc) _ fun i j => ?_
  obtain ⟨-, h⟩ := gpcOf_le (hpair (c.emb i) (Finset.mem_univ _) (c.emb j) (Finset.mem_univ _))
  obtain ⟨r, hr, h1, h2⟩ := h c hc
  exact ⟨r, hr, h1 i rfl, h2 j rfl⟩

/-- a solution's fragments form a path-consistent locally-read family. -/
theorem sol_frag {Γ : LangS} (I : List (Con Γ n)) (t : Fin n → Bool) (ht : t ∈ SolI I) :
    PathCons (fun u w a b => t u = a ∧ t w = b) ∧ ∀ u w a b, (t u = a ∧ t w = b) → Frag I u w a b := by
  refine ⟨⟨fun i j k a b h => ⟨t k, ⟨h.1, rfl⟩, ⟨h.2, rfl⟩⟩, fun i j a b h => ⟨h.2, h.1⟩,
    fun i a b h => h.1.symm.trans h.2⟩, ?_⟩
  rintro u w a b ⟨rfl, rfl⟩
  exact ⟨fun h => by subst h; rfl, fun c hc => ⟨t ∘ c.emb, ht c hc, fun i h => by simp [h],
    fun j h => by simp [h]⟩⟩

theorem sol_glued {Γ : LangS} (I : List (Con Γ n)) : SolI I ⊆ Glued I := by
  intro t ht
  obtain ⟨hP, hA⟩ := sol_frag I t ht
  exact ⟨fun c hc => ⟨_, ht c hc⟩, fun u _ w _ => ⟨_, hP, hA, rfl, rfl⟩⟩

/-- in a majority-closed environment the entry delivers EXACTLY the solutions (any instance, any n). -/
theorem entryP_eq_sol {Γ : LangS} (hΓ : ClosedS Γ opMaj) (I : List (Con Γ n)) : EntryP Γ I = SolI I :=
  Set.Subset.antisymm (entryP_correct Γ I) fun t ht => ⟨hΓ, sol_glued I ht⟩

/-- and the solution is CONSTRUCTED by majority gluing from the (2,3)-family (Jeavons–Cohen–Cooper):
  whenever a solution exists, glue_full (majority at every new variable) yields one. -/
theorem entry_glues_solution {Γ : LangS} (hΓ : ClosedS Γ opMaj) (I : List (Con Γ n)) (i0 : Fin n)
    (h : (SolI I).Nonempty) : ∃ t, PairOK (Fam23 I) Finset.univ t ∧ t ∈ SolI I := by
  obtain ⟨t0, ht0⟩ := h
  obtain ⟨hP, hA⟩ := sol_frag I t0 ht0
  obtain ⟨t, htt⟩ := glue_full (gpcOf_pathCons (Frag I)) i0 (t0 i0) ⟨_, hP, hA, rfl, rfl⟩
  exact ⟨t, htt, entryP_correct Γ I ⟨hΓ, fun c hc => ⟨_, ht0 c hc⟩, htt⟩⟩

/-! ### the projection check: free gluing would glue 3-SAT; projections glue nothing new -/

/-- in any projections-only environment (every presentation of satFormula, and SAT's own) there is no majority
  polymorphism, so the entry glues NOTHING. -/
theorem entryP_empty_of_proj {Γ : LangS} (hΓ : OnlyProjectionsS Γ) (I : List (Con Γ n)) : EntryP Γ I = ∅ := by
  ext t
  simp only [EntryP, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hm
  obtain ⟨i, hi⟩ := hΓ 3 opMaj hm
  obtain ⟨t', ht'⟩ := opMaj_not_proj i
  exact absurd (congrFun hi t') ht'

theorem entryP_sat_presents {Γ : LangS} (hΓ : PresentsSat Γ) (I : List (Con Γ n)) : EntryP Γ I = ∅ :=
  entryP_empty_of_proj (presents_onlyProjections hΓ) I

/-- projections cannot glue new full assignments: a projection round returns one of its inputs. -/
theorem proj_glues_nothing {m : ℕ} (i : Fin m) (ts : Fin m → Fin n → Bool) :
    applyRound (fun t => t i) ts = ts i := rfl

/-- and in SAT's environment every polymorphism glues only by projection. -/
theorem sat_glue_is_proj {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : ClosedS cnfLangS f)
    (ts : Fin m → Fin n → Bool) : ∃ i, applyRound f ts = ts i :=
  sound_round_proj_cnf f hf ts

theorem clauseRel3_frag : ∀ (i j : Fin 3) (a b : Bool), (i = j → a = b) →
    ∃ r, clauseRel (fun _ => true) r = true ∧ r i = a ∧ r j = b := by decide

/-- FREE GLUING WOULD GLUE 3-SAT WRONGLY: for x₀∨x₁∨x₂ at every n ≥ 3 the all-false assignment is consistent
  with the (2,3)-family on every pair, yet is not a solution. So the license (a polymorphism) is what the
  target's correctness requires; gluing without it is not correct. -/
theorem free_glue_wrong (n : ℕ) (hn : 3 ≤ n) :
    (fun _ => false) ∈ Glued [clauseInst n hn] ∧ (fun _ => false) ∉ SolI [clauseInst n hn] := by
  have hinj : Function.Injective (Fin.castLE hn) := Fin.castLE_injective hn
  have hF : PathCons (fun (u w : Fin n) (a b : Bool) => a = false ∧ b = false) :=
    ⟨fun _ _ _ a b h => ⟨false, ⟨h.1, rfl⟩, ⟨h.2, rfl⟩⟩, fun _ _ _ _ h => ⟨h.2, h.1⟩,
      fun _ _ _ h => h.1.trans h.2.symm⟩
  have hle : ∀ u w a b, (a = false ∧ b = false) → Frag [clauseInst n hn] u w a b := by
    rintro u w a b ⟨rfl, rfl⟩
    refine ⟨fun _ => rfl, fun c hc => ?_⟩
    simp only [List.mem_singleton] at hc; subst hc
    by_cases hu : ∃ i, Fin.castLE hn i = u
    · obtain ⟨i, rfl⟩ := hu
      by_cases hw : ∃ j, Fin.castLE hn j = w
      · obtain ⟨j, rfl⟩ := hw
        obtain ⟨r, hr, h1, h2⟩ := clauseRel3_frag i j false false (fun _ => rfl)
        exact ⟨r, hr, fun i' h => by rw [hinj h]; exact h1, fun j' h => by rw [hinj h]; exact h2⟩
      · push_neg at hw
        obtain ⟨r, hr, h1, -⟩ := clauseRel3_frag i i false false (fun _ => rfl)
        exact ⟨r, hr, fun i' h => by rw [hinj h]; exact h1, fun j' h => absurd h (hw j')⟩
    · push_neg at hu
      by_cases hw : ∃ j, Fin.castLE hn j = w
      · obtain ⟨j, rfl⟩ := hw
        obtain ⟨r, hr, h1, -⟩ := clauseRel3_frag j j false false (fun _ => rfl)
        exact ⟨r, hr, fun i' h => absurd h (hu i'), fun j' h => by rw [hinj h]; exact h1⟩
      · push_neg at hw
        exact ⟨fun _ => true, by simp [clauseInst, clauseRel], fun i' h => absurd h (hu i'), fun j' h => absurd h (hw j')⟩
  refine ⟨⟨fun c hc => ⟨fun _ => true, ?_⟩, fun u _ w _ => ⟨_, hF, hle, rfl, rfl⟩⟩, fun h => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; simp [clauseInst, clauseRel]
  · have := h _ (List.mem_singleton_self _)
    revert this; simp [clauseInst, clauseRel]

end Entry


/-! ## DRAFT part 3: the SAT chain with the partial entry, non-triviality, Horn via AND. -/

section Chain

variable {n : ℕ}

/-- a step is Clay-derived with the partial entry: the entry's glued output joins the start of the rounds;
  everything else the operator O does at the instance is counted (split, unchanged). -/
def ClayDerivesE (O : OpX) (Γ : LangS) (I : List (Con Γ n)) (G S : Set (Fin n → Bool)) (φ : Sentence ℒₒᵣ) :
    Prop :=
  ClayDerivesO O Γ G (S ∪ EntryP Γ I) φ

def DeliveredP (O : OpX) (Γ : LangS) (I : List (Con Γ n)) (G S : Set (Fin n → Bool))
    (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  DeliveredO O Γ G (S ∪ EntryP Γ I) xa kb t0

theorem start_sat (I : List (Con cnfLangS n)) (S : Set (Fin n → Bool)) : S ∪ EntryP cnfLangS I = S := by
  rw [entryP_empty_of_proj onlyProjections_cnf, Set.union_empty]

/-- THE CHAIN with the partial entry: for every per-instance-correct operator, neither end is derivable
  (G := solutions of x₀∨x₁∨x₂, S := ∅, any n ≥ 3). Only hCon. -/
theorem sat_side_chain_partial (hCon : Entailment.Consistent 𝗣𝗔) (n : ℕ) (hn : 3 ≤ n)
    (O : OpX) (hO : CorrectOnInstance O) :
    ¬ ClayDerivesE O cnfLangS [clauseInst n hn] (SolI [clauseInst n hn]) ∅ σ_SAT ∧
      ¬ ClayDerivesE O cnfLangS [clauseInst n hn] (SolI [clauseInst n hn]) ∅ (∼σ_SAT) := by
  unfold ClayDerivesE
  rw [start_sat]
  exact sat_side_chain_counted hCon n hn O hO

/-- 2-SAT / any majority-closed language, ANY instance, ANY n, from the EMPTY start, at a free-n step
  (the second compression IS handed): the entry closes the goal at round 0. Over-blocking of 1cbfdd4 removed. -/
theorem maj_partial_delivers {Γ : LangS} (hΓ : ClosedS Γ opMaj) (I : List (Con Γ n)) (O : OpX)
    {xa kb t0 : (ℕ → ℕ) → ℕ} (ht0 : meets xa kb t0) : DeliveredP O Γ I (SolI I) ∅ xa kb t0 := by
  refine Or.inl ⟨0, t0, .start, ht0, fun W' h => ?_⟩
  cases h with
  | again _ _ _ hR _ =>
    obtain ⟨⟨t, htG, htS⟩, -⟩ := hR
    exact htS (Or.inr (by rw [entryP_eq_sol hΓ]; exact htG))

theorem twoLangS_maj : ClosedS twoLangS opMaj := sound_new_two.1

theorem twoSAT_partial_delivers (n k : ℕ) (I : List (Con twoLangS n)) :
    SecondCompressionTask (fun f => f 0) (fun _ => k) ∧
      DeliveredP (blindX idD) twoLangS I (SolI I) ∅ (fun f => f 0) (fun _ => k)
        (fun f => stepU (fun f => f 0) (fun _ => k) f) :=
  ⟨secondCompressionTask_of_propA k, maj_partial_delivers twoLangS_maj I _ (fun _ => le_rfl)⟩

theorem onesLangS_maj : ClosedS onesLangS opMaj := by
  intro R hR
  simp only [onesLangS, Set.mem_singleton_iff] at hR
  subst hR
  show Closed (fun t : Fin 1 → Bool => t 0) opMaj
  decide

theorem ones_partial_delivers (n k : ℕ) (I : List (Con onesLangS n)) :
    DeliveredP (blindX idD) onesLangS I (SolI I) ∅ (fun f => f 0) (fun _ => k)
      (fun f => stepU (fun f => f 0) (fun _ => k) f) :=
  maj_partial_delivers onesLangS_maj I _ (fun _ => le_rfl)

/-- a single white-box n: the instance-reading operator delivers through the counted loop. -/
theorem whitebox_partial_delivers (I : List (Con cnfLangS n)) (G S : Set (Fin n → Bool)) (x k t : ℕ)
    (ht : t ≤ polyBound x k) :
    DeliveredP solX cnfLangS I G S (fun _ => x) (fun _ => k) (fun _ => t) :=
  whitebox_solX_delivers _ _ x k t ht

theorem clayDerivesE_verum (O : OpX) (Γ : LangS) (I : List (Con Γ n)) (G S : Set (Fin n → Bool)) :
    ClayDerivesE O Γ I G S ⊤ :=
  clayDerivesO_verum O Γ G _

/-- the entry DOES read the instance (x-dependent): two 2-SAT instances at n = 1 get different entries. -/
theorem entryP_reads_instance :
    ∃ I I' : List (Con twoLangS 1), EntryP twoLangS I ≠ EntryP twoLangS I' := by
  refine ⟨[], [⟨⟨2, clauseRel (fun _ => false)⟩, ⟨fun _ => false, rfl⟩, fun _ => 0⟩], fun h => ?_⟩
  rw [entryP_eq_sol twoLangS_maj, entryP_eq_sol twoLangS_maj] at h
  have : (fun _ => true : Fin 1 → Bool) ∈ SolI ([] : List (Con twoLangS 1)) := fun c hc => by simp at hc
  rw [h] at this
  have := this _ (List.mem_singleton_self _)
  revert this; decide

end Chain

/-! ### Horn via AND: generalized arc consistency (unary partial assignments) + AND gluing to the minimum. -/

section Horn

variable {n : ℕ}

/-- a unary family is generalized-arc-consistent: every allowed value is supported, inside the family, by
  a tuple of every constraint whose scope contains the variable. -/
def IsGAC {Γ : LangS} (I : List (Con Γ n)) (D : Fin n → Bool → Prop) : Prop :=
  ∀ c ∈ I, ∀ i a, D (c.emb i) a → ∃ r, c.R.2 r = true ∧ r i = a ∧ ∀ j, D (c.emb j) (r j)

def GACof {Γ : LangS} (I : List (Con Γ n)) : Fin n → Bool → Prop := fun u a =>
  ∃ D, IsGAC I D ∧ D u a

theorem gacOf_isGAC {Γ : LangS} (I : List (Con Γ n)) : IsGAC I (GACof I) := by
  rintro c hc i a ⟨D, hD, h⟩
  obtain ⟨r, hr, h1, h2⟩ := hD c hc i a h
  exact ⟨r, hr, h1, fun j => ⟨D, hD, h2 j⟩⟩

/-- the AND-glued assignment: the minimum of every (nonempty) domain. -/
def GluedH {Γ : LangS} (I : List (Con Γ n)) : Set (Fin n → Bool) :=
  {t | (∀ c ∈ I, ∃ r, c.R.2 r = true) ∧ (∀ u, GACof I u (t u)) ∧ ∀ u, GACof I u false → t u = false}

def EntryH (Γ : LangS) (I : List (Con Γ n)) : Set (Fin n → Bool) := {t | ClosedS Γ opAnd ∧ t ∈ GluedH I}

/-- AND gluing (any arity): the AND-glued minimum is a solution. -/
theorem entryH_correct (Γ : LangS) (I : List (Con Γ n)) : EntryH Γ I ⊆ SolI I := by
  rintro t ⟨hand, hne, hdom, hmin⟩ c hc
  have hcl : Closed c.R.2 opAnd := hand c.R c.mem
  set s := t ∘ c.emb
  -- a tuple inside the domains lies above s
  have above : ∀ r : Fin c.R.1 → Bool, (∀ j, GACof I (c.emb j) (r j)) → ∀ j, s j = true → r j = true := by
    intro r hr j hj
    cases hrj : r j
    · have := hmin _ (hrj ▸ hr j); simp [s, this] at hj
    · rfl
  have key : ∀ K : Finset (Fin c.R.1), ∃ r, c.R.2 r = true ∧ (∀ j, s j = true → r j = true) ∧
      ∀ i ∈ K, s i = false → r i = false := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      by_cases hw : 0 < c.R.1
      · obtain ⟨r, hr, -, h2⟩ := gacOf_isGAC I c hc ⟨0, hw⟩ (s ⟨0, hw⟩) (hdom _)
        exact ⟨r, hr, above r h2, fun i hi => by simp at hi⟩
      · obtain ⟨r, hr⟩ := hne c hc
        refine ⟨r, hr, fun j => absurd j.2 (by omega), fun i hi => by simp at hi⟩
    | insert i K hiK ih =>
      obtain ⟨r, hr, hab, hK⟩ := ih
      by_cases hsi : s i = false
      · obtain ⟨r', hr', h1, h2⟩ := gacOf_isGAC I c hc i false (hsi ▸ hdom _)
        have := hcl ![r, r'] (fun k => by fin_cases k <;> assumption)
        refine ⟨_, this, fun j hj => ?_, fun i' hi' hs' => ?_⟩
        · show opAnd (fun k => (![r, r'] : Fin 2 → _ → Bool) k j) = true
          simp [opAnd, hab j hj, above r' h2 j hj]
        · show opAnd (fun k => (![r, r'] : Fin 2 → _ → Bool) k i') = false
          rcases Finset.mem_insert.1 hi' with rfl | hi'
          · simp [opAnd, h1]
          · simp [opAnd, hK i' hi' hs']
      · exact ⟨r, hr, hab, fun i' hi' hs' => by
          rcases Finset.mem_insert.1 hi' with rfl | hi'
          · exact absurd hs' hsi
          · exact hK i' hi' hs'⟩
  obtain ⟨r, hr, hab, hK⟩ := key Finset.univ
  have : r = s := funext fun j => by
    cases hsj : s j
    · exact hK j (Finset.mem_univ _) hsj
    · exact hab j hsj
  exact this ▸ hr

/-- Horn: in an AND-closed environment, whenever the instance has a solution the entry glues one. -/
theorem entryH_glues_solution {Γ : LangS} (hΓ : ClosedS Γ opAnd) (I : List (Con Γ n))
    (h : (SolI I).Nonempty) : (EntryH Γ I).Nonempty := by
  classical
  obtain ⟨t0, ht0⟩ := h
  have hD : IsGAC I (fun u a => t0 u = a) := fun c hc i a h =>
    ⟨t0 ∘ c.emb, ht0 c hc, h, fun j => rfl⟩
  have h0 : ∀ u, GACof I u (t0 u) := fun u => ⟨_, hD, rfl⟩
  refine ⟨fun u => if GACof I u false then false else true, hΓ, fun c hc => ⟨_, ht0 c hc⟩, fun u => ?_,
    fun u hu => by simp [hu]⟩
  by_cases hu : GACof I u false
  · simp [hu]
  · have : t0 u = true := by
      cases h : t0 u
      · exact absurd (h ▸ h0 u) hu
      · rfl
    simp only [hu, ite_false]; exact this ▸ h0 u

/-- SAT's environment has no AND polymorphism either (AND is not a projection). -/
theorem entryH_empty_of_proj {Γ : LangS} (hΓ : OnlyProjectionsS Γ) (I : List (Con Γ n)) : EntryH Γ I = ∅ := by
  ext t
  simp only [EntryH, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hm
  obtain ⟨i, hi⟩ := hΓ 2 opAnd hm
  have a0 := congrFun hi ![true, false]
  have a1 := congrFun hi ![false, true]
  fin_cases i
  · exact absurd a0 (by decide)
  · exact absurd a1 (by decide)

end Horn


/-! ## DRAFT: the whole environment. All Boolean relations form one big environment; small
  environments are blocks carved out of it (Galois: more relations, fewer polymorphisms). 3-SAT is the big
  environment itself; the uncounted entry is empty there by theorem; completing step 1 there is the step-2 goal. -/

section Whole

variable {n : ℕ}

/-- the big environment: all Boolean relations. -/
def allRelS : LangS := Set.univ

/-- every small environment is a block carved out of the big one. -/
theorem carved (Γ : LangS) : Γ ⊆ allRelS := Set.subset_univ Γ

/-- Galois, monotone: carving (fewer relations) keeps every polymorphism; adding relations only removes them. -/
theorem galois_carve {Γ Δ : LangS} (h : Γ ⊆ Δ) {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : ClosedS Δ f) :
    ClosedS Γ f := fun R hR => hf R (h hR)

/-- a projection preserves every relation. -/
theorem closed_proj {w m : ℕ} (R : (Fin w → Bool) → Bool) (i : Fin m) : Closed R (fun t => t i) :=
  fun ts h => h i

/-- the big environment has only projections. -/
theorem allRelS_onlyProjections : OnlyProjectionsS allRelS :=
  onlyProjectionsS_mono (carved cnfLangS) onlyProjections_cnf

/-- (1a) 3-SAT IS THE BIG ENVIRONMENT (pp-universal): every Boolean relation of every arity is pp-definable from
  3-SAT's relations (with equality). Galois: its polymorphisms are only projections, which preserve everything. -/
theorem threeSAT_ppUniversal {w : ℕ} (R : (Fin w → Bool) → Bool) :
    PPDefinable (⟨2, eqRel2⟩ :: threeSATLang) R :=
  pp_of_pol threeSATLang R fun m f hf => by
    obtain ⟨i, rfl⟩ := onlyProjections_threeSAT m f hf
    exact closed_proj R i

/-- (1b) every presentation of satFormula reaches every relation of the big environment. -/
theorem presents_whole {Γ : LangS} (hΓ : PresentsSat Γ) {w : ℕ} (R : (Fin w → Bool) → Bool) : PPDefS Γ R :=
  ppDefS_of_threeSAT (threeSAT_sub_of_presents hΓ) (threeSAT_ppUniversal R)

/-- a projections-only environment glues only by handing back an input. -/
theorem proj_env_glue {Γ : LangS} (hΓ : OnlyProjectionsS Γ) {m : ℕ} (f : (Fin m → Bool) → Bool)
    (hf : ClosedS Γ f) (ts : Fin m → Fin n → Bool) : ∃ i, applyRound f ts = ts i := by
  obtain ⟨i, rfl⟩ := hΓ m f hf
  exact ⟨i, proj_glues_nothing i ts⟩

/-- (1) WHOLE ENVIRONMENT / NO LOCAL GLUE: for every presentation Γ of satFormula: pp-universal, only
  projections, every polymorphism glues nothing new, and both uncounted entries (majority, AND) are empty. -/
theorem whole_env_no_local_glue {Γ : LangS} (hΓ : PresentsSat Γ) :
    (∀ (w : ℕ) (R : (Fin w → Bool) → Bool), PPDefS Γ R) ∧ OnlyProjectionsS Γ ∧
      (∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS Γ f → ∀ ts : Fin m → Fin n → Bool,
        ∃ i, applyRound f ts = ts i) ∧
      (∀ I : List (Con Γ n), EntryP Γ I = ∅) ∧ (∀ I : List (Con Γ n), EntryH Γ I = ∅) :=
  ⟨fun _ R => presents_whole hΓ R, presents_onlyProjections hΓ,
    fun _ f hf ts => proj_env_glue (presents_onlyProjections hΓ) f hf ts,
    fun I => entryP_sat_presents hΓ I, fun I => entryH_empty_of_proj (presents_onlyProjections hΓ) I⟩

/-- (2) LEAVING LOCALITY IS FORCED in SAT's environment, at EVERY fixed width k: there is an instance and a
  full assignment whose every restriction to ≤ k variables extends to a solution, yet which is not a solution.
  (Instance: the single positive clause of width k+1 over k+1 variables; assignment: all false.) -/
theorem local_k_not_enough (k : ℕ) :
    ∃ (n : ℕ) (I : List (Con cnfLangS n)) (t : Fin n → Bool),
      (∀ K : Finset (Fin n), K.card ≤ k → ∃ s ∈ SolI I, ∀ u ∈ K, s u = t u) ∧ t ∉ SolI I := by
  classical
  refine ⟨k + 1, [⟨⟨k + 1, clauseRel (fun _ => true)⟩, ⟨k + 1, _, rfl⟩, id⟩], fun _ => false, ?_, ?_⟩
  · intro K hK
    obtain ⟨u0, hu0⟩ : ∃ u0, u0 ∉ K := by
      by_contra h
      push_neg at h
      have : (Finset.univ : Finset (Fin (k + 1))) ⊆ K := fun u _ => h u
      have := Finset.card_le_card this
      simp at this; omega
    refine ⟨Function.update (fun _ => false) u0 true, ?_, fun u hu => ?_⟩
    · intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      refine (clauseRel_true_iff _ _).2 ⟨u0, ?_⟩
      simp
    · rw [Function.update_of_ne]; rintro rfl; exact hu0 hu
  · intro h
    have := h _ (List.mem_singleton_self _)
    obtain ⟨j, hj⟩ := (clauseRel_true_iff _ _).1 this
    simp at hj

/-- (3) carved-block side, kept: in a majority-closed block the local construction delivers the solutions. -/
theorem carved_block_delivers {Γ : LangS} (hΓ : ClosedS Γ opMaj) (I : List (Con Γ n)) :
    EntryP Γ I = SolI I := entryP_eq_sol hΓ I

/-- SHORTCUT DICHOTOMY (any environment, any instance): either the environment carries a non-projection
  polymorphism (a carved structure a shortcut may borrow), or it is projections-only and both uncounted
  entries are empty. -/
theorem shortcut_dichotomy (Γ : LangS) (I : List (Con Γ n)) :
    (∃ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS Γ f ∧ ∀ i : Fin m, f ≠ fun t => t i) ∨
      (OnlyProjectionsS Γ ∧ EntryP Γ I = ∅ ∧ EntryH Γ I = ∅) := by
  by_cases h : OnlyProjectionsS Γ
  · exact Or.inr ⟨h, entryP_empty_of_proj h I, entryH_empty_of_proj h I⟩
  · left
    simp only [OnlyProjectionsS, not_forall, not_exists] at h
    obtain ⟨m, f, hf, hne⟩ := h
    exact ⟨m, f, hf, hne⟩

/-- any round reached at the step's data without the second-compression task is the start round. -/
theorem meetRoundD_start {D : DOp} {Γ : LangS} {G S : Set (Fin n → Bool)} {xa kb t0 : (ℕ → ℕ) → ℕ}
    (hR : ¬ SecondCompressionTask xa kb) {i : ℕ} {W : (ℕ → ℕ) → ℕ} (h : MeetRoundD D Γ G S xa kb t0 i W) :
    W = t0 := by
  cases h with
  | start => rfl
  | again _ _ _ h3 _ => exact (hR h3.2).elim

/-- (4) THE LINK. In SAT's (whole) environment, for every per-instance-correct operator, every instance and
  every open goal, delivering the step (partial entry included) is EXACTLY 算完 in the rule loop: the step's
  data hands no second compression and the handed t meets n^k+k. So completing step 1 at the step's data IS
  the step-2 goal (fit into n^k+k); nothing local can stand in for it. -/
theorem step1_is_step2_goal {O : OpX} (hO : CorrectOnInstance O) (I : List (Con cnfLangS n))
    (G S : Set (Fin n → Bool)) (hG : (residual G S).Nonempty) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    DeliveredP O cnfLangS I G S xa kb t0 ↔ ¬ SecondCompressionTask xa kb ∧ meets xa kb t0 := by
  unfold DeliveredP
  rw [start_sat, ← lastMeetAt_iff]
  constructor
  · rintro (⟨i, W, h, hm, hlast⟩ | h)
    · have hR : ¬ SecondCompressionTask xa kb := by
        intro hT
        obtain ⟨t, htG, htS⟩ := hG
        exact hlast _ (.again (fun _ => 0) h hm ⟨⟨t, htG, fun h' => htS (eSet_sat hO S i h')⟩, hT⟩
          (fun f => polyBound_pos _ _))
      have := meetRoundD_start hR h
      subst this
      exact (lastMeetAt_iff _ _ _).2 ⟨hR, hm⟩
    · exact h
  · exact Or.inr

/-- (4') at free n (the target's own data at every step) the goal of completing step 1 in SAT's environment is
  the second compression handed by 命题 A: the step-2 task is present, and delivery means meeting it. -/
theorem step1_goal_free_n {O : OpX} (hO : CorrectOnInstance O) (I : List (Con cnfLangS n))
    (G S : Set (Fin n → Bool)) (hG : (residual G S).Nonempty) (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) :
    SecondCompressionTask (fun f => f 0) (fun _ => k) ∧
      (DeliveredP O cnfLangS I G S (fun f => f 0) (fun _ => k) t0 ↔
        ¬ SecondCompressionTask (fun f => f 0) (fun _ => k) ∧ meets (fun f => f 0) (fun _ => k) t0) :=
  ⟨secondCompressionTask_of_propA k, step1_is_step2_goal hO I G S hG _ _ t0⟩

/-- contrast (carved block): in a majority-closed block the step is delivered EVEN WHEN the second compression
  is handed, by the borrowed structure. -/
theorem carved_delivers_with_task (k : ℕ) (I : List (Con twoLangS n)) :
    SecondCompressionTask (fun f => f 0) (fun _ => k) ∧
      DeliveredP (blindX idD) twoLangS I (SolI I) ∅ (fun f => f 0) (fun _ => k)
        (fun f => stepU (fun f => f 0) (fun _ => k) f) :=
  twoSAT_partial_delivers n k I

/-- (5) the clause is idle on SAT's side: the partial-entry derivation notion COINCIDES with the 
  counted one there (theorem, entry empty), for every instance. -/
theorem clayDerivesE_sat_eq (O : OpX) (I : List (Con cnfLangS n)) (G S : Set (Fin n → Bool))
    (φ : Sentence ℒₒᵣ) : ClayDerivesE O cnfLangS I G S φ ↔ ClayDerivesO O cnfLangS G S φ := by
  unfold ClayDerivesE; rw [start_sat]

/-- (6) THE CHAIN in the whole environment: for every per-instance-correct operator, every instance list read by
  the entry, neither end is derivable (G := solutions of x₀∨x₁∨x₂, S := ∅, n ≥ 3). Only hCon. -/
theorem sat_side_chain_whole (hCon : Entailment.Consistent 𝗣𝗔) (n : ℕ) (hn : 3 ≤ n)
    (O : OpX) (hO : CorrectOnInstance O) (I : List (Con cnfLangS n)) :
    ¬ ClayDerivesE O cnfLangS I (SolI [clauseInst n hn]) ∅ σ_SAT ∧
      ¬ ClayDerivesE O cnfLangS I (SolI [clauseInst n hn]) ∅ (∼σ_SAT) := by
  rw [clayDerivesE_sat_eq, clayDerivesE_sat_eq]
  exact sat_side_chain_counted hCon n hn O hO

end Whole


/-! ## DRAFT: everything counted (no uncounted door), a counted polynomial upper bound for
  majority-closed blocks (2-SAT, all-ones), and the per-step question on 3-SAT. -/

section AllCounted

open Classical

variable {Γ : LangS} {n : ℕ}

/-! ### Step A: the all-counted delivery relation (no entry slot) -/

/-- a counted procedure for the decision target over Γ: its answer and its counted 1-bit step count. -/
structure CProc (Γ : LangS) where
  ans : (n : ℕ) → List (Con Γ n) → Bool
  cost : (n : ℕ) → List (Con Γ n) → ℕ

/-- the target's correctness requirement: the answer is the predicate (the instance has a solution). -/
def CCorrect (P : CProc Γ) : Prop := ∀ (n : ℕ) (I : List (Con Γ n)), P.ans n I = true ↔ (SolI I).Nonempty

/-- the instances handed at the step's data, one per f. -/
abbrev InstFam (Γ : LangS) := (ℕ → ℕ) → Σ n : ℕ, List (Con Γ n)

/-- the instance at f is within the input length at the step's data. -/
def Sized (inst : InstFam Γ) (xa : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ f, (inst f).1 ≤ inputLen (xa f) ∧ (inst f).2.length ≤ inputLen (xa f)

/-- ALL-COUNTED DELIVERY (rule text 1.1–1.3): the answer is correct and ALL its steps are counted within
  n^k+k at the step's data. There is no S ∪ EntryP slot and no x-blind entry: the only output is P's answer. -/
def DeliveredC (P : CProc Γ) (inst : InstFam Γ) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  CCorrect P ∧ meets xa kb (fun f => P.cost (inst f).1 (inst f).2)

/-- every x-dependent output under all-counted delivery is counted: the answer read at every f was produced
  within the counted bound. -/
theorem deliveredC_all_counted {P : CProc Γ} {inst : InstFam Γ} {xa kb : (ℕ → ℕ) → ℕ}
    (h : DeliveredC P inst xa kb) (f : ℕ → ℕ) :
    (P.ans (inst f).1 (inst f).2 = true ↔ (SolI (inst f).2).Nonempty) ∧
      P.cost (inst f).1 (inst f).2 ≤ stepU xa kb f :=
  ⟨h.1 _ _, h.2 f⟩

/-! ### Step B: path consistency as an explicit iteration, its fixed point, the counted bound -/

abbrev Quad (n : ℕ) := Fin n × Fin n × Bool × Bool

/-- the locally read fragments as a finite set. -/
noncomputable def A0 (I : List (Con Γ n)) : Finset (Quad n) :=
  Finset.univ.filter fun q => Frag I q.1 q.2.1 q.2.2.1 q.2.2.2

/-- one pruning pass: keep a fragment iff diagonal-consistent, symmetric, and supported on every third var. -/
noncomputable def prune (A : Finset (Quad n)) : Finset (Quad n) := A.filter fun q =>
  (q.1 = q.2.1 → q.2.2.1 = q.2.2.2) ∧ (q.2.1, q.1, q.2.2.2, q.2.2.1) ∈ A ∧
    ∀ k : Fin n, ∃ c : Bool, (q.1, k, q.2.2.1, c) ∈ A ∧ (q.2.1, k, q.2.2.2, c) ∈ A

noncomputable def iterP (A : Finset (Quad n)) : ℕ → Finset (Quad n)
  | 0 => A
  | j + 1 => prune (iterP A j)

theorem iterP_sub (A : Finset (Quad n)) : ∀ j, iterP A j ⊆ A
  | 0 => le_rfl
  | j + 1 => (Finset.filter_subset _ _).trans (iterP_sub A j)

theorem iterP_stable (A : Finset (Quad n)) :
    ∀ j, prune (iterP A j) = iterP A j ∨ (iterP A j).card + j ≤ A.card
  | 0 => Or.inr (by simp [iterP])
  | j + 1 => by
    rcases iterP_stable A j with h | h
    · left; show prune (prune (iterP A j)) = prune (iterP A j); rw [h, h]
    · by_cases hp : prune (iterP A (j + 1)) = iterP A (j + 1)
      · exact Or.inl hp
      · right
        have hsub : iterP A (j + 1) ⊆ iterP A j := Finset.filter_subset _ _
        have hne : iterP A (j + 1) ≠ iterP A j := by
          intro he; apply hp; show prune (iterP A (j + 1)) = prune (iterP A j); rw [he]
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
        omega

theorem iterP_fixed_after (A : Finset (Quad n)) {j : ℕ} (h : prune (iterP A j) = iterP A j) :
    ∀ i, iterP A (j + i) = iterP A j
  | 0 => rfl
  | i + 1 => by
    show prune (iterP A (j + i)) = iterP A j
    rw [iterP_fixed_after A h i, h]

theorem card_quad : Fintype.card (Quad n) = 4 * n * n := by
  simp [Quad, Fintype.card_prod]; ring

/-- the number of passes: 4n² suffices (each non-final pass removes a fragment). -/
def passes (n : ℕ) : ℕ := 4 * n * n

theorem iterP_fixed (A : Finset (Quad n)) : prune (iterP A (passes n)) = iterP A (passes n) := by
  have hc : A.card ≤ passes n := by
    have := Finset.card_le_univ A; rw [card_quad] at this; exact this
  have hfix : prune (iterP A A.card) = iterP A A.card := by
    rcases iterP_stable A A.card with h | h
    · exact h
    · have : iterP A A.card = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [this]; rfl
  have := iterP_fixed_after A hfix (passes n - A.card)
  rw [Nat.add_sub_cancel' hc] at this
  rw [this]; exact hfix

/-- the (2,3)-family lies inside every pass. -/
theorem fam23_sub_iterP (I : List (Con Γ n)) :
    ∀ j, ∀ q : Quad n, Fam23 I q.1 q.2.1 q.2.2.1 q.2.2.2 → q ∈ iterP (A0 I) j
  | 0 => fun q h => Finset.mem_filter.2 ⟨Finset.mem_univ _, gpcOf_le h⟩
  | j + 1 => fun q h => by
    have hP := gpcOf_pathCons (Frag I)
    refine Finset.mem_filter.2 ⟨fam23_sub_iterP I j q h, hP.diag _ _ _ ∘ fun e => e ▸ h, ?_, fun k => ?_⟩
    · exact fam23_sub_iterP I j (q.2.1, q.1, q.2.2.2, q.2.2.1) (hP.symm _ _ _ _ h)
    · obtain ⟨c, h1, h2⟩ := hP.path _ _ k _ _ h
      exact ⟨c, fam23_sub_iterP I j (q.1, k, q.2.2.1, c) h1, fam23_sub_iterP I j (q.2.1, k, q.2.2.2, c) h2⟩

/-- the final pass computes EXACTLY the (2,3)-consistency family. -/
theorem iterP_eq_fam23 (I : List (Con Γ n)) (q : Quad n) :
    q ∈ iterP (A0 I) (passes n) ↔ Fam23 I q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  refine ⟨fun h => ?_, fam23_sub_iterP I _ q⟩
  set P := iterP (A0 I) (passes n) with hPdef
  have hfix := iterP_fixed (A0 I)
  rw [← hPdef] at hfix
  have mem : ∀ {q : Quad n}, q ∈ P → q ∈ prune P := fun hq => hfix.symm ▸ hq
  refine ⟨fun u w a b => (u, w, a, b) ∈ P, ⟨?_, ?_, ?_⟩, ?_, h⟩
  · intro i j k a b hq
    exact ((Finset.mem_filter.1 (mem hq)).2.2.2 k)
  · intro i j a b hq
    exact (Finset.mem_filter.1 (mem hq)).2.2.1
  · intro i a b hq
    exact (Finset.mem_filter.1 (mem hq)).2.1 rfl
  · intro u w a b hq
    exact (Finset.mem_filter.1 (iterP_sub (A0 I) _ hq)).2

/-- the counted reading cost of one fragment against the instance (each constraint: its 2^w tuples, w+1 bits). -/
def readCost (I : List (Con Γ n)) : ℕ := 4 * n * n * (I.map fun c => 2 ^ c.R.1 * (c.R.1 + 1)).sum

/-- the counted path-consistency procedure: read fragments, 4n² pruning passes (each: 4n² fragments, a
  symmetry check and 2 values × n third variables × 2 bits), then one lookup. -/
noncomputable def pcProc (Γ : LangS) : CProc Γ where
  ans n I := if h : n = 0 then decide (∀ c ∈ I, ∃ r, c.R.2 r = true)
    else decide (∃ a, ((⟨0, Nat.pos_of_ne_zero h⟩ : Fin n), (⟨0, Nat.pos_of_ne_zero h⟩ : Fin n), a, a) ∈
      iterP (A0 I) (passes n))
  cost n I := readCost I + passes n * (4 * n * n * (4 * n + 2)) + 2

/-- correctness in every majority-closed block (Baker–Pixley + majority gluing). -/
theorem pcProc_correct (hΓ : ClosedS Γ opMaj) : CCorrect (pcProc Γ) := by
  intro n I
  by_cases h : n = 0
  · subst h
    simp only [pcProc, dite_true, decide_eq_true_eq]
    constructor
    · intro hc
      refine ⟨Fin.elim0, fun c hc' => ?_⟩
      obtain ⟨r, hr⟩ := hc c hc'
      have : Fin.elim0 ∘ c.emb = r := funext fun j => (c.emb j).elim0
      rw [this]; exact hr
    · rintro ⟨t, ht⟩ c hc
      exact ⟨_, ht c hc⟩
  · simp only [pcProc, h, dite_false, decide_eq_true_eq]
    set i0 : Fin n := ⟨0, Nat.pos_of_ne_zero h⟩
    constructor
    · rintro ⟨a, ha⟩
      have hF : Fam23 I i0 i0 a a := (iterP_eq_fam23 I (i0, i0, a, a)).1 ha
      obtain ⟨t, htt⟩ := glue_full (gpcOf_pathCons (Frag I)) i0 a hF
      have hne : ∀ c ∈ I, ∃ r, c.R.2 r = true := fun c hc => by
        obtain ⟨r, hr, -⟩ := (gpcOf_le hF).2 c hc; exact ⟨r, hr⟩
      exact ⟨t, entryP_correct Γ I ⟨hΓ, hne, htt⟩⟩
    · rintro ⟨t0, ht0⟩
      obtain ⟨hP, hA⟩ := sol_frag I t0 ht0
      exact ⟨t0 i0, (iterP_eq_fam23 I (i0, i0, t0 i0, t0 i0)).2 ⟨_, hP, hA, rfl, rfl⟩⟩

/-- arity ≤ 2 environments: each constraint reads in ≤ 12 counted bits. -/
def Arity2 (Γ : LangS) : Prop := ∀ R ∈ Γ, R.1 ≤ 2

theorem twoLangS_arity2 : Arity2 twoLangS := by
  rintro R ⟨s, rfl⟩; exact le_rfl

theorem onesLangS_arity2 : Arity2 onesLangS := by
  intro R hR; simp only [onesLangS, Set.mem_singleton_iff] at hR; subst hR; decide

theorem readCost_le (hΓ : Arity2 Γ) (I : List (Con Γ n)) : readCost I ≤ 4 * n * n * (12 * I.length) := by
  unfold readCost
  apply Nat.mul_le_mul_left
  have : ∀ x ∈ I.map (fun c : Con Γ n => 2 ^ c.R.1 * (c.R.1 + 1)), x ≤ 12 := by
    simp only [List.mem_map]
    rintro x ⟨c, -, rfl⟩
    have h2 := hΓ c.R c.mem
    interval_cases h : c.R.1 <;> simp [h]
  have := List.sum_le_card_nsmul _ 12 this
  simpa [mul_comm] using this

/-- the polynomial bound: cost ≤ 170·N⁵ for n, m ≤ N, N ≥ 1. -/
theorem pcProc_cost_le (hΓ : Arity2 Γ) (I : List (Con Γ n)) (N : ℕ) (hN : 1 ≤ N) (hn : n ≤ N)
    (hm : I.length ≤ N) : (pcProc Γ).cost n I ≤ 170 * N ^ 5 := by
  have h1 := readCost_le hΓ I
  show readCost I + 4 * n * n * (4 * n * n * (4 * n + 2)) + 2 ≤ 170 * N ^ 5
  have hN3 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right hN (by norm_num)
  have hN0 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN
  have a1 : 4 * n * n * (12 * I.length) ≤ 48 * N ^ 5 := by
    have : n * n * I.length ≤ N ^ 3 := by
      calc n * n * I.length ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hm
        _ = N ^ 3 := by ring
    nlinarith
  have a2 : 4 * n * n * (4 * n * n * (4 * n + 2)) ≤ 120 * N ^ 5 := by
    have hnn : n * n ≤ N * N := Nat.mul_le_mul hn hn
    have h4 : 4 * n + 2 ≤ 6 * N := by omega
    calc 4 * n * n * (4 * n * n * (4 * n + 2)) = 16 * (n * n) * (n * n) * (4 * n + 2) := by ring
      _ ≤ 16 * (N * N) * (N * N) * (6 * N) := by gcongr
      _ = 96 * N ^ 5 := by ring
      _ ≤ 120 * N ^ 5 := by omega
  omega

/-- with the fixed k = 170 the counted cost meets n^k+k at every input length. -/
theorem pcProc_meets (hΓ : Arity2 Γ) (I : List (Con Γ n)) (x : ℕ) (hn : n ≤ inputLen x)
    (hm : I.length ≤ inputLen x) : (pcProc Γ).cost n I ≤ polyBound x 170 := by
  unfold polyBound
  set N := inputLen x
  by_cases hN : N ≤ 1
  · have := pcProc_cost_le hΓ I 1 le_rfl (by omega) (by omega)
    simp at this; omega
  · push_neg at hN
    have hc := pcProc_cost_le hΓ I N (by omega) hn hm
    have h8 : 170 ≤ N ^ 8 := by
      calc 170 ≤ 2 ^ 8 := by norm_num
        _ ≤ N ^ 8 := Nat.pow_le_pow_left hN _
    have : 170 * N ^ 5 ≤ N ^ 170 := by
      calc 170 * N ^ 5 ≤ N ^ 8 * N ^ 5 := Nat.mul_le_mul_right _ h8
        _ = N ^ 13 := by ring
        _ ≤ N ^ 170 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega

/-- STEP B (2-SAT, any sized instance family, ANY step data incl. free n): delivered by counted rounds with
  the fixed k = 170. An algorithm UPPER bound only. -/
theorem twoSAT_deliveredC (inst : InstFam twoLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa) :
    DeliveredC (pcProc twoLangS) inst xa (fun _ => 170) :=
  ⟨pcProc_correct twoLangS_maj, fun f => pcProc_meets twoLangS_arity2 _ _ (hs f).1 (hs f).2⟩

theorem ones_deliveredC (inst : InstFam onesLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa) :
    DeliveredC (pcProc onesLangS) inst xa (fun _ => 170) :=
  ⟨pcProc_correct onesLangS_maj, fun f => pcProc_meets onesLangS_arity2 _ _ (hs f).1 (hs f).2⟩

/-- at free n: the language-blind loop condition (SecondCompressionTask, W free) holds, AND the 2-SAT counted
  procedure delivers. So under all-counted delivery the closing is decided by the procedure's own counted work,
  not by the language-blind loop. -/
theorem free_n_twoSAT_counted (k0 : ℕ) (inst : InstFam twoLangS) (hs : Sized inst (fun f => f 0)) :
    SecondCompressionTask (fun f => f 0) (fun _ => k0) ∧
      DeliveredC (pcProc twoLangS) inst (fun f => f 0) (fun _ => 170) :=
  ⟨secondCompressionTask_of_propA k0, twoSAT_deliveredC inst _ hs⟩

/-- the compression task indexed by a procedure's OWN counted work. -/
def WorkCompression (P : CProc Γ) (inst : InstFam Γ) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ r : ℚ, 0 < r → ∀ N : ℕ, ∃ f, N ≤ inputLen (xa f) ∧
    (polyBound (xa f) (kb f) : ℚ) < r * (P.cost (inst f).1 (inst f).2 : ℚ)

/-- for 2-SAT the work-indexed task does NOT hold: the work-indexed loop is language-sensitive. -/
theorem twoSAT_no_workCompression (inst : InstFam twoLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa) :
    ¬ WorkCompression (pcProc twoLangS) inst xa (fun _ => 170) := by
  intro h
  obtain ⟨f, -, hf⟩ := h 1 one_pos 0
  have := pcProc_meets twoLangS_arity2 (inst f).2 (xa f) (hs f).1 (hs f).2
  have : ((pcProc twoLangS).cost (inst f).1 (inst f).2 : ℚ) ≤ (polyBound (xa f) 170 : ℚ) := by exact_mod_cast this
  linarith

/-- white-box n: a correct counted procedure (exhaustive) exists, and at a single closed instance some fixed k
  fits its counted steps. -/
noncomputable def bruteProc (Γ : LangS) : CProc Γ where
  ans _ I := decide (SolI I).Nonempty
  cost n I := 2 ^ n * (I.length + 1)

theorem bruteProc_correct (Γ : LangS) : CCorrect (bruteProc Γ) := fun _ _ => by simp [bruteProc]

theorem whitebox_deliveredC (Γ : LangS) (n x : ℕ) (I : List (Con Γ n)) :
    ∃ k, DeliveredC (bruteProc Γ) (fun _ => ⟨n, I⟩) (fun _ => x) (fun _ => k) :=
  ⟨(bruteProc Γ).cost n I, bruteProc_correct Γ, fun _ => by
    show (bruteProc Γ).cost n I ≤ polyBound x ((bruteProc Γ).cost n I)
    unfold polyBound; omega⟩

/-! ### Step C: the per-step question on 3-SAT -/

/-- (C1) x-BLIND counted steps glue only by polymorphisms: in every presentation of satFormula an admissible
  (x-blind, correct) step adds nothing (Galois). -/
theorem blind_step_adds_nothing {D : DOp} (hD : Admissible D) {Γ : LangS} (hΓ : PresentsSat Γ)
    (T : Set (Fin n → Bool)) : D Γ n T ⊆ T := admissible_sat hD hΓ T

/-- polymorphism gluing in SAT's environment from no partial results yields nothing. -/
theorem pol_glue_from_empty {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : ClosedS cnfLangS f)
    (ts : Fin m → Fin n → Bool) (hts : ∀ i, ts i ∈ (∅ : Set (Fin n → Bool))) : False := by
  obtain ⟨i, -⟩ := onlyProjections_cnf m f hf
  exact hts i

/-- (C2) TRAP WITNESS: an x-READING correct step produces from nothing a full assignment that no polymorphism
  gluing can produce. So "every counted step glues only by polymorphisms" is false for x-reading steps; it is a
  theorem only for x-blind steps (C1). -/
theorem xreading_step_not_pol (n : ℕ) (hn : 3 ≤ n) :
    (fun _ => true) ∈ solX cnfLangS n [clauseInst n hn] ∅ ∧ CorrectOnInstance solX ∧
      ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS cnfLangS f → ∀ ts : Fin m → Fin n → Bool,
        (∀ i, ts i ∈ (∅ : Set (Fin n → Bool))) → False :=
  ⟨Or.inr (allTrue_sol n hn), solX_correct, fun _ f hf ts hts => pol_glue_from_empty f hf ts hts⟩

/-- NAE check: not-all-equal is closed under negation (a non-projection polymorphism) but not under majority:
  the B-procedure's correctness theorem does not apply to it, and a "projections only" criterion would not
  cover it either. -/
def naeRel3 : (Fin 3 → Bool) → Bool := fun t => !((t 0 == t 1) && (t 1 == t 2))
def opNeg1 : (Fin 1 → Bool) → Bool := fun t => !t 0

theorem nae_check : Closed naeRel3 opNeg1 ∧ ¬ Closed naeRel3 opMaj ∧ ∀ i : Fin 1, opNeg1 ≠ fun t => t i := by
  refine ⟨by decide, by decide, fun i h => ?_⟩
  have := congrFun h ![true]
  fin_cases i; revert this; decide

/-- the all-counted derivation notion: at each delivery step some correct counted procedure delivers the
  sized instances at the step's data (no entry slot). -/
def ClayStepsC (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∀ inst : InstFam Γ, Sized inst (exsData &m (Rew.bShift (w 1)) τ).1 →
            ∃ P : CProc Γ, DeliveredC P inst (exsData &m (Rew.bShift (w 1)) τ).1
              (exsData &m (Rew.bShift (w 1)) τ).2.1) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∀ inst : InstFam Γ, Sized inst (targetData (w 0)).1 →
            ∃ P : CProc Γ, DeliveredC P inst (targetData (w 0)).1 (targetData (w 0)).2.1)

def ClayDerivesC (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsC Γ q.val

theorem clayDerivesC_verum (Γ : LangS) : ClayDerivesC Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- in a 2-SAT block every delivery step's requirement is met by the counted procedure (k = 170). -/
theorem twoSAT_step_requirement (xa : (ℕ → ℕ) → ℕ) (inst : InstFam twoLangS) (hs : Sized inst xa) :
    ∃ P : CProc twoLangS, DeliveredC P inst xa (fun _ => 170) := ⟨_, twoSAT_deliveredC inst xa hs⟩

end AllCounted


/-! ## DRAFT: under the all-counted encoding, the counted target at free n is the second
  compression task; wiring that task into the rule loop, checked honestly. No judgment of P's cost is made. -/

section TaskLoop

variable {Γ : LangS}

/-- (1) BRIDGE (all-counted, SAT's whole environment): at free-n step data, for every counted process P and every
  sized instance family: (a) no uncounted door contributes (both entries are empty, theorem); (b) the target hands
  the second compression (命题 A); (c) delivering is exactly: P is correct and P's whole task fits into n^k+k,
  i.e. completing step 1 = the step-2 goal. -/
theorem counted_target_is_task (k : ℕ) (P : CProc cnfLangS) (inst : InstFam cnfLangS) :
    (∀ (n : ℕ) (I : List (Con cnfLangS n)), EntryP cnfLangS I = ∅ ∧ EntryH cnfLangS I = ∅) ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k) ∧
      (DeliveredC P inst (fun f => f 0) (fun _ => k) ↔
        CCorrect P ∧ ∀ f, P.cost (inst f).1 (inst f).2 ≤ polyBound (f 0) k) :=
  ⟨fun _ I => ⟨entryP_empty_of_proj onlyProjections_cnf I, entryH_empty_of_proj onlyProjections_cnf I⟩,
    secondCompressionTask_of_propA k, Iff.rfl⟩

/-- the same for every presentation of satFormula (entries empty by theorem). -/
theorem counted_target_is_task_presents {Γ : LangS} (hΓ : PresentsSat Γ) (k : ℕ) (P : CProc Γ)
    (inst : InstFam Γ) :
    (∀ (n : ℕ) (I : List (Con Γ n)), EntryP Γ I = ∅ ∧ EntryH Γ I = ∅) ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k) ∧
      (DeliveredC P inst (fun f => f 0) (fun _ => k) ↔
        CCorrect P ∧ ∀ f, P.cost (inst f).1 (inst f).2 ≤ polyBound (f 0) k) :=
  ⟨fun _ I => ⟨entryP_sat_presents hΓ I, entryH_empty_of_proj (presents_onlyProjections hΓ) I⟩,
    secondCompressionTask_of_propA k, Iff.rfl⟩

/-- (2a) the rule loop has no last round at free n (from 命题 A via the task; no operator, no cost). -/
theorem loop_free_n (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) : ¬ lastMeetAt (fun f => f 0) (fun _ => k) t0 :=
  counted_loop_data_only (secondCompressionTask_of_propA k)

/-- (2b) NON-EMPTINESS (be5ab56 check): the same loop HAS a last round at every closed white-box data within
  the bound; so its no-last-round at free n is not a constructor-always-exists artefact. -/
theorem loop_closes_whitebox (x k t : ℕ) (ht : t ≤ polyBound x k) :
    lastMeetAt (fun _ => x) (fun _ => k) (fun _ => t) :=
  (lastMeetAt_iff _ _ _).2 ⟨not_secondCompressionTask_closed x k, fun _ => ht⟩

/-- (2c) HONESTY CHECK on the task as encoded: since W is existentially chosen, SecondCompressionTask is exactly
  "the input length is unbounded along the data (at the same k)". The no-last-round is driven by the target's
  unbounded n range alone; W in the encoding is not tied to any computation amount. -/
theorem secondCompressionTask_iff_unbounded (xa kb : (ℕ → ℕ) → ℕ) :
    SecondCompressionTask xa kb ↔ ∀ (g : ℕ → ℕ) (N : ℕ), ∃ f, kb f = kb g ∧ N ≤ inputLen (xa f) := by
  constructor
  · intro h g N
    obtain ⟨f, W, h1, h2, -⟩ := h g 1 one_pos N
    exact ⟨f, h1, h2⟩
  · intro h g r hr N
    obtain ⟨f, h1, h2⟩ := h g N
    refine ⟨f, ⌈((polyBound (xa f) (kb g) : ℚ) + 1) / r⌉₊, h1, h2, ?_⟩
    have hc := Nat.le_ceil (((polyBound (xa f) (kb g) : ℚ) + 1) / r)
    rw [div_le_iff₀ hr] at hc
    linarith [mul_comm r (⌈((polyBound (xa f) (kb g) : ℚ) + 1) / r⌉₊ : ℚ)]

/-- (3a) WIRING CHECK, carved side: at free n the loop has no last round AND 2-SAT's counted process delivers.
  So "no last round ⇒ not delivered" is FALSE under the all-counted encoding (it would overblock 2-SAT). -/
theorem loop_does_not_block_counted (k0 : ℕ) (inst : InstFam twoLangS) (hs : Sized inst (fun f => f 0))
    (t0 : (ℕ → ℕ) → ℕ) :
    ¬ lastMeetAt (fun f => f 0) (fun _ => k0) t0 ∧
      DeliveredC (pcProc twoLangS) inst (fun f => f 0) (fun _ => 170) :=
  ⟨loop_free_n k0 t0, twoSAT_deliveredC inst _ hs⟩

theorem trivial_sized (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) :
    Sized (fun _ => (⟨0, []⟩ : Σ n : ℕ, List (Con Γ n))) xa := fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- (3b) WIRING CHECK, SAT side (diagnostic; asserts neither side): wiring "the loop's no-last-round blocks every
  counted delivery" on cnfLangS at free n is logically the same statement as "no correct counted process fits
  at free n". This is why the wiring stops here. -/
theorem wiring_is_process_statement (k0 : ℕ) :
    (∀ (P : CProc cnfLangS) (inst : InstFam cnfLangS), Sized inst (fun f => f 0) →
        ∀ t0, ¬ lastMeetAt (fun f => f 0) (fun _ => k0) t0 → ¬ DeliveredC P inst (fun f => f 0) (fun _ => k0)) ↔
      (∀ (P : CProc cnfLangS) (inst : InstFam cnfLangS), Sized inst (fun f => f 0) → CCorrect P →
        ¬ meets (fun f => f 0) (fun _ => k0) (fun f => P.cost (inst f).1 (inst f).2)) := by
  constructor
  · intro h P inst hs hc hm
    exact h P inst hs (fun _ => 0) (loop_free_n k0 _) ⟨hc, hm⟩
  · intro h P inst hs _ _ ⟨hc, hm⟩
    exact h P inst hs hc hm

end TaskLoop


/-! ## DRAFT: the projection interface. Swallowing every relation by ∃-projection of a 3-CNF and
  "polymorphisms are only projections" are one Galois fact; a target-derived W; the endpoint re-examined. -/

section Projection

/-! ### (1) every Boolean relation is the projection of a 3-CNF relation (explicit auxiliaries) -/

abbrev SLit (V : Type) := V × Bool

def ClauseSat {V : Type} (σ : V → Bool) (c : List (SLit V)) : Prop := ∃ l ∈ c, σ l.1 = l.2

/-- auxiliary variables: s(u, j) = "the excluded tuple u is already left by the first j coordinates". -/
abbrev AuxV (w : ℕ) := (Fin w → Bool) × Fin (w + 1)

/-- the 3-clauses hiding one excluded tuple u: ¬s(u,0); s(u,w); ¬s(u,j+1) ∨ s(u,j) ∨ (x_j ≠ u_j). -/
def clausesOf {w : ℕ} (u : Fin w → Bool) : List (List (SLit (Fin w ⊕ AuxV w))) :=
  [[(Sum.inr (u, 0), false)], [(Sum.inr (u, Fin.last w), true)]] ++
    (List.finRange w).map fun j =>
      [(Sum.inr (u, j.succ), false), (Sum.inr (u, j.castSucc), true), (Sum.inl j, !u j)]

/-- the 3-CNF swallowing R: the clauses of every excluded tuple. -/
noncomputable def swallow {w : ℕ} (R : (Fin w → Bool) → Bool) : List (List (SLit (Fin w ⊕ AuxV w))) :=
  ((Finset.univ.filter fun u => R u = false).toList).flatMap clausesOf

theorem swallow_width {w : ℕ} (R : (Fin w → Bool) → Bool) : ∀ c ∈ swallow R, c.length ≤ 3 := by
  intro c hc
  obtain ⟨u, -, hc⟩ := List.mem_flatMap.1 hc
  simp only [clausesOf, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl) | ⟨j, rfl⟩ <;> simp

theorem clausesOf_length {w : ℕ} (u : Fin w → Bool) : (clausesOf u).length = w + 2 := by
  simp [clausesOf]

/-- explicit counts: at most 2^w·(w+2) clauses; exactly 2^w·(w+1) auxiliary variables. -/
theorem swallow_counts {w : ℕ} (R : (Fin w → Bool) → Bool) :
    (swallow R).length ≤ 2 ^ w * (w + 2) ∧ Fintype.card (AuxV w) = 2 ^ w * (w + 1) := by
  refine ⟨?_, by simp [AuxV, Fintype.card_prod]⟩
  unfold swallow
  rw [List.length_flatMap]
  have : ((Finset.univ.filter fun u : Fin w → Bool => R u = false).toList.map
      (fun u => (clausesOf u).length)) =
      ((Finset.univ.filter fun u : Fin w → Bool => R u = false).toList.map (fun _ => w + 2)) := by
    congr 1; funext u; exact clausesOf_length u
  rw [this, List.map_const', List.sum_replicate, Finset.length_toList, smul_eq_mul]
  have hc := Finset.card_le_univ (Finset.univ.filter fun u : Fin w → Bool => R u = false)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  exact Nat.mul_le_mul_right _ hc

/-- SWALLOWING: R is exactly the projection (∃ over the auxiliaries) of its 3-CNF. -/
theorem swallow_spec {w : ℕ} (R : (Fin w → Bool) → Bool) (x : Fin w → Bool) :
    R x = true ↔ ∃ y : AuxV w → Bool, ∀ c ∈ swallow R, ClauseSat (Sum.elim x y) c := by
  classical
  constructor
  · intro hx
    refine ⟨fun p => decide (∃ i : Fin w, i.val < p.2.val ∧ x i ≠ p.1 i), fun c hc => ?_⟩
    obtain ⟨u, hu, hc⟩ := List.mem_flatMap.1 hc
    have hRu : R u = false := by simpa using hu
    have hne : ∃ i, x i ≠ u i := by
      by_contra h; push_neg at h
      have : x = u := funext h
      rw [this, hRu] at hx; exact Bool.false_ne_true hx
    simp only [clausesOf, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and,
      List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl) | ⟨j, rfl⟩
    · exact ⟨_, List.mem_singleton_self _, decide_eq_false (by rintro ⟨i, h, -⟩; exact absurd h (Nat.not_lt_zero _))⟩
    · obtain ⟨i, hi⟩ := hne
      exact ⟨_, List.mem_singleton_self _, decide_eq_true ⟨i, i.2, hi⟩⟩
    · by_cases hxj : x j = u j
      · by_cases hs : ∃ i : Fin w, i.val < j.val + 1 ∧ x i ≠ u i
        · obtain ⟨i, hi1, hi2⟩ := hs
          have : i.val < j.val := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi1 with h | h
            · exact h
            · exact absurd (Fin.ext h ▸ hxj) hi2
          exact ⟨(Sum.inr (u, j.castSucc), true), by simp, decide_eq_true ⟨i, this, hi2⟩⟩
        · push_neg at hs
          exact ⟨(Sum.inr (u, j.succ), false), by simp, decide_eq_false (by rintro ⟨i, h1, h2⟩; exact h2 (hs i h1))⟩
      · exact ⟨(Sum.inl j, !u j), by simp, by
          show x j = !u j
          cases h1 : x j <;> cases h2 : u j <;> simp_all⟩
  · rintro ⟨y, hy⟩
    by_contra hR
    have hRx : R x = false := by simpa using hR
    have hmem : ∀ c ∈ clausesOf x, ClauseSat (Sum.elim x y) c := fun c hc =>
      hy c (List.mem_flatMap.2 ⟨x, by simpa using hRx, hc⟩)
    have h0 := hmem [(Sum.inr (x, 0), false)] (by simp [clausesOf])
    have hlast := hmem [(Sum.inr (x, Fin.last w), true)] (by simp [clausesOf])
    have hmid : ∀ j : Fin w, ClauseSat (Sum.elim x y)
        [(Sum.inr (x, j.succ), false), (Sum.inr (x, j.castSucc), true), (Sum.inl j, !x j)] :=
      fun j => hmem _ (by simp [clausesOf])
    have key : ∀ j (hj : j ≤ w), y (x, ⟨j, by omega⟩) = false := by
      intro j
      induction j with
      | zero => intro _; obtain ⟨l, hl, h⟩ := h0; simp at hl; subst hl; simpa using h
      | succ j ih =>
        intro hj
        obtain ⟨l, hl, h⟩ := hmid ⟨j, by omega⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · simpa using h
        · have := ih (by omega); simp at h
          exact absurd (h.symm.trans this) (by decide)
        · simp at h
    obtain ⟨l, hl, h⟩ := hlast
    simp at hl; subst hl
    have := key w le_rfl
    simp at h
    rw [show Fin.last w = (⟨w, by omega⟩ : Fin (w + 1)) from rfl] at h
    rw [this] at h; exact Bool.false_ne_true h

/-- (1') THE GALOIS PAIR: polymorphisms only projections ⟺ every relation is pp-definable (∧ + ∃-projection). -/
theorem galois_pair (L : Lang) :
    OnlyProjections L ↔ ∀ (w : ℕ) (R : (Fin w → Bool) → Bool), PPDefinable (⟨2, eqRel2⟩ :: L) R := by
  classical
  constructor
  · intro hL w R
    exact pp_of_pol L R fun m f hf => by obtain ⟨i, rfl⟩ := hL m f hf; exact closed_proj R i
  · intro h m f hf
    let e := Fintype.equivFin (Fin m → Bool)
    let R : (Fin (Fintype.card (Fin m → Bool)) → Bool) → Bool :=
      fun t => decide (∃ i : Fin m, t = fun c => (e.symm c) i)
    have hcl : Closed R f := (galois_inv_pol L R).1 (h _ R) m f hf
    have h1 := hcl (fun i c => (e.symm c) i) (fun i => decide_eq_true ⟨i, rfl⟩)
    obtain ⟨i, hi⟩ := of_decide_eq_true h1
    refine ⟨i, funext fun v => ?_⟩
    have := congrFun hi (e v)
    simpa using this

/-- 3-SAT's side of the pair. -/
theorem threeSAT_galois_pair :
    OnlyProjections threeSATLang ∧
      ∀ (w : ℕ) (R : (Fin w → Bool) → Bool), PPDefinable (⟨2, eqRel2⟩ :: threeSATLang) R :=
  ⟨onlyProjections_threeSAT, (galois_pair _).1 onlyProjections_threeSAT⟩

/-! ### (2) a target-derived W -/

/-- the compression task with a GIVEN W (no existential W). -/
def TaskW (xa kb W : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ (g : ℕ → ℕ) (r : ℚ), 0 < r → ∀ N : ℕ, ∃ f, kb f = kb g ∧ N ≤ inputLen (xa f) ∧
    (polyBound (xa f) (kb g) : ℚ) < r * (W f : ℚ)

theorem taskW_task {xa kb W : (ℕ → ℕ) → ℕ} (h : TaskW xa kb W) : SecondCompressionTask xa kb := by
  intro g r hr N
  obtain ⟨f, h1, h2, h3⟩ := h g r hr N
  exact ⟨f, W f, h1, h2, h3⟩

/-- the target side: the step-1 target ∃σ hides the whole assignment space of the n variables by projection;
  its size is 2^n. -/
theorem projected_space (n : ℕ) {Γ : LangS} (I : List (Con Γ n)) :
    ((SolI I).Nonempty ↔ ∃ σ : Fin n → Bool, σ ∈ SolI I) ∧ Fintype.card (Fin n → Bool) = 2 ^ n :=
  ⟨Iff.rfl, by simp⟩

/-- W bound to the target: the size of the projected-away assignment space at the step's input length. -/
def projW (xa : (ℕ → ℕ) → ℕ) : (ℕ → ℕ) → ℕ := fun f => 2 ^ inputLen (xa f)

theorem exp_dom (k : ℕ) (r : ℚ) (hr : 0 < r) :
    ∃ M, ∀ m ≥ M, ((m ^ k + k : ℕ) : ℚ) < r * ((2 ^ m : ℕ) : ℚ) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have hr' : (0 : ℝ) < (r : ℝ) / (k + 1) := div_pos (by exact_mod_cast hr) (by positivity)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hr'))
  refine ⟨max M 1, fun m hm => ?_⟩
  have h1 := hM m (le_of_max_le_left hm)
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have h2pos : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_lt_div_iff₀ h2pos (by positivity)] at h1
  have hk : ((m ^ k + k : ℕ) : ℝ) ≤ (k + 1) * (m : ℝ) ^ k := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
    push_cast; nlinarith
  have : ((m ^ k + k : ℕ) : ℝ) < (r : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
    push_cast at hk ⊢; nlinarith
  exact_mod_cast this

/-- (2) the task holds with the TARGET-DERIVED W at free n (命题 A supplies the unbounded n range). W is no
  longer existentially free. -/
theorem projW_task (k : ℕ) : TaskW (fun f => f 0) (fun _ => k) (projW (fun f => f 0)) := by
  intro g r hr N
  obtain ⟨M, hM⟩ := exp_dom k r hr
  obtain ⟨f, -, hf⟩ := (secondCompressionTask_iff_unbounded _ _).1 (secondCompressionTask_of_propA k) g (max N M)
  refine ⟨f, rfl, le_of_max_le_left hf, ?_⟩
  have := hM _ (le_of_max_le_right hf)
  unfold polyBound projW
  exact_mod_cast this

/-! ### (3) the endpoint re-examined -/

/-- the target-derived W is the same at 2-SAT's free-n data (the data does not depend on the language), and
  2-SAT's counted process delivers there. So the target-derived task binds no process's counted work. -/
theorem projW_does_not_bind (k0 : ℕ) (inst : InstFam twoLangS) (hs : Sized inst (fun f => f 0)) :
    TaskW (fun f => f 0) (fun _ => k0) (projW (fun f => f 0)) ∧
      DeliveredC (pcProc twoLangS) inst (fun f => f 0) (fun _ => 170) :=
  ⟨projW_task k0, twoSAT_deliveredC inst _ hs⟩

/-- the wiring with the target-derived task is STILL the same process statement (diagnostic; asserts neither). -/
theorem wiring_projW (k0 : ℕ) :
    (∀ (P : CProc cnfLangS) (inst : InstFam cnfLangS), Sized inst (fun f => f 0) →
        TaskW (fun f => f 0) (fun _ => k0) (projW (fun f => f 0)) →
        ¬ DeliveredC P inst (fun f => f 0) (fun _ => k0)) ↔
      (∀ (P : CProc cnfLangS) (inst : InstFam cnfLangS), Sized inst (fun f => f 0) → CCorrect P →
        ¬ meets (fun f => f 0) (fun _ => k0) (fun f => P.cost (inst f).1 (inst f).2)) := by
  constructor
  · intro h P inst hs hc hm
    exact h P inst hs (projW_task k0) ⟨hc, hm⟩
  · intro h P inst hs _ ⟨hc, hm⟩
    exact h P inst hs hc hm

end Projection


/-! ## DRAFT: direct reading is projection access; the read/solution bridge checked; a delivery
  condition "the compression process reaches its last round"; the loop keyed on task AND n. -/

section ReadProj

open Classical

/-! ### (1) a counted 1-bit read is a coordinate projection; decision trees of reads -/

/-- processes built from 1-bit reads (rule 1.1): read coordinate a, branch. -/
inductive DTree (α : Type) where
  | leaf : Bool → DTree α
  | read : α → DTree α → DTree α → DTree α

def DTree.eval {α : Type} : DTree α → (α → Bool) → Bool
  | .leaf b, _ => b
  | .read a t0 t1, x => if x a then t1.eval x else t0.eval x

/-- (1) one counted read of bit a IS the coordinate projection π_a (and π_a preserves every relation). -/
theorem read_is_projection {α : Type} (a : α) (x : α → Bool) :
    (DTree.read a (.leaf false) (.leaf true)).eval x = (fun t : α → Bool => t a) x := by
  simp only [DTree.eval]; cases x a <;> rfl

/-- reads reach EVERY function of the instance bits (finite coordinate set). -/
theorem dtree_complete {α : Type} [Fintype α] (g : (α → Bool) → Bool) : ∃ T : DTree α, ∀ x, T.eval x = g x := by
  have key : ∀ S : Finset α, ∀ g : (α → Bool) → Bool,
      (∀ x y, (∀ a ∈ S, x a = y a) → g x = g y) → ∃ T : DTree α, ∀ x, T.eval x = g x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g hg
      exact ⟨.leaf (g fun _ => false), fun x => (hg x _ (by simp)).symm⟩
    | insert a S ha ih =>
      intro g hg
      have hb : ∀ b : Bool, ∀ x y, (∀ c ∈ S, x c = y c) →
          g (Function.update x a b) = g (Function.update y a b) := by
        intro b x y hxy
        apply hg
        intro c hc
        by_cases hca : c = a
        · subst hca; simp
        · rw [Function.update_of_ne hca, Function.update_of_ne hca]
          exact hxy c ((Finset.mem_insert.1 hc).resolve_left hca)
      obtain ⟨T0, h0⟩ := ih _ (hb false)
      obtain ⟨T1, h1⟩ := ih _ (hb true)
      refine ⟨.read a T0 T1, fun x => ?_⟩
      simp only [DTree.eval]
      cases hx : x a
      · have e : Function.update x a false = x := by
          funext c; by_cases hca : c = a
          · subst hca; simp [hx]
          · simp [Function.update_of_ne hca]
        simp only [Bool.false_eq_true, if_false, h0, e]
      · have e : Function.update x a true = x := by
          funext c; by_cases hca : c = a
          · subst hca; simp [hx]
          · simp [Function.update_of_ne hca]
        simp only [if_true, h1, e]
  exact key Finset.univ g (fun x y h => by congr 1; funext a; exact h a (Finset.mem_univ a))

/-! ### (2) the bridge, checked: read-built output is NOT controlled by Pol (counterexample) -/

/-- instance bits for width-n CNF over n variables: bit u = "assignment u is excluded by a clause". -/
noncomputable def instB {n : ℕ} (b : (Fin n → Bool) → Bool) : List (Con cnfLangS n) :=
  ((Finset.univ.filter fun u => b u = true).toList).map fun u =>
    ⟨⟨n, clauseRel (fun j => !u j)⟩, ⟨n, _, rfl⟩, id⟩

theorem solI_instB {n : ℕ} (b : (Fin n → Bool) → Bool) (t : Fin n → Bool) : t ∈ SolI (instB b) ↔ b t = false := by
  simp only [SolI, instB, Set.mem_setOf_eq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    by_contra ht
    have hbt : b t = true := by simpa using ht
    obtain ⟨j, hj⟩ := (clauseRel_true_iff _ _).1 (h t hbt)
    cases htj : t j <;> simp [htj] at hj
  · intro ht u hu
    refine (clauseRel_true_iff _ _).2 ?_
    by_contra hne
    push_neg at hne
    have : t = u := funext fun j => by
      have := hne j
      cases htj : t j <;> cases huj : u j <;> simp_all
    subst this; rw [ht] at hu; exact Bool.false_ne_true hu

/-- the read-built solver: from the instance bits, write a non-excluded assignment. -/
noncomputable def solB {n : ℕ} (b : (Fin n → Bool) → Bool) : Fin n → Bool :=
  if h : ∃ t, b t = false then h.choose else fun _ => false

/-- (2) COUNTEREXAMPLE TO THE BRIDGE: every output coordinate of solB is a process of 1-bit reads of the
  instance; solB writes a solution whenever one exists; yet in SAT's environment no polymorphism combination of
  given solutions produces anything from no solutions. Projection-reads act on INSTANCE coordinates (where they
  reach every function), Pol constrains x-blind combination of SOLUTION coordinates: the two do not coincide. -/
theorem read_bridge_counterexample (n : ℕ) :
    (∀ j : Fin n, ∃ T : DTree (Fin n → Bool), ∀ b, T.eval b = solB b j) ∧
      (∀ b : (Fin n → Bool) → Bool, (SolI (instB b)).Nonempty → solB b ∈ SolI (instB b)) ∧
      (∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS cnfLangS f → ∀ ts : Fin m → Fin n → Bool,
        (∀ i, ts i ∈ (∅ : Set (Fin n → Bool))) → False) := by
  refine ⟨fun j => dtree_complete (fun b => solB b j), fun b ⟨t, ht⟩ => ?_,
    fun _ f hf ts hts => pol_glue_from_empty f hf ts hts⟩
  have h : ∃ t, b t = false := ⟨t, (solI_instB b t).1 ht⟩
  rw [solI_instB]; unfold solB; rw [dif_pos h]; exact h.choose_spec

/-! ### (3) delivery = the compression process reaches its last round -/

variable {Γ : LangS}

/-- the compression rounds of a counted process: compression of time does not remove 1-bit steps (1.1), so a
  further round hands back the SAME work while it does not fit the fixed limit. -/
inductive RoundC (P : CProc Γ) (inst : InstFam Γ) (xa kb : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : RoundC P inst xa kb 0 (fun f => P.cost (inst f).1 (inst f).2)
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} : RoundC P inst xa kb i W → ¬ meets xa kb W → RoundC P inst xa kb (i + 1) W

def LastRoundC (P : CProc Γ) (inst : InstFam Γ) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, RoundC P inst xa kb i W ∧ meets xa kb W ∧ ∀ W', ¬ RoundC P inst xa kb (i + 1) W'

theorem roundC_work {P : CProc Γ} {inst : InstFam Γ} {xa kb : (ℕ → ℕ) → ℕ} :
    ∀ {i W}, RoundC P inst xa kb i W → W = fun f => P.cost (inst f).1 (inst f).2
  | _, _, .start => rfl
  | _, _, .again h _ => roundC_work h

/-- (3a) the compression process reaches its last round ⟺ the counted cost fits n^k+k (rule text). -/
theorem lastRoundC_iff (P : CProc Γ) (inst : InstFam Γ) (xa kb : (ℕ → ℕ) → ℕ) :
    LastRoundC P inst xa kb ↔ meets xa kb (fun f => P.cost (inst f).1 (inst f).2) := by
  constructor
  · rintro ⟨i, W, h, hm, -⟩
    rwa [roundC_work h] at hm
  · intro hm
    refine ⟨0, _, .start, hm, fun W' h => ?_⟩
    cases h with
    | again h' hn => exact hn (by rw [roundC_work h']; exact hm)

/-- (3b) on a white-box n it is exactly cost-fit at that single input. -/
theorem lastRoundC_whitebox (P : CProc Γ) (n x k : ℕ) (I : List (Con Γ n)) :
    LastRoundC P (fun _ => ⟨n, I⟩) (fun _ => x) (fun _ => k) ↔ P.cost n I ≤ polyBound x k := by
  rw [lastRoundC_iff]; exact ⟨fun h => h id, fun h _ => h⟩

/-- (3c) 2-SAT reaches its last round at round 0 (k = 170), at any step data including free n. -/
theorem twoSAT_lastRound (inst : InstFam twoLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa) :
    LastRoundC (pcProc twoLangS) inst xa (fun _ => 170) :=
  (lastRoundC_iff _ _ _ _).2 (twoSAT_deliveredC inst xa hs).2

/-- (3d) at free n on cnfLangS this delivery condition is the process statement again (diagnostic). -/
theorem lastRound_is_process_statement (k0 : ℕ) :
    (∀ (P : CProc cnfLangS) (inst : InstFam cnfLangS), Sized inst (fun f => f 0) → CCorrect P →
        ¬ LastRoundC P inst (fun f => f 0) (fun _ => k0)) ↔
      (∀ (P : CProc cnfLangS) (inst : InstFam cnfLangS), Sized inst (fun f => f 0) → CCorrect P →
        ¬ meets (fun f => f 0) (fun _ => k0) (fun f => P.cost (inst f).1 (inst f).2)) := by
  simp only [lastRoundC_iff]

/-! ### (4): the no-last-round loop keyed on TASK and n -/

/-- the second-compression predicate keyed on the environment's structure AND the n range: no carved structure
  (projections only) and the step's data hand the compression (free / unbounded n, 命题 A). -/
def SC2 (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) : Prop := OnlyProjectionsS Γ ∧ SecondCompressionTask xa kb

theorem sc2_threeSAT_free (k : ℕ) : SC2 cnfLangS (fun f => f 0) (fun _ => k) :=
  ⟨onlyProjections_cnf, secondCompressionTask_of_propA k⟩

/-- 3-SAT at a white-box n (e.g. n = 1): no second compression (theorem). -/
theorem sc2_threeSAT_whitebox (x k : ℕ) : ¬ SC2 cnfLangS (fun _ => x) (fun _ => k) :=
  fun h => not_secondCompressionTask_closed x k h.2

/-- 2-SAT never has a second compression, at any n (majority is a non-projection polymorphism). -/
theorem sc2_twoSAT (xa kb : (ℕ → ℕ) → ℕ) : ¬ SC2 twoLangS xa kb := by
  intro h
  obtain ⟨i, hi⟩ := h.1 3 opMaj twoLangS_maj
  obtain ⟨t, ht⟩ := opMaj_not_proj i
  exact ht (congrFun hi t)

/-- the task-keyed loop: a further round exists only while the task is a second compression. -/
inductive MeetRoundT (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundT Γ xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundT Γ xa kb t0 i W → meets xa kb W → SC2 Γ xa kb → (∀ f, j f < stepU xa kb f) →
      MeetRoundT Γ xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def LastT (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundT Γ xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundT Γ xa kb t0 (i + 1) W'

theorem lastT_iff (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : LastT Γ xa kb t0 ↔ ¬ SC2 Γ xa kb ∧ meets xa kb t0 := by
  constructor
  · rintro ⟨i, W, h, hm, hlast⟩
    have hS : ¬ SC2 Γ xa kb := fun hS =>
      hlast _ (.again (fun _ => 0) h hm hS (fun f => polyBound_pos _ _))
    refine ⟨hS, ?_⟩
    cases h with
    | start => exact hm
    | again _ _ _ hS' _ => exact (hS hS').elim
  · rintro ⟨hS, hm⟩
    refine ⟨0, t0, .start, hm, fun W' h => ?_⟩
    cases h with
    | again _ _ _ hS' _ => exact hS hS'

/-- task-keyed delivery: correct, counted cost fits, and the task loop reaches its last round. -/
def DeliveredT (P : CProc Γ) (inst : InstFam Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  DeliveredC P inst xa kb ∧ LastT Γ xa kb t0

/-- NOT definitionally empty / not blocking white-box: 3-SAT at a single white-box n delivers (exhaustive,
  some fixed k), and there the condition is exactly cost-fit. -/
theorem threeSAT_whitebox_deliveredT (n x : ℕ) (I : List (Con cnfLangS n)) :
    ∃ k, DeliveredT (bruteProc cnfLangS) (fun _ => ⟨n, I⟩) (fun _ => x) (fun _ => k)
      (fun _ => (bruteProc cnfLangS).cost n I) := by
  obtain ⟨k, hk⟩ := whitebox_deliveredC cnfLangS n x I
  exact ⟨k, hk, (lastT_iff _ _ _ _).2 ⟨sc2_threeSAT_whitebox x k, hk.2⟩⟩

theorem deliveredT_whitebox_iff (P : CProc Γ) (n x k : ℕ) (I : List (Con Γ n)) (t : ℕ) (ht : t ≤ polyBound x k) :
    DeliveredT P (fun _ => ⟨n, I⟩) (fun _ => x) (fun _ => k) (fun _ => t) ↔
      CCorrect P ∧ P.cost n I ≤ polyBound x k := by
  constructor
  · rintro ⟨⟨hc, hm⟩, -⟩; exact ⟨hc, hm id⟩
  · rintro ⟨hc, hm⟩
    refine ⟨⟨hc, fun _ => hm⟩, ?_⟩
    by_cases hS : SC2 Γ (fun _ => x) (fun _ => k)
    · exact absurd hS.2 (not_secondCompressionTask_closed x k)
    · exact (lastT_iff _ _ _ _).2 ⟨hS, fun _ => ht⟩

/-- 2-SAT delivers under the task-keyed loop at any data including free n (k = 170). -/
theorem twoSAT_deliveredT (inst : InstFam twoLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa)
    (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets xa (fun _ => 170) t0) :
    DeliveredT (pcProc twoLangS) inst xa (fun _ => 170) t0 :=
  ⟨twoSAT_deliveredC inst xa hs, (lastT_iff _ _ _ _).2 ⟨sc2_twoSAT _ _, ht0⟩⟩

/-- all-ones likewise (majority-closed, never a second compression). -/
theorem sc2_ones (xa kb : (ℕ → ℕ) → ℕ) : ¬ SC2 onesLangS xa kb := by
  intro h
  obtain ⟨i, hi⟩ := h.1 3 opMaj onesLangS_maj
  obtain ⟨t, ht⟩ := opMaj_not_proj i
  exact ht (congrFun hi t)

/-- 3-SAT at free n: the task loop has no last round (from 命题 A and the projection structure). -/
theorem threeSAT_free_noLast (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) : ¬ LastT cnfLangS (fun f => f 0) (fun _ => k) t0 :=
  fun h => ((lastT_iff _ _ _ _).1 h).1 (sc2_threeSAT_free k)

/-- (4') THE HONEST CHECK: at free n on cnfLangS the task-keyed delivery blocks EVERY process, including any
  correct one whose counted cost fits; so it coincides with the rule-text delivery (correct + cost fits) at free n
  exactly when no correct counted process fits. The loop keyed on (projections only ∧ free n) therefore carries
  the stopped sentence; it is not derived from the cost rule. (diagnostic; asserts neither side) -/
theorem taskLoop_vs_ruleText (k0 : ℕ) :
    (∀ (P : CProc cnfLangS) (inst : InstFam cnfLangS) (t0 : (ℕ → ℕ) → ℕ),
        ¬ DeliveredT P inst (fun f => f 0) (fun _ => k0) t0) ∧
      ((∀ (P : CProc cnfLangS) (inst : InstFam cnfLangS) (t0 : (ℕ → ℕ) → ℕ), Sized inst (fun f => f 0) →
          (DeliveredT P inst (fun f => f 0) (fun _ => k0) t0 ↔ DeliveredC P inst (fun f => f 0) (fun _ => k0))) ↔
        (∀ (P : CProc cnfLangS) (inst : InstFam cnfLangS), Sized inst (fun f => f 0) → CCorrect P →
          ¬ meets (fun f => f 0) (fun _ => k0) (fun f => P.cost (inst f).1 (inst f).2))) := by
  refine ⟨fun P inst t0 h => threeSAT_free_noLast k0 t0 h.2, ?_⟩
  constructor
  · intro h P inst hs hc hm
    exact threeSAT_free_noLast k0 (fun _ => 0) ((h P inst _ hs).2 ⟨hc, hm⟩).2
  · intro h P inst t0 hs
    exact ⟨fun hd => hd.1, fun hd => absurd hd.2 (h P inst hs hd.1)⟩

/-! ### (5) the SAT chain under the task-keyed all-counted encoding (rests on the task loop; see (4')) -/

def ClayStepsTK (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (P : CProc Γ) (inst : InstFam Γ), DeliveredT P inst (exsData &m (Rew.bShift (w 1)) τ).1
            (exsData &m (Rew.bShift (w 1)) τ).2.1 (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (P : CProc Γ) (inst : InstFam Γ), DeliveredT P inst (targetData (w 0)).1 (targetData (w 0)).2.1
            (targetData (w 0)).2.2)

def ClayDerivesTK (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsTK Γ q.val

theorem sat_side_chain_task (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesTK cnfLangS σ_SAT ∧ ¬ ClayDerivesTK cnfLangS (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    obtain ⟨P, inst, -, hL⟩ := hE Δ w m τ h0 d hd
    exact ((lastT_iff _ _ _ _).1 hL).1 ⟨onlyProjections_cnf, secondCompressionTask_exs m (w 1) τ hk⟩
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    obtain ⟨P, inst, -, hL⟩ := hT Δ w x d hd
    exact ((lastT_iff _ _ _ _).1 hL).1 ⟨onlyProjections_cnf, secondCompressionTask_target (w 0)⟩

theorem clayDerivesTK_verum (Γ : LangS) : ClayDerivesTK Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

end ReadProj


/-! ## DRAFT part 1: the second-compression predicate keyed on Schaefer's six (NAE fix). -/

section Schaefer

/-- the environment has none of Schaefer's six polymorphisms. -/
def NoSchaefer (Γ : LangS) : Prop :=
  ¬ ClosedS Γ op0 ∧ ¬ ClosedS Γ op1 ∧ ¬ ClosedS Γ opAnd ∧ ¬ ClosedS Γ opOr ∧ ¬ ClosedS Γ opMaj ∧
    ¬ ClosedS Γ opMin

/-- second compression keyed on the task (no Schaefer structure) AND on n (unbounded range, 命题 A). -/
def SC2S (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) : Prop := NoSchaefer Γ ∧ SecondCompressionTask xa kb

theorem op0_np : ∀ i : Fin 1, ∃ t, op0 t ≠ t i := by unfold op0; decide
theorem op1_np : ∀ i : Fin 1, ∃ t, op1 t ≠ t i := by unfold op1; decide
theorem opAnd_np : ∀ i : Fin 2, ∃ t, opAnd t ≠ t i := by unfold opAnd; decide
theorem opOr_np : ∀ i : Fin 2, ∃ t, opOr t ≠ t i := by unfold opOr; decide
theorem opMin_np : ∀ i : Fin 3, ∃ t, opMin t ≠ t i := by unfold opMin; decide

theorem noSchaefer_of_only {Γ : LangS} (h : OnlyProjectionsS Γ) : NoSchaefer Γ :=
  ⟨fun hc => not_closed_of_only h _ op0_np hc, fun hc => not_closed_of_only h _ op1_np hc,
    fun hc => not_closed_of_only h _ opAnd_np hc, fun hc => not_closed_of_only h _ opOr_np hc,
    fun hc => not_closed_of_only h _ opMaj_not_proj hc, fun hc => not_closed_of_only h _ opMin_np hc⟩

theorem noSchaefer_cnf : NoSchaefer cnfLangS := noSchaefer_of_only onlyProjections_cnf

theorem noSchaefer_presents {Γ : LangS} (hΓ : PresentsSat Γ) : NoSchaefer Γ :=
  noSchaefer_of_only (presents_onlyProjections hΓ)

theorem closedS_nae_iff {m : ℕ} (f : (Fin m → Bool) → Bool) : ClosedS naeLangS f ↔ Closed naeRel f :=
  ⟨fun h => h _ rfl, fun h R hR => by rw [hR]; exact h⟩

/-- NAE has negation (not a projection) but NONE of the six. -/
theorem noSchaefer_nae : NoSchaefer naeLangS := by
  simp only [NoSchaefer, closedS_nae_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Closed naeRel <;>
    simp only [op0, op1, opAnd, opOr, opMaj, opMin] <;> decide

/-- the carved environments (each with one of the six). -/
def hornLangS : LangS := {R | R.1 ≤ 3 ∧ Closed R.2 opAnd}
def dualHornLangS : LangS := {R | R.1 ≤ 3 ∧ Closed R.2 opOr}
def zerosLangS : LangS := {⟨1, fun t => !t 0⟩}

/-- bit as an element of GF(2). -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

/-- parity relation of arity w: the bits sum to b over GF(2). -/
def parRel (w : ℕ) (b : Bool) : (Fin w → Bool) → Bool := fun t => decide ((∑ j, bz (t j)) = bz b)

def xorLangS : LangS := {R | R.1 ≤ 3 ∧ ∃ b, R.2 = parRel R.1 b}

theorem bz_xor (a b : Bool) : bz (xor a b) = bz a + bz b := by
  cases a <;> cases b <;> simp [bz] <;> decide

theorem bz_min (a b c : Bool) : bz (opMin ![a, b, c]) = bz a + bz b + bz c := by
  simp only [opMin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, bz_xor]

theorem horn_and : ClosedS hornLangS opAnd := fun _ hR => hR.2
theorem dualHorn_or : ClosedS dualHornLangS opOr := fun _ hR => hR.2
theorem zeros_op0 : ClosedS zerosLangS op0 := by
  intro R hR; simp only [zerosLangS, Set.mem_singleton_iff] at hR; subst hR
  unfold Closed op0; decide
theorem ones_op1 : ClosedS onesLangS op1 := by
  intro R hR; simp only [onesLangS, Set.mem_singleton_iff] at hR; subst hR
  unfold Closed op1; decide

theorem xorL_min : ClosedS xorLangS opMin := by
  rintro R ⟨-, b, hb⟩ ts hts
  rw [hb] at hts ⊢
  simp only [parRel, decide_eq_true_eq] at hts ⊢
  have : ∀ j, bz (opMin fun i => ts i j) = bz (ts 0 j) + bz (ts 1 j) + bz (ts 2 j) := by
    intro j
    have e : (fun i => ts i j) = ![ts 0 j, ts 1 j, ts 2 j] := by funext i; fin_cases i <;> rfl
    rw [e, bz_min]
  simp only [this, Finset.sum_add_distrib, hts 0, hts 1, hts 2]
  cases b <;> simp [bz] <;> decide

theorem twoSAT_noSC2S (xa kb : (ℕ → ℕ) → ℕ) : ¬ SC2S twoLangS xa kb := fun h => h.1.2.2.2.2.1 twoLangS_maj
theorem horn_noSC2S (xa kb : (ℕ → ℕ) → ℕ) : ¬ SC2S hornLangS xa kb := fun h => h.1.2.2.1 horn_and
theorem dualHorn_noSC2S (xa kb : (ℕ → ℕ) → ℕ) : ¬ SC2S dualHornLangS xa kb := fun h => h.1.2.2.2.1 dualHorn_or
theorem xor_noSC2S (xa kb : (ℕ → ℕ) → ℕ) : ¬ SC2S xorLangS xa kb := fun h => h.1.2.2.2.2.2 xorL_min
theorem ones_noSC2S (xa kb : (ℕ → ℕ) → ℕ) : ¬ SC2S onesLangS xa kb := fun h => h.1.2.1 ones_op1
theorem zeros_noSC2S (xa kb : (ℕ → ℕ) → ℕ) : ¬ SC2S zerosLangS xa kb := fun h => h.1.1 zeros_op0

theorem sc2S_free {Γ : LangS} (h : NoSchaefer Γ) (k : ℕ) : SC2S Γ (fun f => f 0) (fun _ => k) :=
  ⟨h, secondCompressionTask_of_propA k⟩

theorem sc2S_whitebox (Γ : LangS) (x k : ℕ) : ¬ SC2S Γ (fun _ => x) (fun _ => k) :=
  fun h => not_secondCompressionTask_closed x k h.2

/-- the Schaefer-keyed loop. -/
inductive MeetRoundSch (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundSch Γ xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundSch Γ xa kb t0 i W → meets xa kb W → SC2S Γ xa kb → (∀ f, j f < stepU xa kb f) →
      MeetRoundSch Γ xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def LastSch (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundSch Γ xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundSch Γ xa kb t0 (i + 1) W'

theorem lastSch_iff (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : LastSch Γ xa kb t0 ↔ ¬ SC2S Γ xa kb ∧ meets xa kb t0 := by
  constructor
  · rintro ⟨i, W, h, hm, hlast⟩
    have hS : ¬ SC2S Γ xa kb := fun hS =>
      hlast _ (.again (fun _ => 0) h hm hS (fun f => polyBound_pos _ _))
    refine ⟨hS, ?_⟩
    cases h with
    | start => exact hm
    | again _ _ _ hS' _ => exact (hS hS').elim
  · rintro ⟨hS, hm⟩
    refine ⟨0, t0, .start, hm, fun W' h => ?_⟩
    cases h with
    | again _ _ _ hS' _ => exact hS hS'

def DeliveredSch {Γ : LangS} (P : CProc Γ) (inst : InstFam Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  DeliveredC P inst xa kb ∧ LastSch Γ xa kb t0

/-- NAE is BLOCKED at free n (not let through). -/
theorem nae_blocked_free (k : ℕ) (P : CProc naeLangS) (inst : InstFam naeLangS) (t0 : (ℕ → ℕ) → ℕ) :
    ¬ DeliveredSch P inst (fun f => f 0) (fun _ => k) t0 :=
  fun h => ((lastSch_iff _ _ _ _).1 h.2).1 (sc2S_free noSchaefer_nae k)

theorem threeSAT_blocked_free (k : ℕ) (P : CProc cnfLangS) (inst : InstFam cnfLangS) (t0 : (ℕ → ℕ) → ℕ) :
    ¬ DeliveredSch P inst (fun f => f 0) (fun _ => k) t0 :=
  fun h => ((lastSch_iff _ _ _ _).1 h.2).1 (sc2S_free noSchaefer_cnf k)

/-- white-box n (incl. n = 1): every environment (NAE, 3-SAT) delivers by the exhaustive counted process. -/
theorem whitebox_deliveredS (Γ : LangS) (n x : ℕ) (I : List (Con Γ n)) :
    ∃ k, DeliveredSch (bruteProc Γ) (fun _ => ⟨n, I⟩) (fun _ => x) (fun _ => k)
      (fun _ => (bruteProc Γ).cost n I) := by
  obtain ⟨k, hk⟩ := whitebox_deliveredC Γ n x I
  exact ⟨k, hk, (lastSch_iff _ _ _ _).2 ⟨sc2S_whitebox Γ x k, hk.2⟩⟩

/-- on white-box n the Schaefer-keyed delivery is exactly correctness + cost-fit (rule text). -/
theorem deliveredS_whitebox_iff {Γ : LangS} (P : CProc Γ) (n x k : ℕ) (I : List (Con Γ n)) (t : ℕ)
    (ht : t ≤ polyBound x k) :
    DeliveredSch P (fun _ => ⟨n, I⟩) (fun _ => x) (fun _ => k) (fun _ => t) ↔
      CCorrect P ∧ P.cost n I ≤ polyBound x k := by
  constructor
  · rintro ⟨⟨hc, hm⟩, -⟩; exact ⟨hc, hm id⟩
  · rintro ⟨hc, hm⟩
    exact ⟨⟨hc, fun _ => hm⟩, (lastSch_iff _ _ _ _).2 ⟨sc2S_whitebox Γ x k, fun _ => ht⟩⟩

/-- carved blocks never enter the loop: delivery = correctness + cost-fit at every data. -/
theorem deliveredS_carved {Γ : LangS} (hΓ : ¬ NoSchaefer Γ) (P : CProc Γ) (inst : InstFam Γ)
    (xa kb t0 : (ℕ → ℕ) → ℕ) (ht0 : meets xa kb t0) :
    DeliveredSch P inst xa kb t0 ↔ DeliveredC P inst xa kb :=
  ⟨fun h => h.1, fun h => ⟨h, (lastSch_iff _ _ _ _).2 ⟨fun hS => hΓ hS.1, ht0⟩⟩⟩

theorem twoSAT_deliveredS (inst : InstFam twoLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa)
    (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets xa (fun _ => 170) t0) :
    DeliveredSch (pcProc twoLangS) inst xa (fun _ => 170) t0 :=
  ⟨twoSAT_deliveredC inst xa hs, (lastSch_iff _ _ _ _).2 ⟨twoSAT_noSC2S _ _, ht0⟩⟩

theorem ones_deliveredS (inst : InstFam onesLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa)
    (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets xa (fun _ => 170) t0) :
    DeliveredSch (pcProc onesLangS) inst xa (fun _ => 170) t0 :=
  ⟨ones_deliveredC inst xa hs, (lastSch_iff _ _ _ _).2 ⟨ones_noSC2S _ _, ht0⟩⟩

def ClayStepsSch (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (P : CProc Γ) (inst : InstFam Γ), DeliveredSch P inst (exsData &m (Rew.bShift (w 1)) τ).1
            (exsData &m (Rew.bShift (w 1)) τ).2.1 (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (P : CProc Γ) (inst : InstFam Γ), DeliveredSch P inst (targetData (w 0)).1 (targetData (w 0)).2.1
            (targetData (w 0)).2.2)

def ClayDerivesSch (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsSch Γ q.val

/-- THE CHAIN, Schaefer-keyed, for every environment without the six (3-SAT, every presentation of satFormula,
  NAE): neither end derivable. Only hCon. -/
theorem sat_side_chain_schaefer (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : NoSchaefer Γ) :
    ¬ ClayDerivesSch Γ σ_SAT ∧ ¬ ClayDerivesSch Γ (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    obtain ⟨P, inst, -, hL⟩ := hE Δ w m τ h0 d hd
    exact ((lastSch_iff _ _ _ _).1 hL).1 ⟨hΓ, secondCompressionTask_exs m (w 1) τ hk⟩
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    obtain ⟨P, inst, -, hL⟩ := hT Δ w x d hd
    exact ((lastSch_iff _ _ _ _).1 hL).1 ⟨hΓ, secondCompressionTask_target (w 0)⟩

theorem sat_side_chain_schaefer_cnf (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesSch cnfLangS σ_SAT ∧ ¬ ClayDerivesSch cnfLangS (∼σ_SAT) :=
  sat_side_chain_schaefer hCon noSchaefer_cnf

theorem clayDerivesSch_verum (Γ : LangS) : ClayDerivesSch Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

end Schaefer


/-! ## DRAFT part 2: Horn counted delivery (generalized arc consistency + AND gluing to the least
  solution), decision target (the Clay 1-bit answer). -/

section Horn

open Classical

variable {Γ : LangS} {n : ℕ}

noncomputable def iterG {β : Type} (pr : Finset β → Finset β) (A : Finset β) : ℕ → Finset β
  | 0 => A
  | j + 1 => pr (iterG pr A j)

theorem iterG_sub {β : Type} (pr : Finset β → Finset β) (hpr : ∀ A, pr A ⊆ A) (A : Finset β) :
    ∀ j, iterG pr A j ⊆ A
  | 0 => le_rfl
  | j + 1 => (hpr _).trans (iterG_sub pr hpr A j)

theorem iterG_stable {β : Type} (pr : Finset β → Finset β) (hpr : ∀ A, pr A ⊆ A) (A : Finset β) :
    ∀ j, pr (iterG pr A j) = iterG pr A j ∨ (iterG pr A j).card + j ≤ A.card
  | 0 => Or.inr (by simp [iterG])
  | j + 1 => by
    rcases iterG_stable pr hpr A j with h | h
    · left; show pr (pr (iterG pr A j)) = pr (iterG pr A j); rw [h, h]
    · by_cases hp : pr (iterG pr A (j + 1)) = iterG pr A (j + 1)
      · exact Or.inl hp
      · right
        have hsub : iterG pr A (j + 1) ⊆ iterG pr A j := hpr _
        have hne : iterG pr A (j + 1) ≠ iterG pr A j := by
          intro he; apply hp; show pr (iterG pr A (j + 1)) = pr (iterG pr A j); rw [he]
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
        omega

theorem iterG_fixed_after {β : Type} (pr : Finset β → Finset β) (A : Finset β) {j : ℕ}
    (h : pr (iterG pr A j) = iterG pr A j) : ∀ i, iterG pr A (j + i) = iterG pr A j
  | 0 => rfl
  | i + 1 => by
    show pr (iterG pr A (j + i)) = iterG pr A j
    rw [iterG_fixed_after pr A h i, h]

theorem iterG_fixed {β : Type} (pr : Finset β → Finset β) (hpr : ∀ A, pr A ⊆ A) (A : Finset β) (M : ℕ)
    (hM : A.card ≤ M) : pr (iterG pr A M) = iterG pr A M := by
  have hfix : pr (iterG pr A A.card) = iterG pr A A.card := by
    rcases iterG_stable pr hpr A A.card with h | h
    · exact h
    · have : iterG pr A A.card = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [this]; exact Finset.subset_empty.1 (hpr ∅)
  have := iterG_fixed_after pr A hfix (M - A.card)
  rw [Nat.add_sub_cancel' hM] at this
  rw [this]; exact hfix

/-- one GAC pass: keep a value iff every constraint whose scope meets it supports it inside the domains. -/
noncomputable def pruneG (I : List (Con Γ n)) (D : Finset (Fin n × Bool)) : Finset (Fin n × Bool) :=
  D.filter fun q => ∀ c ∈ I, ∀ i, c.emb i = q.1 → ∃ r, c.R.2 r = true ∧ r i = q.2 ∧ ∀ j, (c.emb j, r j) ∈ D

theorem pruneG_sub (I : List (Con Γ n)) (D : Finset (Fin n × Bool)) : pruneG I D ⊆ D := Finset.filter_subset _ _

noncomputable def gacStar (I : List (Con Γ n)) : Finset (Fin n × Bool) := iterG (pruneG I) Finset.univ (2 * n)

theorem gacOf_sub_iter (I : List (Con Γ n)) : ∀ j, ∀ q : Fin n × Bool, GACof I q.1 q.2 →
    q ∈ iterG (pruneG I) Finset.univ j
  | 0 => fun _ _ => Finset.mem_univ _
  | j + 1 => fun q hq => by
    refine Finset.mem_filter.2 ⟨gacOf_sub_iter I j q hq, fun c hc i hi => ?_⟩
    obtain ⟨r, hr, h1, h2⟩ := gacOf_isGAC I c hc i q.2 (hi ▸ hq)
    exact ⟨r, hr, h1, fun j' => gacOf_sub_iter I j _ (h2 j')⟩

/-- the 2n-th pass computes EXACTLY the greatest GAC family. -/
theorem gacStar_iff (I : List (Con Γ n)) (q : Fin n × Bool) : q ∈ gacStar I ↔ GACof I q.1 q.2 := by
  refine ⟨fun h => ?_, gacOf_sub_iter I _ q⟩
  have hfix : pruneG I (gacStar I) = gacStar I :=
    iterG_fixed _ (pruneG_sub I) _ _ (by simp [Finset.card_univ, Fintype.card_prod]; omega)
  refine ⟨fun u a => (u, a) ∈ gacStar I, fun c hc i a hq => ?_, h⟩
  have := (Finset.mem_filter.1 (hfix.symm ▸ hq : (c.emb i, a) ∈ pruneG I (gacStar I))).2 c hc i rfl
  exact this

/-- correctness in every AND-closed environment: satisfiable ⟺ constraints readable ∧ every GAC domain nonempty. -/
theorem horn_decision (hΓ : ClosedS Γ opAnd) (I : List (Con Γ n)) :
    (SolI I).Nonempty ↔ (∀ c ∈ I, ∃ r, c.R.2 r = true) ∧ ∀ u, ∃ a, GACof I u a := by
  constructor
  · rintro ⟨t0, ht0⟩
    have hD : IsGAC I (fun u a => t0 u = a) := fun c hc i a h => ⟨t0 ∘ c.emb, ht0 c hc, h, fun j => rfl⟩
    exact ⟨fun c hc => ⟨_, ht0 c hc⟩, fun u => ⟨t0 u, _, hD, rfl⟩⟩
  · rintro ⟨hne, hdom⟩
    refine ⟨fun u => if GACof I u false then false else true, entryH_correct Γ I ⟨hΓ, hne, fun u => ?_,
      fun u hu => by simp [hu]⟩⟩
    by_cases hu : GACof I u false
    · simp [hu]
    · obtain ⟨a, ha⟩ := hdom u
      cases a
      · exact absurd ha hu
      · simp only [hu, ite_false]; exact ha

/-- the counted Horn process: 2n GAC passes (each: 2n values × per constraint (w+1)²·2^w checks), then the
  domain check and the readability check. -/
noncomputable def hornProc (Γ : LangS) : CProc Γ where
  ans n I := decide ((∀ c ∈ I, ∃ r, c.R.2 r = true) ∧ ∀ u, ∃ a, (u, a) ∈ gacStar I)
  cost n I := 2 * n * (2 * n * (I.map fun c => (c.R.1 + 1) * (c.R.1 + 1) * 2 ^ c.R.1).sum) + 2 * n +
    (I.map fun c => 2 ^ c.R.1).sum + 2

theorem hornProc_correct (hΓ : ClosedS Γ opAnd) : CCorrect (hornProc Γ) := by
  intro n I
  simp only [hornProc, decide_eq_true_eq, gacStar_iff]
  exact (horn_decision hΓ I).symm

def Arity3 (Γ : LangS) : Prop := ∀ R ∈ Γ, R.1 ≤ 3

theorem hornLangS_arity3 : Arity3 hornLangS := fun _ hR => hR.1

theorem sum_le_of_arity3 (hΓ : Arity3 Γ) (I : List (Con Γ n)) (g : ℕ → ℕ) (hg : ∀ w ≤ 3, g w ≤ 128) :
    (I.map fun c => g c.R.1).sum ≤ 128 * I.length := by
  have : ∀ x ∈ I.map (fun c : Con Γ n => g c.R.1), x ≤ 128 := by
    simp only [List.mem_map]
    rintro x ⟨c, -, rfl⟩
    exact hg _ (hΓ c.R c.mem)
  have := List.sum_le_card_nsmul _ 128 this
  simpa [mul_comm] using this

theorem hornProc_cost_le (hΓ : Arity3 Γ) (I : List (Con Γ n)) (N : ℕ) (hN : 1 ≤ N) (hn : n ≤ N)
    (hm : I.length ≤ N) : (hornProc Γ).cost n I ≤ 644 * N ^ 3 := by
  have h1 := sum_le_of_arity3 hΓ I (fun w => (w + 1) * (w + 1) * 2 ^ w) (by
    intro w hw; interval_cases w <;> norm_num)
  have h2 := sum_le_of_arity3 hΓ I (fun w => 2 ^ w) (by
    intro w hw; interval_cases w <;> norm_num)
  show 2 * n * (2 * n * (I.map fun c => (c.R.1 + 1) * (c.R.1 + 1) * 2 ^ c.R.1).sum) + 2 * n +
    (I.map fun c => 2 ^ c.R.1).sum + 2 ≤ 644 * N ^ 3
  have hN3 : N ≤ N ^ 3 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 3 := Nat.pow_le_pow_right hN (by norm_num)
  have hN1 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN
  have a1 : 2 * n * (2 * n * (I.map fun c => (c.R.1 + 1) * (c.R.1 + 1) * 2 ^ c.R.1).sum) ≤ 512 * N ^ 3 := by
    calc 2 * n * (2 * n * (I.map fun c => (c.R.1 + 1) * (c.R.1 + 1) * 2 ^ c.R.1).sum)
        ≤ 2 * N * (2 * N * (128 * N)) := by gcongr; exact h1.trans (by omega)
      _ = 512 * N ^ 3 := by ring
  omega

theorem hornProc_meets (hΓ : Arity3 Γ) (I : List (Con Γ n)) (x : ℕ) (hn : n ≤ inputLen x)
    (hm : I.length ≤ inputLen x) : (hornProc Γ).cost n I ≤ polyBound x 644 := by
  unfold polyBound
  set N := inputLen x
  by_cases hN : N ≤ 1
  · have := hornProc_cost_le hΓ I 1 le_rfl (by omega) (by omega)
    simp at this; omega
  · push_neg at hN
    have hc := hornProc_cost_le hΓ I N (by omega) hn hm
    have h10 : 644 ≤ N ^ 10 := by
      calc 644 ≤ 2 ^ 10 := by norm_num
        _ ≤ N ^ 10 := Nat.pow_le_pow_left hN _
    have : 644 * N ^ 3 ≤ N ^ 644 := by
      calc 644 * N ^ 3 ≤ N ^ 10 * N ^ 3 := Nat.mul_le_mul_right _ h10
        _ = N ^ 13 := by ring
        _ ≤ N ^ 644 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega

/-- HORN delivers by counted rounds at ANY step data incl. free n, fixed k = 644 (decision target). -/
theorem horn_deliveredC (inst : InstFam hornLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa) :
    DeliveredC (hornProc hornLangS) inst xa (fun _ => 644) :=
  ⟨hornProc_correct horn_and, fun f => hornProc_meets hornLangS_arity3 _ _ (hs f).1 (hs f).2⟩

theorem horn_deliveredSch (inst : InstFam hornLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa)
    (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets xa (fun _ => 644) t0) :
    DeliveredSch (hornProc hornLangS) inst xa (fun _ => 644) t0 :=
  ⟨horn_deliveredC inst xa hs, (lastSch_iff _ _ _ _).2 ⟨horn_noSC2S _ _, ht0⟩⟩

/-- Horn 3-clauses are in the Horn environment. -/
theorem horn3_mem (s : Fin 3 → Bool) (hs : posCount s ≤ 1) : (⟨3, clauseRel s⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ hornLangS :=
  ⟨le_rfl, horn3_and s hs⟩

end Horn


/-! ## DRAFT part 3: XOR counted delivery (Gaussian elimination over GF(2)), decision target. -/

section Xor

open Classical

variable {n : ℕ}

/-- a linear equation over GF(2): the variables in S sum to b. -/
abbrev Eqn (n : ℕ) := Finset (Fin n) × Bool

def eqSat (x : Fin n → Bool) (e : Eqn n) : Prop := (∑ i ∈ e.1, bz (x i)) = bz e.2

theorem zmod2_add_self : ∀ z : ZMod 2, z + z = 0 := by decide
theorem zmod2_hit : ∀ z : ZMod 2, ∃ v : Bool, bz v = z := by decide

theorem sum_symmDiff (A B : Finset (Fin n)) (g : Fin n → ZMod 2) :
    ∑ i ∈ symmDiff A B, g i = ∑ i ∈ A, g i + ∑ i ∈ B, g i := by
  have h : ∀ t : Finset (Fin n), ∑ i ∈ t, g i = ∑ i, if i ∈ t then g i else 0 := fun t => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, h A, h B, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [Finset.mem_symmDiff, ha, hb, zmod2_add_self]

/-- one elimination stage: pivot on the least variable of the first non-empty equation. -/
noncomputable def gElim : List (Eqn n) → Bool
  | [] => true
  | e :: rest =>
    if h : e.1 = ∅ then (if e.2 then false else gElim rest)
    else gElim (rest.map fun e' =>
      if e.1.min' (Finset.nonempty_iff_ne_empty.2 h) ∈ e'.1 then (symmDiff e'.1 e.1, xor e'.2 e.2) else e')
termination_by l => l.length
decreasing_by all_goals simp

theorem gElim_spec : ∀ (k : ℕ) (l : List (Eqn n)), l.length = k →
    (gElim l = true ↔ ∃ x : Fin n → Bool, ∀ e ∈ l, eqSat x e) := by
  intro k
  induction k with
  | zero =>
    intro l hl
    rw [List.length_eq_zero_iff.1 hl]
    simp [gElim]
  | succ k ih =>
    intro l hl
    obtain ⟨e, rest, rfl⟩ : ∃ e rest, l = e :: rest := by
      cases l with
      | nil => simp at hl
      | cons e rest => exact ⟨e, rest, rfl⟩
    have hrest : rest.length = k := by simpa using hl
    by_cases h : e.1 = ∅
    · have he : ∀ x, eqSat x e ↔ e.2 = false := fun x => by
        simp only [eqSat, h, Finset.sum_empty]; cases e.2 <;> simp [bz] <;> decide
      rw [gElim, dif_pos h]
      cases hb : e.2
      · simp only [Bool.false_eq_true, ite_false]
        rw [ih rest hrest]
        constructor
        · rintro ⟨x, hx⟩; exact ⟨x, fun e' he' => by
            rcases List.mem_cons.1 he' with rfl | he'
            · exact (he x).2 hb
            · exact hx e' he'⟩
        · rintro ⟨x, hx⟩; exact ⟨x, fun e' he' => hx e' (List.mem_cons_of_mem _ he')⟩
      · simp only [ite_true, Bool.false_eq_true, false_iff, not_exists]
        intro x hx
        have := (he x).1 (hx e (List.mem_cons_self))
        rw [hb] at this; exact Bool.noConfusion this
    · rw [gElim, dif_neg h]
      set p := e.1.min' (Finset.nonempty_iff_ne_empty.2 h) with hp
      have hpe : p ∈ e.1 := Finset.min'_mem _ _
      set φ : Eqn n → Eqn n := fun e' => if p ∈ e'.1 then (symmDiff e'.1 e.1, xor e'.2 e.2) else e' with hφ
      have hlen : (rest.map φ).length = k := by simpa using hrest
      rw [ih _ hlen]
      have L1 : ∀ e' ∈ rest.map φ, p ∉ e'.1 := by
        simp only [List.mem_map]
        rintro e' ⟨e0, -, rfl⟩
        simp only [hφ]
        split_ifs with h0
        · simp [Finset.mem_symmDiff, h0, hpe]
        · exact h0
      have L2 : ∀ x, eqSat x e → ∀ e0, (eqSat x e0 ↔ eqSat x (φ e0)) := by
        intro x hx e0
        simp only [hφ]
        split_ifs with h0
        · simp only [eqSat, sum_symmDiff, bz_xor] at hx ⊢
          rw [hx]
          constructor
          · intro h1; rw [h1]
          · intro h1; exact add_right_cancel h1
        · exact Iff.rfl
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨v, hv⟩ := zmod2_hit (bz e.2 - ∑ i ∈ e.1.erase p, bz (x i))
        set x' := Function.update x p v
        have hoff : ∀ s : Finset (Fin n), p ∉ s → ∑ i ∈ s, bz (x' i) = ∑ i ∈ s, bz (x i) := fun s hs =>
          Finset.sum_congr rfl fun i hi => by
            simp only [x']; rw [Function.update_of_ne]; rintro rfl; exact hs hi
        have hxe : eqSat x' e := by
          unfold eqSat
          rw [← Finset.add_sum_erase _ _ hpe, hoff _ (Finset.notMem_erase _ _)]
          simp only [x', Function.update_self, hv]; ring
        refine ⟨x', fun e' he' => ?_⟩
        rcases List.mem_cons.1 he' with rfl | he'
        · exact hxe
        · have hm : φ e' ∈ rest.map φ := List.mem_map_of_mem he'
          have := hx _ hm
          have h2 : eqSat x' (φ e') := by
            unfold eqSat at this ⊢; rw [hoff _ (L1 _ hm)]; exact this
          exact (L2 x' hxe e').2 h2
      · rintro ⟨x, hx⟩
        have hxe := hx e List.mem_cons_self
        refine ⟨x, fun e' he' => ?_⟩
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he'
        exact (L2 x hxe e0).1 (hx e0 (List.mem_cons_of_mem _ he0))

/-- the odd-occurrence set of a scope (repeated variables cancel over GF(2)). -/
def oddSet (l : List (Fin n)) : Finset (Fin n) := l.foldr (fun i acc => symmDiff {i} acc) ∅

theorem oddSet_sum (l : List (Fin n)) (g : Fin n → ZMod 2) : ∑ i ∈ oddSet l, g i = (l.map g).sum := by
  induction l with
  | nil => simp [oddSet]
  | cons a l ih =>
    simp only [oddSet, List.foldr_cons] at ih ⊢
    rw [sum_symmDiff, Finset.sum_singleton, ih]; simp

noncomputable def bOf (c : Con xorLangS n) : Bool := c.mem.2.choose

theorem bOf_spec (c : Con xorLangS n) : c.R.2 = parRel c.R.1 (bOf c) := c.mem.2.choose_spec

noncomputable def eqOf (c : Con xorLangS n) : Eqn n := (oddSet (List.ofFn c.emb), bOf c)

theorem con_sat_iff (c : Con xorLangS n) (x : Fin n → Bool) :
    c.R.2 (x ∘ c.emb) = true ↔ eqSat x (eqOf c) := by
  rw [bOf_spec]
  simp only [parRel, decide_eq_true_eq, eqSat, eqOf, oddSet_sum, List.map_ofFn, List.sum_ofFn,
    Function.comp]

/-- the counted XOR process: translate (scope · n bits), then ≤ m stages of ≤ m symmetric differences on
  n-bit sets. -/
noncomputable def xorProc : CProc xorLangS where
  ans n I := gElim (I.map eqOf)
  cost n I := (I.map fun c => c.R.1 + 1).sum * (n + 1) + I.length * I.length * (n + 1) + 2

theorem xorProc_correct : CCorrect xorProc := by
  intro n I
  show gElim (I.map eqOf) = true ↔ _
  rw [gElim_spec _ _ rfl]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun c hc => (con_sat_iff c x).2 (hx _ (List.mem_map_of_mem hc))⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun e he => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact (con_sat_iff c x).1 (hx c hc)

theorem xorProc_cost_le (I : List (Con xorLangS n)) (N : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (hm : I.length ≤ N) :
    xorProc.cost n I ≤ 12 * N ^ 3 := by
  have hs : (I.map fun c : Con xorLangS n => c.R.1 + 1).sum ≤ 4 * I.length := by
    have : ∀ x ∈ I.map (fun c : Con xorLangS n => c.R.1 + 1), x ≤ 4 := by
      simp only [List.mem_map]
      rintro x ⟨c, -, rfl⟩
      have := c.mem.1; omega
    have := List.sum_le_card_nsmul _ 4 this
    simpa [mul_comm] using this
  show (I.map fun c => c.R.1 + 1).sum * (n + 1) + I.length * I.length * (n + 1) + 2 ≤ 12 * N ^ 3
  have hN3 : N * N * N = N ^ 3 := by ring
  have h1 : (I.map fun c : Con xorLangS n => c.R.1 + 1).sum * (n + 1) ≤ 4 * N * (2 * N) :=
    Nat.mul_le_mul (hs.trans (by omega)) (by omega)
  have h2 : I.length * I.length * (n + 1) ≤ N * N * (2 * N) :=
    Nat.mul_le_mul (Nat.mul_le_mul hm hm) (by omega)
  have hNN : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ hN
  have h1' : 4 * N * (2 * N) = 8 * (N * N) := by ring
  have h2' : N * N * (2 * N) = 2 * (N * N * N) := by ring
  have hone : 1 ≤ N * N * N := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

theorem xorProc_meets (I : List (Con xorLangS n)) (x : ℕ) (hn : n ≤ inputLen x)
    (hm : I.length ≤ inputLen x) : xorProc.cost n I ≤ polyBound x 12 := by
  unfold polyBound
  set N := inputLen x
  by_cases hN : N ≤ 1
  · have := xorProc_cost_le I 1 le_rfl (by omega) (by omega)
    simp at this; omega
  · push_neg at hN
    have hc := xorProc_cost_le I N (by omega) hn hm
    have h4 : 12 ≤ N ^ 4 := by
      calc 12 ≤ 2 ^ 4 := by norm_num
        _ ≤ N ^ 4 := Nat.pow_le_pow_left hN _
    have : 12 * N ^ 3 ≤ N ^ 12 := by
      calc 12 * N ^ 3 ≤ N ^ 4 * N ^ 3 := Nat.mul_le_mul_right _ h4
        _ = N ^ 7 := by ring
        _ ≤ N ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega

/-- XOR delivers by counted rounds at ANY step data incl. free n, fixed k = 12 (decision target). -/
theorem xor_deliveredC (inst : InstFam xorLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa) :
    DeliveredC xorProc inst xa (fun _ => 12) :=
  ⟨xorProc_correct, fun f => xorProc_meets _ _ (hs f).1 (hs f).2⟩

theorem xor_deliveredSch (inst : InstFam xorLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa)
    (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets xa (fun _ => 12) t0) :
    DeliveredSch xorProc inst xa (fun _ => 12) t0 :=
  ⟨xor_deliveredC inst xa hs, (lastSch_iff _ _ _ _).2 ⟨xor_noSC2S _ _, ht0⟩⟩

end Xor


/-! ## DEF AUDIT diagnostics (no new endpoint; classification support only). -/

section Audit

open Classical

/-- a counted procedure whose declared cost is 0 and whose answer is the decision predicate itself. -/
noncomputable def zeroCostProc (Γ : LangS) : CProc Γ where
  ans n I := decide (SolI I).Nonempty
  cost _ _ := 0

/-- (D1) DeliveredC is satisfiable for EVERY environment at EVERY step data: CProc.cost is a declared number,
  not tied to any execution, so the counted-cost conjunct does not constrain. -/
theorem zeroCost_deliveredC (Γ : LangS) (inst : InstFam Γ) (xa kb : (ℕ → ℕ) → ℕ) :
    DeliveredC (zeroCostProc Γ) inst xa kb :=
  ⟨fun n I => by simp [zeroCostProc], fun f => Nat.zero_le _⟩

/-- (D2) DeliveredSch unfolds to: rule-text delivery ∧ ¬ (NoSchaefer Γ ∧ unbounded n at fixed k) ∧ t0 fits. -/
theorem deliveredSch_unfold {Γ : LangS} (P : CProc Γ) (inst : InstFam Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    DeliveredSch P inst xa kb t0 ↔
      DeliveredC P inst xa kb ∧ ¬ (NoSchaefer Γ ∧ ∀ (g : ℕ → ℕ) (N : ℕ), ∃ f, kb f = kb g ∧ N ≤ inputLen (xa f)) ∧
        meets xa kb t0 := by
  unfold DeliveredSch
  rw [lastSch_iff]
  unfold SC2S
  rw [secondCompressionTask_iff_unbounded]

/-- (D3) on 3-SAT at free n the whole block is the keying conjunct: rule-text delivery holds (D1) while
  Schaefer-keyed delivery fails for every procedure, including one whose declared cost is 0. -/
theorem cnf_block_is_keying (k0 : ℕ) (inst : InstFam cnfLangS) :
    DeliveredC (zeroCostProc cnfLangS) inst (fun f => f 0) (fun _ => k0) ∧
      ∀ (P : CProc cnfLangS) (t0 : (ℕ → ℕ) → ℕ), ¬ DeliveredSch P inst (fun f => f 0) (fun _ => k0) t0 :=
  ⟨zeroCost_deliveredC _ _ _ _, fun P t0 => threeSAT_blocked_free k0 P inst t0⟩

end Audit


/-! ## DRAFT: the loop keyed on the round-indexed task, with the goal fixed by the official
  target from the step's x, the start family fixed by a rule, and the window task coupled to the residual. -/

section Round

open Classical
open Encodable Cslib.Logic.PL Cslib.Complexity

/-- one round of Γ's round maps on assignments ℕ → Bool (the official CNF variables). -/
def roundStepA (Γ : LangS) (S : Set (ℕ → Bool)) : Set (ℕ → Bool) :=
  {t | t ∈ S ∨ ∃ (m : ℕ) (f : (Fin m → Bool) → Bool) (ts : Fin m → ℕ → Bool),
      ClosedS Γ f ∧ (∀ i, ts i ∈ S) ∧ t = fun j => f (fun i => ts i j)}

def roundSetA (Γ : LangS) (S : Set (ℕ → Bool)) : ℕ → Set (ℕ → Bool)
  | 0 => S
  | i + 1 => roundStepA Γ (roundSetA Γ S i)

/-- (1) generalizes roundStep_cnf: in every projection-only environment (CNF, every presentation of satFormula)
  a round produces nothing new. -/
theorem roundStepA_only {Γ : LangS} (hΓ : OnlyProjectionsS Γ) (S : Set (ℕ → Bool)) : roundStepA Γ S = S := by
  ext t
  constructor
  · rintro (h | ⟨m, f, ts, hf, hts, rfl⟩)
    · exact h
    · obtain ⟨i, rfl⟩ := hΓ m f hf
      exact hts i
  · exact Or.inl

theorem roundSetA_only {Γ : LangS} (hΓ : OnlyProjectionsS Γ) (S : Set (ℕ → Bool)) (i : ℕ) :
    roundSetA Γ S i = S := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [roundSetA, ih, roundStepA_only hΓ]

/-- (2c) G fixed by the OFFICIAL target from the step's x: the satisfying assignments of the CNF that x encodes. -/
def goalOf (x : ℕ) : Set (ℕ → Bool) :=
  {a | ∃ w, decode (α := List Bool) x = some w ∧ isEncCNF w ∧ (decCNF.decode w).eval a = true}

theorem goalOf_nonempty_iff (x : ℕ) : (goalOf x).Nonempty ↔ SatNat x := by
  unfold SatNat goalOf
  cases h : decode (α := List Bool) x with
  | none => simp
  | some w =>
    simp only [Option.some.injEq, exists_eq_left', satBits, CNF.Satisfiable]
    constructor
    · rintro ⟨a, h1, h2⟩; exact ⟨h1, a, h2⟩
    · rintro ⟨h1, a, h2⟩; exact ⟨a, h1, h2⟩

/-- (2c) S fixed by a rule (1.1, one bit per cell from the blank configuration): the assignments with at most one
  bit written. It does not contain G in general (S ⊇ G is avoided). -/
def oneBitS : Set (ℕ → Bool) := {a | ∀ i j, a i = true → a j = true → i = j}

/-- (2b) the window task COUPLED to the residual: along the target's own unbounded n-range at the fixed k, there
  are n where the goal of the instance x is not yet produced at round i. One predicate, not a conjunction of two
  independent facts. -/
def RoundOpenA (Γ : LangS) (S : Set (ℕ → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) : Prop :=
  ∀ (g : ℕ → ℕ) (N : ℕ), ∃ f : ℕ → ℕ, kb f = kb g ∧ N ≤ inputLen (xa f) ∧
    (goalOf (xa f) \ roundSetA Γ S i).Nonempty

/-- the coupled task implies the window task (it is a strengthening, not a second free slot). -/
theorem roundOpenA_window {Γ : LangS} {S : Set (ℕ → Bool)} {xa kb : (ℕ → ℕ) → ℕ} {i : ℕ}
    (h : RoundOpenA Γ S xa kb i) : SecondCompressionTask xa kb := by
  rw [secondCompressionTask_iff_unbounded]
  intro g N
  obtain ⟨f, hk, hN, -⟩ := h g N
  exact ⟨f, hk, hN⟩

/-- (1) round i+1 carries the same task as round i in every projection-only environment. -/
theorem roundOpenA_same_only {Γ : LangS} (hΓ : OnlyProjectionsS Γ) (S : Set (ℕ → Bool)) (xa kb : (ℕ → ℕ) → ℕ)
    (i : ℕ) : RoundOpenA Γ S xa kb (i + 1) ↔ RoundOpenA Γ S xa kb i := by
  unfold RoundOpenA; rw [roundSetA_only hΓ, roundSetA_only hΓ]

/-- the loop with the round-indexed task in `again`. -/
inductive MeetRound87 (Γ : LangS) (S : Set (ℕ → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRound87 Γ S xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRound87 Γ S xa kb t0 i W → meets xa kb W → RoundOpenA Γ S xa kb i → (∀ f, j f < stepU xa kb f) →
      MeetRound87 Γ S xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def Last87 (Γ : LangS) (S : Set (ℕ → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRound87 Γ S xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRound87 Γ S xa kb t0 (i + 1) W'

/-- task open at every round ⇒ no last round. -/
theorem no_last87_of_open {Γ : LangS} {S : Set (ℕ → Bool)} {xa kb t0 : (ℕ → ℕ) → ℕ}
    (h : ∀ i, RoundOpenA Γ S xa kb i) : ¬ Last87 Γ S xa kb t0 := by
  rintro ⟨i, W, hr, hm, hlast⟩
  exact hlast _ (.again (fun _ => 0) hr hm (h i) (fun f => polyBound_pos _ _))

/-- task closed at round 0 and t0 fits ⇒ last round at round 0. -/
theorem last87_of_closed0 {Γ : LangS} {S : Set (ℕ → Bool)} {xa kb t0 : (ℕ → ℕ) → ℕ}
    (h : ¬ RoundOpenA Γ S xa kb 0) (ht0 : meets xa kb t0) : Last87 Γ S xa kb t0 :=
  ⟨0, t0, .start, ht0, fun W' hW => by cases hW with | again _ _ _ hR _ => exact h hR⟩

/-- in a projection-only environment: last round ⇔ task closed at round 0 ∧ t0 fits. -/
theorem last87_only_iff {Γ : LangS} (hΓ : OnlyProjectionsS Γ) (S : Set (ℕ → Bool)) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    Last87 Γ S xa kb t0 ↔ ¬ RoundOpenA Γ S xa kb 0 ∧ meets xa kb t0 := by
  have hall : ∀ i, RoundOpenA Γ S xa kb i ↔ RoundOpenA Γ S xa kb 0 := by
    intro i
    induction i with
    | zero => exact Iff.rfl
    | succ i ih => exact (roundOpenA_same_only hΓ S xa kb i).trans ih
  constructor
  · intro hL
    have h0 : ¬ RoundOpenA Γ S xa kb 0 := fun h0 => no_last87_of_open (fun i => (hall i).2 h0) hL
    refine ⟨h0, ?_⟩
    obtain ⟨i, W, hr, hm, -⟩ := hL
    cases hr with
    | start => exact hm
    | again _ _ _ hR _ => exact absurd ((hall _).1 hR) h0
  · rintro ⟨h0, ht0⟩; exact last87_of_closed0 h0 ht0

/-! ### rounds that stay inside oneBitS: every environment containing the 2-clause ¬x ∨ ¬y -/

def negNeg2 : Σ w : ℕ, (Fin w → Bool) → Bool := ⟨2, clauseRel ![false, false]⟩

theorem negNeg2_iff (v : Fin 2 → Bool) : clauseRel ![false, false] v = true ↔ v 0 = false ∨ v 1 = false := by
  unfold clauseRel
  rw [show List.finRange 2 = [0, 1] by decide]
  rcases Bool.eq_false_or_eq_true (v 0) with h0 | h0 <;> rcases Bool.eq_false_or_eq_true (v 1) with h1 | h1 <;>
    simp [h0, h1]

theorem roundStepA_sub_oneBit {Γ : LangS} (hΓ : negNeg2 ∈ Γ) {S : Set (ℕ → Bool)} (hS : S ⊆ oneBitS) :
    roundStepA Γ S ⊆ oneBitS := by
  rintro t (h | ⟨m, f, ts, hf, hts, rfl⟩)
  · exact hS h
  · intro p q hp hq
    by_contra hpq
    have hc := hf negNeg2 hΓ (fun i => ![ts i p, ts i q]) (fun i => by
      show clauseRel ![false, false] ![ts i p, ts i q] = true
      rw [negNeg2_iff]
      by_contra hn
      push_neg at hn
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.not_eq_false] at hn
      exact hpq (hS (hts i) p q hn.1 hn.2))
    change clauseRel ![false, false] (fun j => f (fun i => ![ts i p, ts i q] j)) = true at hc
    rw [negNeg2_iff] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hp' : f (fun i => ts i p) = true := hp
    have hq' : f (fun i => ts i q) = true := hq
    rcases hc with h | h
    · rw [hp'] at h; exact Bool.noConfusion h
    · rw [hq'] at h; exact Bool.noConfusion h

theorem roundSetA_sub_oneBit {Γ : LangS} (hΓ : negNeg2 ∈ Γ) (i : ℕ) : roundSetA Γ oneBitS i ⊆ oneBitS := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact roundStepA_sub_oneBit hΓ ih

theorem negNeg2_cnf : negNeg2 ∈ cnfLangS := ⟨2, ![false, false], rfl⟩
theorem negNeg2_two : negNeg2 ∈ twoLangS := ⟨![false, false], rfl⟩
theorem negNeg2_horn : negNeg2 ∈ hornLangS := ⟨by decide, by unfold Closed opAnd; decide⟩

/-! ### witnesses along the unbounded n-range: x0 ∧ x1 padded (2-clauses), lengths unbounded -/

def witC (m : ℕ) : CNF ℕ :=
  [[(0, true), (0, true)], [(1, true), (1, true)]] ++ List.replicate m [(0, true), (0, true)]

def aStar : ℕ → Bool := fun i => decide (i ≤ 1)

theorem aStar_eval (m : ℕ) : (witC m).eval aStar = true := by
  simp only [CNF.eval, List.all_eq_true]
  intro c hc
  simp only [witC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hc
  rcases hc with (rfl | rfl) | ⟨-, rfl⟩ <;> simp [Clause.eval, Literal.eval, aStar]

theorem aStar_not_oneBit : aStar ∉ oneBitS := fun h => absurd (h 0 1 (by simp [aStar]) (by simp [aStar])) (by decide)

theorem aStar_mem_goal (m : ℕ) : aStar ∈ goalOf (encode (encCNF (witC m))) :=
  ⟨_, Encodable.encodek _, isEncCNF_encCNF _, by rw [decCNF.decode_enc]; exact aStar_eval m⟩

theorem witC_long (N : ℕ) : ∃ m, N ≤ (encCNF (witC m)).length := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective fun m => encCNF (witC m) := by
    intro a b hab
    have h1 := congrArg decCNF.decode hab
    simp only [decCNF.decode_enc] at h1
    have h2 := congrArg List.length h1
    simpa [witC] using h2
  exact Set.infinite_range_of_injective hinj
    ((List.finite_length_le Bool N).subset (by rintro _ ⟨m, rfl⟩; exact (h m).le))

/-- the step data range n freely at a fixed k (∃k before ∀n). -/
def FreeData (xa kb : (ℕ → ℕ) → ℕ) : Prop := ∀ (g : ℕ → ℕ) (x : ℕ), ∃ f, kb f = kb g ∧ xa f = x

theorem freeData_exs (m : ℕ) (k0 τ : SyntacticTerm ℒₒᵣ) (hk : m ∉ k0.freeVariables) :
    FreeData (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 := by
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
  intro g x
  refine ⟨Function.update g m x, ?_, ?_⟩
  · simp only [exsData]; exact hkb g x _ _
  · simp [exsData]

theorem freeData_target (k0 : SyntacticTerm ℒₒᵣ) : FreeData (targetData k0).1 (targetData k0).2.1 := by
  intro g x
  refine ⟨Function.update g 0 x, ?_, ?_⟩
  · simp only [targetData]
    congr 1
  · simp [targetData]

theorem freeData_free (k : ℕ) : FreeData (fun f => f 0) (fun _ => k) :=
  fun g x => ⟨Function.update g 0 x, rfl, by simp⟩

/-- the task stays open at every round on free data, for every environment containing ¬x ∨ ¬y. -/
theorem roundOpenA_free {Γ : LangS} (hΓ : negNeg2 ∈ Γ) {xa kb : (ℕ → ℕ) → ℕ} (hF : FreeData xa kb) (i : ℕ) :
    RoundOpenA Γ oneBitS xa kb i := by
  intro g N
  obtain ⟨m, hm⟩ := witC_long N
  obtain ⟨f, hk, hx⟩ := hF g (encode (encCNF (witC m)))
  refine ⟨f, hk, ?_, aStar, ?_, fun h => aStar_not_oneBit (roundSetA_sub_oneBit hΓ i h)⟩
  · rw [hx, inputLen_encode]; exact hm
  · rw [hx]; exact aStar_mem_goal m

/-- (3) STAGED, 3-SAT's environment, fixed k: on every bounded n-range the round task closes and there is a last
  round; on the unbounded range there is no last round. -/
theorem staged_cnf (k : ℕ) :
    (∀ (xa t0 : (ℕ → ℕ) → ℕ), (∃ B, ∀ f, inputLen (xa f) ≤ B) → meets xa (fun _ => k) t0 →
        Last87 cnfLangS oneBitS xa (fun _ => k) t0) ∧
      ∀ t0 : (ℕ → ℕ) → ℕ, ¬ Last87 cnfLangS oneBitS (fun f => f 0) (fun _ => k) t0 := by
  refine ⟨fun xa t0 ⟨B, hB⟩ ht0 => last87_of_closed0 (fun h => ?_) ht0,
    fun t0 => no_last87_of_open (roundOpenA_free negNeg2_cnf (freeData_free k))⟩
  obtain ⟨f, -, hN, -⟩ := h (fun _ => 0) (B + 1)
  have := hB f; omega

/-- white-box n (incl. n = 1): last round. -/
theorem last87_whitebox (Γ : LangS) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    Last87 Γ oneBitS (fun _ => x) (fun _ => k) (fun _ => t) :=
  last87_of_closed0 (fun h => by obtain ⟨f, -, hN, -⟩ := h (fun _ => 0) (inputLen x + 1); simp only at hN; omega) (fun _ => ht)

/-! ### delivery and the chain on the round-indexed loop -/

def Delivered87 {Γ : LangS} (P : CProc Γ) (inst : InstFam Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  DeliveredC P inst xa kb ∧ Last87 Γ oneBitS xa kb t0

def ClaySteps87 (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (P : CProc Γ) (inst : InstFam Γ), Delivered87 P inst (exsData &m (Rew.bShift (w 1)) τ).1
            (exsData &m (Rew.bShift (w 1)) τ).2.1 (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (P : CProc Γ) (inst : InstFam Γ), Delivered87 P inst (targetData (w 0)).1 (targetData (w 0)).2.1
            (targetData (w 0)).2.2)

def ClayDerives87 (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClaySteps87 Γ q.val

/-- (4) THE CHAIN on the round-indexed loop: neither end. Only hCon. Holds for every environment containing the
  2-clause ¬x ∨ ¬y (see the audit: this includes 2-SAT and Horn). -/
theorem sat_side_chain_round (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : negNeg2 ∈ Γ) :
    ¬ ClayDerives87 Γ σ_SAT ∧ ¬ ClayDerives87 Γ (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    obtain ⟨P, inst, -, hL⟩ := hE Δ w m τ h0 d hd
    exact no_last87_of_open (roundOpenA_free hΓ (freeData_exs m (w 1) τ hk)) hL
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    obtain ⟨P, inst, -, hL⟩ := hT Δ w x d hd
    exact no_last87_of_open (roundOpenA_free hΓ (freeData_target (w 0))) hL

theorem sat_side_chain_round_cnf (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives87 cnfLangS σ_SAT ∧ ¬ ClayDerives87 cnfLangS (∼σ_SAT) :=
  sat_side_chain_round hCon negNeg2_cnf

theorem clayDerives87_verum (Γ : LangS) : ClayDerives87 Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- white-box n delivers on the round-indexed loop (every environment). -/
theorem whitebox_delivered87 (Γ : LangS) (n x : ℕ) (I : List (Con Γ n)) :
    ∃ k, Delivered87 (bruteProc Γ) (fun _ => ⟨n, I⟩) (fun _ => x) (fun _ => k)
      (fun _ => (bruteProc Γ).cost n I) := by
  obtain ⟨k, hk⟩ := whitebox_deliveredC Γ n x I
  exact ⟨k, hk, last87_whitebox Γ x k _ (hk.2 id)⟩

/-! ### honest diagnostics -/

/-- OVERBLOCKING: on the round-indexed loop with the rule-fixed start, 2-SAT and Horn have no last round at free n
  either, so their counted deliveries (k = 170, k = 644) are NOT delivered on this loop. -/
theorem twoSAT_blocked87_free (k : ℕ) (P : CProc twoLangS) (inst : InstFam twoLangS) (t0 : (ℕ → ℕ) → ℕ) :
    ¬ Delivered87 P inst (fun f => f 0) (fun _ => k) t0 :=
  fun h => no_last87_of_open (roundOpenA_free negNeg2_two (freeData_free k)) h.2

theorem horn_blocked87_free (k : ℕ) (P : CProc hornLangS) (inst : InstFam hornLangS) (t0 : (ℕ → ℕ) → ℕ) :
    ¬ Delivered87 P inst (fun f => f 0) (fun _ => k) t0 :=
  fun h => no_last87_of_open (roundOpenA_free negNeg2_horn (freeData_free k)) h.2

/-- the round-indexed block is independent of P and its cost: rule-text delivery holds for the declared-cost-0
  process while the round-indexed delivery is false for every process. -/
theorem cnf_block87_independent_of_cost (k0 : ℕ) (inst : InstFam cnfLangS) :
    DeliveredC (zeroCostProc cnfLangS) inst (fun f => f 0) (fun _ => k0) ∧
      ∀ (P : CProc cnfLangS) (t0 : (ℕ → ℕ) → ℕ), ¬ Delivered87 P inst (fun f => f 0) (fun _ => k0) t0 :=
  ⟨zeroCost_deliveredC _ _ _ _, fun _ t0 h =>
    no_last87_of_open (roundOpenA_free negNeg2_cnf (freeData_free k0)) h.2⟩

/-- NAE: its rounds are NOT the identity (negation is a round map), so the projection-only persistence does not
  transfer to NAE. -/
theorem nae_round_moves : (fun _ => true) ∈ roundSetA naeLangS oneBitS 1 := by
  refine Or.inr ⟨1, opNeg, fun _ _ => false, fun R hR => by rw [hR]; exact nae_closed_neg, fun _ => ?_, ?_⟩
  · intro i j hi; simp at hi
  · funext j; rfl

end Round


/-! ## DRAFT: delivery at the TARGET-TASK layer. A derivation step delivers when the target's
  required task is 算完 at the step's data (2.2.1 steps 3–4). No process P enters the clause. The round index
  carries what the environment supplies at each round; the task content is theorem-backed. -/

section Target

/-- an operation on Bool of some arity. -/
abbrev OpB := Σ m : ℕ, (Fin m → Bool) → Bool

/-- the operations the environment has supplied by round i: none at round 0 (the handed t), and from round 1 on
  its polymorphisms (the combining operations the environment's relations admit). -/
def opsAt (Γ : LangS) : ℕ → Set OpB
  | 0 => ∅
  | i + 1 => opsAt Γ i ∪ {f | ClosedS Γ f.2}

/-- Schaefer's six. -/
def schaeferSix : Set OpB := {⟨1, op0⟩, ⟨1, op1⟩, ⟨2, opAnd⟩, ⟨2, opOr⟩, ⟨3, opMaj⟩, ⟨3, opMin⟩}

/-- the target's task at round i: the target hands the second compression (命题 A (iii)) and none of the six
  has been supplied by round i. -/
def TaskOpenTg (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) : Prop :=
  SecondCompressionTask xa kb ∧ ∀ f ∈ opsAt Γ i, f ∉ schaeferSix

theorem opsAt_succ (Γ : LangS) (i : ℕ) : opsAt Γ (i + 1) = {f | ClosedS Γ f.2} := by
  induction i with
  | zero => simp [opsAt]
  | succ i ih => rw [opsAt, ih, Set.union_self]

theorem six_free_iff (Γ : LangS) : (∀ f ∈ {f : OpB | ClosedS Γ f.2}, f ∉ schaeferSix) ↔ NoSchaefer Γ := by
  constructor
  · intro h
    refine ⟨fun hc => h ⟨1, op0⟩ hc (by simp [schaeferSix]), fun hc => h ⟨1, op1⟩ hc (by simp [schaeferSix]),
      fun hc => h ⟨2, opAnd⟩ hc (by simp [schaeferSix]), fun hc => h ⟨2, opOr⟩ hc (by simp [schaeferSix]),
      fun hc => h ⟨3, opMaj⟩ hc (by simp [schaeferSix]), fun hc => h ⟨3, opMin⟩ hc (by simp [schaeferSix])⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ f hf hs
    simp only [schaeferSix, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0 hf, h1 hf, h2 hf, h3 hf, h4 hf, h5 hf]

/-- persistence (generalizes roundTask_same_cnf to every environment without the six): every round carries
  exactly the target's task. -/
theorem taskOpenTg_noSchaefer {Γ : LangS} (hΓ : NoSchaefer Γ) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) :
    TaskOpenTg Γ xa kb i ↔ SecondCompressionTask xa kb := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  cases i with
  | zero => simp [opsAt]
  | succ i => rw [opsAt_succ]; exact (six_free_iff Γ).2 hΓ

theorem taskOpenTg_same {Γ : LangS} (hΓ : NoSchaefer Γ) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) :
    TaskOpenTg Γ xa kb (i + 1) ↔ TaskOpenTg Γ xa kb i := by
  rw [taskOpenTg_noSchaefer hΓ, taskOpenTg_noSchaefer hΓ]

/-- with one of the six the task closes at round 1. -/
theorem taskOpenTg_schaefer {Γ : LangS} (hΓ : ¬ NoSchaefer Γ) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) :
    ¬ TaskOpenTg Γ xa kb (i + 1) := by
  rintro ⟨-, h⟩
  rw [opsAt_succ] at h
  exact hΓ ((six_free_iff Γ).1 h)

/-- the 算完 loop at the target layer (2.2.1 steps 3–4: while the task is open, the step computes a further round
  that again has to meet the same fixed limit). -/
inductive MeetRoundTg (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRoundTg Γ xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRoundTg Γ xa kb t0 i W → meets xa kb W → TaskOpenTg Γ xa kb i → (∀ f, j f < stepU xa kb f) →
      MeetRoundTg Γ xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

/-- 算完 at the target layer: a round meets the limit and the target requires no further round. -/
def LastTg (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRoundTg Γ xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRoundTg Γ xa kb t0 (i + 1) W'

theorem no_lastTg_of_open {Γ : LangS} {xa kb t0 : (ℕ → ℕ) → ℕ} (h : ∀ i, TaskOpenTg Γ xa kb i) :
    ¬ LastTg Γ xa kb t0 := by
  rintro ⟨i, W, hr, hm, hlast⟩
  exact hlast _ (.again (fun _ => 0) hr hm (h i) (fun f => polyBound_pos _ _))

theorem no_lastTg_noSchaefer {Γ : LangS} (hΓ : NoSchaefer Γ) {xa kb t0 : (ℕ → ℕ) → ℕ}
    (hT : SecondCompressionTask xa kb) : ¬ LastTg Γ xa kb t0 :=
  no_lastTg_of_open fun i => (taskOpenTg_noSchaefer hΓ xa kb i).2 hT

theorem lastTg_closed0 {Γ : LangS} {xa kb t0 : (ℕ → ℕ) → ℕ} (hT : ¬ SecondCompressionTask xa kb)
    (ht0 : meets xa kb t0) : LastTg Γ xa kb t0 :=
  ⟨0, t0, .start, ht0, fun W' h => by cases h with | again _ _ _ hR _ => exact hT hR.1⟩

/-- with one of the six: a last round (round 1 when the second compression is handed, else round 0). -/
theorem lastTg_schaefer {Γ : LangS} (hΓ : ¬ NoSchaefer Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) (ht0 : meets xa kb t0) :
    LastTg Γ xa kb t0 := by
  by_cases hT : SecondCompressionTask xa kb
  · have h0 : TaskOpenTg Γ xa kb 0 := ⟨hT, by simp [opsAt]⟩
    refine ⟨1, _, .again (fun _ => 0) .start ht0 h0 (fun f => polyBound_pos _ _), fun f => Nat.sub_le _ _,
      fun W' h => ?_⟩
    cases h with | again _ _ _ hR _ => exact taskOpenTg_schaefer hΓ xa kb 0 hR
  · exact lastTg_closed0 hT ht0

/-- STAGED (3-SAT, every presentation, NAE; k fixed): every bounded n-range has a last round; the unbounded
  range has no last round. -/
theorem staged_tg {Γ : LangS} (hΓ : NoSchaefer Γ) (k : ℕ) :
    (∀ (xa t0 : (ℕ → ℕ) → ℕ), (∃ B, ∀ f, inputLen (xa f) ≤ B) → meets xa (fun _ => k) t0 →
        LastTg Γ xa (fun _ => k) t0) ∧
      ∀ t0 : (ℕ → ℕ) → ℕ, ¬ LastTg Γ (fun f => f 0) (fun _ => k) t0 := by
  refine ⟨fun xa t0 ⟨B, hB⟩ ht0 => lastTg_closed0 (fun hT => ?_) ht0,
    fun t0 => no_lastTg_noSchaefer hΓ (secondCompressionTask_of_propA k)⟩
  rw [secondCompressionTask_iff_unbounded] at hT
  obtain ⟨f, -, hN⟩ := hT (fun _ => 0) (B + 1)
  have := hB f; omega

/-- white-box n (incl. n = 1), every environment: last round. -/
theorem lastTg_whitebox (Γ : LangS) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    LastTg Γ (fun _ => x) (fun _ => k) (fun _ => t) :=
  lastTg_closed0 (not_secondCompressionTask_closed x k) (fun _ => ht)

theorem lastTg_n_one (k : ℕ) :
    LastTg cnfLangS (fun _ => Encodable.encode [false]) (fun _ => k) (fun _ => polyBound (Encodable.encode [false]) k) :=
  lastTg_whitebox _ _ _ _ le_rfl

/-! ### the clause and the chain -/

def ClayStepsTg (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          LastTg Γ (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1
            (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          LastTg Γ (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerivesTg (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsTg Γ q.val

/-- THE CHAIN at the target layer: in every environment without the six (3-SAT, every presentation, NAE) neither
  end is derivable. Only hCon. -/
theorem sat_side_chain_target (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : NoSchaefer Γ) :
    ¬ ClayDerivesTg Γ σ_SAT ∧ ¬ ClayDerivesTg Γ (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact no_lastTg_noSchaefer hΓ (secondCompressionTask_exs m (w 1) τ hk) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact no_lastTg_noSchaefer hΓ (secondCompressionTask_target (w 0)) (hT Δ w x d hd)

theorem sat_side_chain_target_cnf (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesTg cnfLangS σ_SAT ∧ ¬ ClayDerivesTg cnfLangS (∼σ_SAT) :=
  sat_side_chain_target hCon noSchaefer_cnf

theorem sat_side_chain_target_presents (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : PresentsSat Γ) :
    ¬ ClayDerivesTg Γ σ_SAT ∧ ¬ ClayDerivesTg Γ (∼σ_SAT) :=
  sat_side_chain_target hCon (noSchaefer_presents hΓ)

theorem sat_side_chain_target_nae (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesTg naeLangS σ_SAT ∧ ¬ ClayDerivesTg naeLangS (∼σ_SAT) :=
  sat_side_chain_target hCon noSchaefer_nae

theorem clayDerivesTg_verum (Γ : LangS) : ClayDerivesTg Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-! ### non-triviality: the six environments deliver at FREE n, each backed by its counted process -/

theorem nae_blockedTg_free (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) : ¬ LastTg naeLangS (fun f => f 0) (fun _ => k) t0 :=
  no_lastTg_noSchaefer noSchaefer_nae (secondCompressionTask_of_propA k)

theorem cnf_blockedTg_free (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) : ¬ LastTg cnfLangS (fun f => f 0) (fun _ => k) t0 :=
  no_lastTg_noSchaefer noSchaefer_cnf (secondCompressionTask_of_propA k)

theorem twoSAT_deliveredTg_free (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets (fun f => f 0) (fun _ => 170) t0) :
    LastTg twoLangS (fun f => f 0) (fun _ => 170) t0 ∧
      ∀ inst : InstFam twoLangS, Sized inst (fun f => f 0) →
        DeliveredC (pcProc twoLangS) inst (fun f => f 0) (fun _ => 170) :=
  ⟨lastTg_schaefer (fun h => h.2.2.2.2.1 twoLangS_maj) _ _ _ ht0, fun inst hs => twoSAT_deliveredC inst _ hs⟩

theorem horn_deliveredTg_free (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets (fun f => f 0) (fun _ => 644) t0) :
    LastTg hornLangS (fun f => f 0) (fun _ => 644) t0 ∧
      ∀ inst : InstFam hornLangS, Sized inst (fun f => f 0) →
        DeliveredC (hornProc hornLangS) inst (fun f => f 0) (fun _ => 644) :=
  ⟨lastTg_schaefer (fun h => h.2.2.1 horn_and) _ _ _ ht0, fun inst hs => horn_deliveredC inst _ hs⟩

theorem xor_deliveredTg_free (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets (fun f => f 0) (fun _ => 12) t0) :
    LastTg xorLangS (fun f => f 0) (fun _ => 12) t0 ∧
      ∀ inst : InstFam xorLangS, Sized inst (fun f => f 0) →
        DeliveredC xorProc inst (fun f => f 0) (fun _ => 12) :=
  ⟨lastTg_schaefer (fun h => h.2.2.2.2.2 xorL_min) _ _ _ ht0, fun inst hs => xor_deliveredC inst _ hs⟩

theorem ones_deliveredTg_free (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets (fun f => f 0) (fun _ => 170) t0) :
    LastTg onesLangS (fun f => f 0) (fun _ => 170) t0 ∧
      ∀ inst : InstFam onesLangS, Sized inst (fun f => f 0) →
        DeliveredC (pcProc onesLangS) inst (fun f => f 0) (fun _ => 170) :=
  ⟨lastTg_schaefer (fun h => h.2.1 ones_op1) _ _ _ ht0, fun inst hs => ones_deliveredC inst _ hs⟩

theorem zerosLangS_maj : ClosedS zerosLangS opMaj := by
  intro R hR; simp only [zerosLangS, Set.mem_singleton_iff] at hR; subst hR
  unfold Closed opMaj; decide

theorem zerosLangS_arity2 : Arity2 zerosLangS := by
  intro R hR; simp only [zerosLangS, Set.mem_singleton_iff] at hR; subst hR; decide

theorem zeros_deliveredC (inst : InstFam zerosLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa) :
    DeliveredC (pcProc zerosLangS) inst xa (fun _ => 170) :=
  ⟨pcProc_correct zerosLangS_maj, fun f => pcProc_meets zerosLangS_arity2 _ _ (hs f).1 (hs f).2⟩

theorem zeros_deliveredTg_free (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets (fun f => f 0) (fun _ => 170) t0) :
    LastTg zerosLangS (fun f => f 0) (fun _ => 170) t0 ∧
      ∀ inst : InstFam zerosLangS, Sized inst (fun f => f 0) →
        DeliveredC (pcProc zerosLangS) inst (fun f => f 0) (fun _ => 170) :=
  ⟨lastTg_schaefer (fun h => h.1 zeros_op0) _ _ _ ht0, fun inst hs => zeros_deliveredC inst _ hs⟩

theorem dualHorn_deliveredTg_free (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets (fun f => f 0) (fun _ => k) t0) :
    LastTg dualHornLangS (fun f => f 0) (fun _ => k) t0 :=
  lastTg_schaefer (fun h => h.2.2.2.1 dualHorn_or) _ _ _ ht0

/-! ### honest diagnostics -/

/-- the target-layer 算完 does not depend on any process: it is a statement about (Γ, n-range, k, t0) only. -/
theorem lastTg_iff_noSchaefer {Γ : LangS} (hΓ : NoSchaefer Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    LastTg Γ xa kb t0 ↔ ¬ SecondCompressionTask xa kb ∧ meets xa kb t0 := by
  constructor
  · intro hL
    have hT : ¬ SecondCompressionTask xa kb := fun hT => no_lastTg_noSchaefer hΓ hT hL
    refine ⟨hT, ?_⟩
    obtain ⟨i, W, hr, hm, -⟩ := hL
    cases hr with
    | start => exact hm
    | again _ _ _ hR _ => exact absurd hR.1 hT
  · rintro ⟨hT, ht0⟩; exact lastTg_closed0 hT ht0

/-- the closing direction (one of the six supplied ⇒ the task closes) agrees with a counted process in every
  environment proved here; the persisting direction (none of the six ⇒ the task stays open) is the definition of
  TaskOpenTg, not a theorem about processes. Stated: the six environments with a counted process. -/
theorem six_backed :
    (∀ inst : InstFam twoLangS, ∀ xa, Sized inst xa → DeliveredC (pcProc twoLangS) inst xa (fun _ => 170)) ∧
    (∀ inst : InstFam hornLangS, ∀ xa, Sized inst xa → DeliveredC (hornProc hornLangS) inst xa (fun _ => 644)) ∧
    (∀ inst : InstFam xorLangS, ∀ xa, Sized inst xa → DeliveredC xorProc inst xa (fun _ => 12)) ∧
    (∀ inst : InstFam onesLangS, ∀ xa, Sized inst xa → DeliveredC (pcProc onesLangS) inst xa (fun _ => 170)) ∧
    (∀ inst : InstFam zerosLangS, ∀ xa, Sized inst xa → DeliveredC (pcProc zerosLangS) inst xa (fun _ => 170)) :=
  ⟨fun i x h => twoSAT_deliveredC i x h, fun i x h => horn_deliveredC i x h, fun i x h => xor_deliveredC i x h,
    fun i x h => ones_deliveredC i x h, fun i x h => zeros_deliveredC i x h⟩

end Target


/-! ## DRAFT: step 1 (round 0) uses the environment's construction directly. In the six
  environments step 1 completes at round 0 (no second compression arises); otherwise step 2 carries step 1's
  goal. Target layer, no process in the clause. Also: dual-Horn counted process by OR-gluing (Horn GAC dual). -/

section Step

variable {n : ℕ}

/-- OR gluing (any arity): in an OR-closed environment the maximum of every GAC domain is a solution. -/
theorem gluedOr_correct {Γ : LangS} (hor : ClosedS Γ opOr) (I : List (Con Γ n)) (t : Fin n → Bool)
    (hne : ∀ c ∈ I, ∃ r, c.R.2 r = true) (hdom : ∀ u, GACof I u (t u))
    (hmax : ∀ u, GACof I u true → t u = true) : t ∈ SolI I := by
  intro c hc
  have hcl : Closed c.R.2 opOr := hor c.R c.mem
  set s := t ∘ c.emb
  have below : ∀ r : Fin c.R.1 → Bool, (∀ j, GACof I (c.emb j) (r j)) → ∀ j, s j = false → r j = false := by
    intro r hr j hj
    cases hrj : r j
    · rfl
    · have := hmax _ (hrj ▸ hr j); simp [s, this] at hj
  have key : ∀ K : Finset (Fin c.R.1), ∃ r, c.R.2 r = true ∧ (∀ j, s j = false → r j = false) ∧
      ∀ i ∈ K, s i = true → r i = true := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      by_cases hw : 0 < c.R.1
      · obtain ⟨r, hr, -, h2⟩ := gacOf_isGAC I c hc ⟨0, hw⟩ (s ⟨0, hw⟩) (hdom _)
        exact ⟨r, hr, below r h2, fun i hi => by simp at hi⟩
      · obtain ⟨r, hr⟩ := hne c hc
        refine ⟨r, hr, fun j => absurd j.2 (by omega), fun i hi => by simp at hi⟩
    | insert i K hiK ih =>
      obtain ⟨r, hr, hab, hK⟩ := ih
      by_cases hsi : s i = true
      · obtain ⟨r', hr', h1, h2⟩ := gacOf_isGAC I c hc i true (hsi ▸ hdom _)
        have := hcl ![r, r'] (fun k => by fin_cases k <;> assumption)
        refine ⟨_, this, fun j hj => ?_, fun i' hi' hs' => ?_⟩
        · show opOr (fun k => (![r, r'] : Fin 2 → _ → Bool) k j) = false
          simp [opOr, hab j hj, below r' h2 j hj]
        · show opOr (fun k => (![r, r'] : Fin 2 → _ → Bool) k i') = true
          rcases Finset.mem_insert.1 hi' with rfl | hi'
          · simp [opOr, h1]
          · simp [opOr, hK i' hi' hs']
      · exact ⟨r, hr, hab, fun i' hi' hs' => by
          rcases Finset.mem_insert.1 hi' with rfl | hi'
          · exact absurd hs' hsi
          · exact hK i' hi' hs'⟩
  obtain ⟨r, hr, hab, hK⟩ := key Finset.univ
  have : r = s := funext fun j => by
    cases hsj : s j
    · exact hab j hsj
    · exact hK j (Finset.mem_univ _) hsj
  exact this ▸ hr

theorem dual_decision {Γ : LangS} (hΓ : ClosedS Γ opOr) (I : List (Con Γ n)) :
    (SolI I).Nonempty ↔ (∀ c ∈ I, ∃ r, c.R.2 r = true) ∧ ∀ u, ∃ a, GACof I u a := by
  classical
  constructor
  · rintro ⟨t0, ht0⟩
    have hD : IsGAC I (fun u a => t0 u = a) := fun c hc i a h => ⟨t0 ∘ c.emb, ht0 c hc, h, fun j => rfl⟩
    exact ⟨fun c hc => ⟨_, ht0 c hc⟩, fun u => ⟨t0 u, _, hD, rfl⟩⟩
  · rintro ⟨hne, hdom⟩
    refine ⟨fun u => if GACof I u true then true else false, gluedOr_correct hΓ I _ hne (fun u => ?_)
      (fun u hu => by simp [hu])⟩
    by_cases hu : GACof I u true
    · simp [hu]
    · obtain ⟨a, ha⟩ := hdom u
      cases a
      · simp only [hu, ite_false]; exact ha
      · exact absurd ha hu

/-- the same counted GAC process decides every OR-closed environment. -/
theorem hornProc_correct_or {Γ : LangS} (hΓ : ClosedS Γ opOr) : CCorrect (hornProc Γ) := by
  intro n I
  simp only [hornProc, decide_eq_true_eq, gacStar_iff]
  exact (dual_decision hΓ I).symm

theorem dualHornLangS_arity3 : Arity3 dualHornLangS := fun _ hR => hR.1

/-- dual-Horn counted delivery, k = 644 (decision target). -/
theorem dualHorn_deliveredC (inst : InstFam dualHornLangS) (xa : (ℕ → ℕ) → ℕ) (hs : Sized inst xa) :
    DeliveredC (hornProc dualHornLangS) inst xa (fun _ => 644) :=
  ⟨hornProc_correct_or dualHorn_or, fun f => hornProc_meets dualHornLangS_arity3 _ _ (hs f).1 (hs f).2⟩

/-- the environment's construction completes step 1 directly: it supplies one of the six. -/
def Step1Direct (Γ : LangS) : Prop := ¬ NoSchaefer Γ

/-- step 2's task (its goal is step 1's goal): open when step 1 is not done directly and the target hands the
  second compression (命题 A). No round index: every round carries the same task. -/
def Task2 (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) : Prop := ¬ Step1Direct Γ ∧ SecondCompressionTask xa kb

inductive MeetRound91 (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRound91 Γ xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRound91 Γ xa kb t0 i W → meets xa kb W → Task2 Γ xa kb → (∀ f, j f < stepU xa kb f) →
      MeetRound91 Γ xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def Last91 (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRound91 Γ xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRound91 Γ xa kb t0 (i + 1) W'

theorem last91_iff (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) :
    Last91 Γ xa kb t0 ↔ ¬ Task2 Γ xa kb ∧ meets xa kb t0 := by
  constructor
  · rintro ⟨i, W, hr, hm, hlast⟩
    have h2 : ¬ Task2 Γ xa kb := fun h => hlast _ (.again (fun _ => 0) hr hm h (fun f => polyBound_pos _ _))
    refine ⟨h2, ?_⟩
    cases hr with
    | start => exact hm
    | again _ _ _ h _ => exact absurd h h2
  · rintro ⟨h2, ht0⟩
    exact ⟨0, t0, .start, ht0, fun W' h => by cases h with | again _ _ _ h _ => exact h2 h⟩

/-- six environments: step 1 completes at ROUND 0 at every data, incl. free n (no second compression arises). -/
theorem step1_completes {Γ : LangS} (hΓ : Step1Direct Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) (ht0 : meets xa kb t0) :
    Last91 Γ xa kb t0 ∧ ∀ W, ¬ MeetRound91 Γ xa kb t0 1 W :=
  ⟨(last91_iff _ _ _ _).2 ⟨fun h => h.1 hΓ, ht0⟩, fun W h => by cases h with | again _ _ _ h _ => exact h.1 hΓ⟩

/-- without the six: step 2's task persists at every round exactly when 命题 A hands the second compression. -/
theorem task2_noSchaefer {Γ : LangS} (hΓ : NoSchaefer Γ) (xa kb : (ℕ → ℕ) → ℕ) :
    Task2 Γ xa kb ↔ SecondCompressionTask xa kb :=
  ⟨And.right, fun h => ⟨fun hd => hd hΓ, h⟩⟩

theorem no_last91 {Γ : LangS} (hΓ : NoSchaefer Γ) {xa kb t0 : (ℕ → ℕ) → ℕ} (hT : SecondCompressionTask xa kb) :
    ¬ Last91 Γ xa kb t0 := fun h => ((last91_iff _ _ _ _).1 h).1 ((task2_noSchaefer hΓ xa kb).2 hT)

/-- STAGED (no six, fixed k): every bounded n-range → last round; unbounded range → no last round. -/
theorem staged_91 {Γ : LangS} (hΓ : NoSchaefer Γ) (k : ℕ) :
    (∀ (xa t0 : (ℕ → ℕ) → ℕ), (∃ B, ∀ f, inputLen (xa f) ≤ B) → meets xa (fun _ => k) t0 →
        Last91 Γ xa (fun _ => k) t0) ∧
      ∀ t0 : (ℕ → ℕ) → ℕ, ¬ Last91 Γ (fun f => f 0) (fun _ => k) t0 := by
  refine ⟨fun xa t0 ⟨B, hB⟩ ht0 => (last91_iff _ _ _ _).2 ⟨fun h => ?_, ht0⟩,
    fun t0 => no_last91 hΓ (secondCompressionTask_of_propA k)⟩
  have hT := h.2
  rw [secondCompressionTask_iff_unbounded] at hT
  obtain ⟨f, -, hN⟩ := hT (fun _ => 0) (B + 1)
  have := hB f; omega

/-- white-box n (incl. n = 1), every environment: step 1 completes at round 0, no second compression. -/
theorem last91_whitebox (Γ : LangS) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    Last91 Γ (fun _ => x) (fun _ => k) (fun _ => t) ∧ ∀ W, ¬ MeetRound91 Γ (fun _ => x) (fun _ => k) (fun _ => t) 1 W :=
  ⟨(last91_iff _ _ _ _).2 ⟨fun h => not_secondCompressionTask_closed x k h.2, fun _ => ht⟩,
    fun W h => by cases h with | again _ _ _ h _ => exact not_secondCompressionTask_closed x k h.2⟩

theorem last91_n_one (k : ℕ) :
    Last91 cnfLangS (fun _ => Encodable.encode [false]) (fun _ => k) (fun _ => polyBound (Encodable.encode [false]) k) :=
  (last91_whitebox _ _ _ _ le_rfl).1

def ClaySteps91 (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          Last91 Γ (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1
            (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          Last91 Γ (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerives91 (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClaySteps91 Γ q.val

theorem sat_side_chain_91 (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : NoSchaefer Γ) :
    ¬ ClayDerives91 Γ σ_SAT ∧ ¬ ClayDerives91 Γ (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact no_last91 hΓ (secondCompressionTask_exs m (w 1) τ hk) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact no_last91 hΓ (secondCompressionTask_target (w 0)) (hT Δ w x d hd)

theorem sat_side_chain_91_cnf (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives91 cnfLangS σ_SAT ∧ ¬ ClayDerives91 cnfLangS (∼σ_SAT) :=
  sat_side_chain_91 hCon noSchaefer_cnf

theorem sat_side_chain_91_presents (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : PresentsSat Γ) :
    ¬ ClayDerives91 Γ σ_SAT ∧ ¬ ClayDerives91 Γ (∼σ_SAT) :=
  sat_side_chain_91 hCon (noSchaefer_presents hΓ)

theorem sat_side_chain_91_nae (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives91 naeLangS σ_SAT ∧ ¬ ClayDerives91 naeLangS (∼σ_SAT) :=
  sat_side_chain_91 hCon noSchaefer_nae

theorem clayDerives91_verum (Γ : LangS) : ClayDerives91 Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

theorem nae_blocked91_free (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) : ¬ Last91 naeLangS (fun f => f 0) (fun _ => k) t0 :=
  no_last91 noSchaefer_nae (secondCompressionTask_of_propA k)

/-- the six environments: step 1 completes at round 0 at FREE n, each backed by its counted process. -/
theorem six_step1_free (t0 : (ℕ → ℕ) → ℕ) (k : ℕ) (ht0 : meets (fun f => f 0) (fun _ => k) t0) :
    Last91 twoLangS (fun f => f 0) (fun _ => k) t0 ∧ Last91 hornLangS (fun f => f 0) (fun _ => k) t0 ∧
    Last91 dualHornLangS (fun f => f 0) (fun _ => k) t0 ∧ Last91 xorLangS (fun f => f 0) (fun _ => k) t0 ∧
    Last91 onesLangS (fun f => f 0) (fun _ => k) t0 ∧ Last91 zerosLangS (fun f => f 0) (fun _ => k) t0 :=
  ⟨(step1_completes (fun h => h.2.2.2.2.1 twoLangS_maj) _ _ _ ht0).1,
   (step1_completes (fun h => h.2.2.1 horn_and) _ _ _ ht0).1,
   (step1_completes (fun h => h.2.2.2.1 dualHorn_or) _ _ _ ht0).1,
   (step1_completes (fun h => h.2.2.2.2.2 xorL_min) _ _ _ ht0).1,
   (step1_completes (fun h => h.2.1 ones_op1) _ _ _ ht0).1,
   (step1_completes (fun h => h.1 zeros_op0) _ _ _ ht0).1⟩

theorem six_backed_all :
    (∀ inst : InstFam twoLangS, ∀ xa, Sized inst xa → DeliveredC (pcProc twoLangS) inst xa (fun _ => 170)) ∧
    (∀ inst : InstFam hornLangS, ∀ xa, Sized inst xa → DeliveredC (hornProc hornLangS) inst xa (fun _ => 644)) ∧
    (∀ inst : InstFam dualHornLangS, ∀ xa, Sized inst xa →
      DeliveredC (hornProc dualHornLangS) inst xa (fun _ => 644)) ∧
    (∀ inst : InstFam xorLangS, ∀ xa, Sized inst xa → DeliveredC xorProc inst xa (fun _ => 12)) ∧
    (∀ inst : InstFam onesLangS, ∀ xa, Sized inst xa → DeliveredC (pcProc onesLangS) inst xa (fun _ => 170)) ∧
    (∀ inst : InstFam zerosLangS, ∀ xa, Sized inst xa → DeliveredC (pcProc zerosLangS) inst xa (fun _ => 170)) :=
  ⟨fun i x h => twoSAT_deliveredC i x h, fun i x h => horn_deliveredC i x h,
    fun i x h => dualHorn_deliveredC i x h, fun i x h => xor_deliveredC i x h,
    fun i x h => ones_deliveredC i x h, fun i x h => zeros_deliveredC i x h⟩

/-- for SAT's environment the step-2 task is EXACTLY the one in step1_is_step2_goal: there, too, delivery is
  ¬SecondCompressionTask ∧ t0 fits (compare step1_is_step2_goal). -/
theorem last91_cnf_iff (xa kb t0 : (ℕ → ℕ) → ℕ) :
    Last91 cnfLangS xa kb t0 ↔ ¬ SecondCompressionTask xa kb ∧ meets xa kb t0 := by
  rw [last91_iff, task2_noSchaefer noSchaefer_cnf]

end Step


/-! ## DRAFT: the loop's next round is the RESIDUAL's task. After round i the residual amount is
  ρ^(i+1)·W (ρ = the fraction step 1 leaves; 0 when the environment's construction completes step 1). A further
  round is required while the residual amount is not within n^k+k on the unbounded n-range at the fixed k.
  No last round is then a theorem (residual_open_all), not a constructor premise. Target layer; no process. -/

section Residual

/-- the residual's task after round i at retention ρ: on the target's unbounded n-range at the fixed k, the
  residual amount ρ^(i+1)·W is not within n^k+k. -/
def ResidualOpen (ρ : ℚ) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) : Prop :=
  ∀ (g : ℕ → ℕ) (N : ℕ), ∃ (f : ℕ → ℕ) (W : ℕ), kb f = kb g ∧ N ≤ inputLen (xa f) ∧
    (polyBound (xa f) (kb g) : ℚ) < ρ ^ (i + 1) * (W : ℚ)

/-- RESIDUAL ARITHMETIC (user): with nonzero retention (even 1%), the residual after ANY finite number of
  rounds keeps the task open, from 命题 A (iii). -/
theorem residual_open_all {ρ : ℚ} (hρ : 0 < ρ) {xa kb : (ℕ → ℕ) → ℕ} (hT : SecondCompressionTask xa kb)
    (i : ℕ) : ResidualOpen ρ xa kb i := by
  intro g N
  exact hT g (ρ ^ (i + 1)) (pow_pos hρ _) N

/-- 99% removed per round: the 1% residual still keeps the task open at every round. -/
theorem residual_one_percent {xa kb : (ℕ → ℕ) → ℕ} (hT : SecondCompressionTask xa kb) (i : ℕ) :
    ResidualOpen (1 / 100) xa kb i :=
  residual_open_all (by norm_num) hT i

/-- zero retention: no residual task. -/
theorem residual_zero (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) : ¬ ResidualOpen 0 xa kb i := by
  intro h
  obtain ⟨f, W, -, -, hlt⟩ := h (fun _ => 0) 0
  rw [zero_pow (Nat.succ_ne_zero i), zero_mul] at hlt
  exact absurd hlt (not_lt.2 (Nat.cast_nonneg _))

/-- the residual's task carries the n-range: it implies the window task. -/
theorem residual_window {ρ : ℚ} {xa kb : (ℕ → ℕ) → ℕ} {i : ℕ} (h : ResidualOpen ρ xa kb i) :
    SecondCompressionTask xa kb := by
  rw [secondCompressionTask_iff_unbounded]
  intro g N
  obtain ⟨f, -, hk, hN, -⟩ := h g N
  exact ⟨f, hk, hN⟩

theorem residual_iff {ρ : ℚ} (hρ : 0 < ρ) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) :
    ResidualOpen ρ xa kb i ↔ SecondCompressionTask xa kb :=
  ⟨residual_window, fun h => residual_open_all hρ h i⟩

open Classical in
/-- the fraction step 1 leaves: 0 when the environment's construction completes step 1 (the six), else ρ. -/
noncomputable def stepRetention (Γ : LangS) (ρ : ℚ) : ℚ := if Step1Direct Γ then 0 else ρ

theorem stepRetention_six {Γ : LangS} (hΓ : Step1Direct Γ) (ρ : ℚ) : stepRetention Γ ρ = 0 := by
  unfold stepRetention; exact if_pos hΓ
theorem stepRetention_noSchaefer {Γ : LangS} (hΓ : NoSchaefer Γ) (ρ : ℚ) : stepRetention Γ ρ = ρ := by
  unfold stepRetention; exact if_neg (fun h => h hΓ)

/-- the loop: a further round exactly while the residual of the current round is not within the limit
  (2.2.1 steps 3–4 with 1.3: what remains must again fit into n^k+k). -/
inductive MeetRound92 (Γ : LangS) (ρ : ℚ) (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRound92 Γ ρ xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRound92 Γ ρ xa kb t0 i W → meets xa kb W → ResidualOpen (stepRetention Γ ρ) xa kb i →
      (∀ f, j f < stepU xa kb f) → MeetRound92 Γ ρ xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def Last92 (Γ : LangS) (ρ : ℚ) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRound92 Γ ρ xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRound92 Γ ρ xa kb t0 (i + 1) W'

theorem no_last92_of_open {Γ : LangS} {ρ : ℚ} {xa kb t0 : (ℕ → ℕ) → ℕ}
    (h : ∀ i, ResidualOpen (stepRetention Γ ρ) xa kb i) : ¬ Last92 Γ ρ xa kb t0 := by
  rintro ⟨i, W, hr, hm, hlast⟩
  exact hlast _ (.again (fun _ => 0) hr hm (h i) (fun f => polyBound_pos _ _))

theorem last92_closed0 {Γ : LangS} {ρ : ℚ} {xa kb t0 : (ℕ → ℕ) → ℕ}
    (h : ¬ ResidualOpen (stepRetention Γ ρ) xa kb 0) (ht0 : meets xa kb t0) : Last92 Γ ρ xa kb t0 :=
  ⟨0, t0, .start, ht0, fun W' hW => by cases hW with | again _ _ _ hR _ => exact h hR⟩

/-- NO LAST ROUND, DERIVED: without the six and with nonzero retention, 命题 A gives the residual's task at every
  round. -/
theorem no_last92 {Γ : LangS} (hΓ : NoSchaefer Γ) {ρ : ℚ} (hρ : 0 < ρ) {xa kb t0 : (ℕ → ℕ) → ℕ}
    (hT : SecondCompressionTask xa kb) : ¬ Last92 Γ ρ xa kb t0 :=
  no_last92_of_open fun i => by rw [stepRetention_noSchaefer hΓ]; exact residual_open_all hρ hT i

/-- the six: zero residual at step 1, last round at round 0 at every data incl. free n. -/
theorem step1_completes92 {Γ : LangS} (hΓ : Step1Direct Γ) (ρ : ℚ) (xa kb t0 : (ℕ → ℕ) → ℕ)
    (ht0 : meets xa kb t0) : Last92 Γ ρ xa kb t0 ∧ ∀ W, ¬ MeetRound92 Γ ρ xa kb t0 1 W := by
  have h0 : ∀ i, ¬ ResidualOpen (stepRetention Γ ρ) xa kb i := fun i => by
    rw [stepRetention_six hΓ]; exact residual_zero xa kb i
  exact ⟨last92_closed0 (h0 0) ht0, fun W h => by cases h with | again _ _ _ hR _ => exact h0 0 hR⟩

/-- STAGED (no six, ρ > 0, fixed k): every bounded n-range → last round at step 1; unbounded → no last round. -/
theorem staged_92 {Γ : LangS} (hΓ : NoSchaefer Γ) {ρ : ℚ} (hρ : 0 < ρ) (k : ℕ) :
    (∀ (xa t0 : (ℕ → ℕ) → ℕ), (∃ B, ∀ f, inputLen (xa f) ≤ B) → meets xa (fun _ => k) t0 →
        Last92 Γ ρ xa (fun _ => k) t0) ∧
      ∀ t0 : (ℕ → ℕ) → ℕ, ¬ Last92 Γ ρ (fun f => f 0) (fun _ => k) t0 := by
  refine ⟨fun xa t0 ⟨B, hB⟩ ht0 => last92_closed0 (fun h => ?_) ht0,
    fun t0 => no_last92 hΓ hρ (secondCompressionTask_of_propA k)⟩
  obtain ⟨f, -, -, hN, -⟩ := h (fun _ => 0) (B + 1)
  have := hB f; omega

theorem last92_whitebox (Γ : LangS) (ρ : ℚ) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    Last92 Γ ρ (fun _ => x) (fun _ => k) (fun _ => t) ∧
      ∀ W, ¬ MeetRound92 Γ ρ (fun _ => x) (fun _ => k) (fun _ => t) 1 W := by
  have h0 : ¬ ResidualOpen (stepRetention Γ ρ) (fun _ => x) (fun _ => k) 0 := fun h =>
    not_secondCompressionTask_closed x k (residual_window h)
  exact ⟨last92_closed0 h0 (fun _ => ht), fun W h => by cases h with | again _ _ _ hR _ => exact h0 hR⟩

theorem last92_n_one (ρ : ℚ) (k : ℕ) :
    Last92 cnfLangS ρ (fun _ => Encodable.encode [false]) (fun _ => k)
      (fun _ => polyBound (Encodable.encode [false]) k) :=
  (last92_whitebox _ _ _ _ _ le_rfl).1

def ClaySteps92 (Γ : LangS) (ρ : ℚ) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          Last92 Γ ρ (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1
            (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          Last92 Γ ρ (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerives92 (Γ : LangS) (ρ : ℚ) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClaySteps92 Γ ρ q.val

/-- THE CHAIN, for EVERY nonzero retention ρ (any shortcut ratio, 99% removed or more): neither end. Only hCon. -/
theorem sat_side_chain_92 (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : NoSchaefer Γ) {ρ : ℚ}
    (hρ : 0 < ρ) : ¬ ClayDerives92 Γ ρ σ_SAT ∧ ¬ ClayDerives92 Γ ρ (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact no_last92 hΓ hρ (secondCompressionTask_exs m (w 1) τ hk) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact no_last92 hΓ hρ (secondCompressionTask_target (w 0)) (hT Δ w x d hd)

theorem sat_side_chain_92_cnf (hCon : Entailment.Consistent 𝗣𝗔) {ρ : ℚ} (hρ : 0 < ρ) :
    ¬ ClayDerives92 cnfLangS ρ σ_SAT ∧ ¬ ClayDerives92 cnfLangS ρ (∼σ_SAT) :=
  sat_side_chain_92 hCon noSchaefer_cnf hρ

theorem sat_side_chain_92_nae (hCon : Entailment.Consistent 𝗣𝗔) {ρ : ℚ} (hρ : 0 < ρ) :
    ¬ ClayDerives92 naeLangS ρ σ_SAT ∧ ¬ ClayDerives92 naeLangS ρ (∼σ_SAT) :=
  sat_side_chain_92 hCon noSchaefer_nae hρ

theorem sat_side_chain_92_presents (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : PresentsSat Γ) {ρ : ℚ}
    (hρ : 0 < ρ) : ¬ ClayDerives92 Γ ρ σ_SAT ∧ ¬ ClayDerives92 Γ ρ (∼σ_SAT) :=
  sat_side_chain_92 hCon (noSchaefer_presents hΓ) hρ

theorem clayDerives92_verum (Γ : LangS) (ρ : ℚ) : ClayDerives92 Γ ρ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

theorem nae_blocked92_free {ρ : ℚ} (hρ : 0 < ρ) (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) :
    ¬ Last92 naeLangS ρ (fun f => f 0) (fun _ => k) t0 :=
  no_last92 noSchaefer_nae hρ (secondCompressionTask_of_propA k)

theorem cnf_blocked92_free {ρ : ℚ} (hρ : 0 < ρ) (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) :
    ¬ Last92 cnfLangS ρ (fun f => f 0) (fun _ => k) t0 :=
  no_last92 noSchaefer_cnf hρ (secondCompressionTask_of_propA k)

theorem six_step1_free92 (ρ : ℚ) (t0 : (ℕ → ℕ) → ℕ) (k : ℕ) (ht0 : meets (fun f => f 0) (fun _ => k) t0) :
    Last92 twoLangS ρ (fun f => f 0) (fun _ => k) t0 ∧ Last92 hornLangS ρ (fun f => f 0) (fun _ => k) t0 ∧
    Last92 dualHornLangS ρ (fun f => f 0) (fun _ => k) t0 ∧ Last92 xorLangS ρ (fun f => f 0) (fun _ => k) t0 ∧
    Last92 onesLangS ρ (fun f => f 0) (fun _ => k) t0 ∧ Last92 zerosLangS ρ (fun f => f 0) (fun _ => k) t0 :=
  ⟨(step1_completes92 (fun h => h.2.2.2.2.1 twoLangS_maj) _ _ _ _ ht0).1,
   (step1_completes92 (fun h => h.2.2.1 horn_and) _ _ _ _ ht0).1,
   (step1_completes92 (fun h => h.2.2.2.1 dualHorn_or) _ _ _ _ ht0).1,
   (step1_completes92 (fun h => h.2.2.2.2.2 xorL_min) _ _ _ _ ht0).1,
   (step1_completes92 (fun h => h.2.1 ones_op1) _ _ _ _ ht0).1,
   (step1_completes92 (fun h => h.1 zeros_op0) _ _ _ _ ht0).1⟩

/-- honest check: ResidualOpen at ratio ρ^(i+1) carries no more than the unbounded n-range at the fixed k
  (the amount W is existential). -/
theorem residualOpen_iff_unbounded {ρ : ℚ} (hρ : 0 < ρ) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) :
    ResidualOpen ρ xa kb i ↔ ∀ (g : ℕ → ℕ) (N : ℕ), ∃ f, kb f = kb g ∧ N ≤ inputLen (xa f) := by
  rw [residual_iff hρ, secondCompressionTask_iff_unbounded]

end Residual


/-! ## DRAFT: loss absorbed into the first compression by the environment's
  operation, vs. no operation beyond projections to absorb it. The six environments' Schaefer operation folds the
  loss into the first compression (counted processes, six_backed_all), so no residual is left for a second step.
  3-SAT's environment has only projections (onlyProjections_cnf): nothing absorbs the loss, so at the solution/set
  layer it stays as residual at every finite round. This section also records exactly where the set layer stops. -/

section Limit

/-- the environment's own operation folds the loss into the first compression (one of the six is supplied). -/
def AbsorbsLoss (Γ : LangS) : Prop := ¬ NoSchaefer Γ

theorem absorbsLoss_iff_step1 (Γ : LangS) : AbsorbsLoss Γ ↔ Step1Direct Γ := Iff.rfl

/-- only projections: no operation to absorb the loss (theorem from the polymorphism classification). -/
theorem onlyProj_not_absorbs {Γ : LangS} (hΓ : OnlyProjectionsS Γ) : ¬ AbsorbsLoss Γ :=
  fun h => h (noSchaefer_of_only hΓ)

theorem cnf_not_absorbs : ¬ AbsorbsLoss cnfLangS := onlyProj_not_absorbs onlyProjections_cnf
theorem presents_not_absorbs {Γ : LangS} (hΓ : PresentsSat Γ) : ¬ AbsorbsLoss Γ :=
  onlyProj_not_absorbs (presents_onlyProjections hΓ)

/-- the six absorb it (each supplies its Schaefer operation). -/
theorem six_absorb : AbsorbsLoss twoLangS ∧ AbsorbsLoss hornLangS ∧ AbsorbsLoss dualHornLangS ∧
    AbsorbsLoss xorLangS ∧ AbsorbsLoss onesLangS ∧ AbsorbsLoss zerosLangS :=
  ⟨fun h => h.2.2.2.2.1 twoLangS_maj, fun h => h.2.2.1 horn_and, fun h => h.2.2.2.1 dualHorn_or,
   fun h => h.2.2.2.2.2 xorL_min, fun h => h.2.1 ones_op1, fun h => h.1 zeros_op0⟩

/-- SET LAYER, every finite round: in 3-SAT's environment a round of its operations (projections) returns the
  candidates it was given, so the residual of the goal is the same at every finite round r. -/
theorem loss_stays_set_cnf {n : ℕ} (G S : Set (Fin n → Bool)) (r : ℕ) :
    residual G (roundSet cnfLangS S r) = residual G S := by rw [roundSet_cnf]

/-- and the same for every admissible delivery operator in every presentation (the residual only grows). -/
theorem loss_stays_set_presents {D : DOp} (hD : Admissible D) {Γ : LangS} (hΓ : PresentsSat Γ) {n : ℕ}
    (G S : Set (Fin n → Bool)) (r : ℕ) : residual G S ⊆ residual G (DSet D Γ S r) :=
  fun t ⟨hG, hS⟩ => ⟨hG, fun h => hS (dSet_sat hD hΓ S r h)⟩

/-- in the six the loss is folded into the first compression: no residual task, last round at round 0 at free n,
  no round 1 (any ρ). -/
theorem absorbed_last92 {Γ : LangS} (hΓ : AbsorbsLoss Γ) (ρ : ℚ) (k : ℕ) (t0 : (ℕ → ℕ) → ℕ)
    (ht0 : meets (fun f => f 0) (fun _ => k) t0) :
    Last92 Γ ρ (fun f => f 0) (fun _ => k) t0 ∧ ∀ W, ¬ MeetRound92 Γ ρ (fun f => f 0) (fun _ => k) t0 1 W :=
  step1_completes92 hΓ ρ _ _ _ ht0

/-- not absorbed: with any nonzero retained fraction the residual's task is open at every round, no last round. -/
theorem notAbsorbed_no_last92 {Γ : LangS} (hΓ : ¬ AbsorbsLoss Γ) {ρ : ℚ} (hρ : 0 < ρ) {xa kb t0 : (ℕ → ℕ) → ℕ}
    (hT : SecondCompressionTask xa kb) : ¬ Last92 Γ ρ xa kb t0 :=
  no_last92 (not_not.1 hΓ) hρ hT

/-- THE CHAIN keyed on absorption (3-SAT and every presentation: ¬AbsorbsLoss is a theorem). Only hCon. -/
theorem sat_side_chain_94 (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : ¬ AbsorbsLoss Γ) {ρ : ℚ}
    (hρ : 0 < ρ) : ¬ ClayDerives92 Γ ρ σ_SAT ∧ ¬ ClayDerives92 Γ ρ (∼σ_SAT) :=
  sat_side_chain_92 hCon (not_not.1 hΓ) hρ

theorem sat_side_chain_94_cnf (hCon : Entailment.Consistent 𝗣𝗔) {ρ : ℚ} (hρ : 0 < ρ) :
    ¬ ClayDerives92 cnfLangS ρ σ_SAT ∧ ¬ ClayDerives92 cnfLangS ρ (∼σ_SAT) :=
  sat_side_chain_94 hCon cnf_not_absorbs hρ

theorem sat_side_chain_94_presents (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : PresentsSat Γ) {ρ : ℚ}
    (hρ : 0 < ρ) : ¬ ClayDerives92 Γ ρ σ_SAT ∧ ¬ ClayDerives92 Γ ρ (∼σ_SAT) :=
  sat_side_chain_94 hCon (presents_not_absorbs hΓ) hρ

/-- AUDIT WITNESS (where the set layer stops): every set-layer fact about 3-SAT's environment holds (only
  projections, nothing absorbs the loss, the residual set is unchanged at every finite round), and still, if the
  retained amount fraction is 0, the clause closes at free n at round 0. The set-layer facts do not mention the
  amount, so they do not force the retained fraction of W to be positive. -/
theorem amount_link_not_from_sets (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) (ht0 : meets (fun f => f 0) (fun _ => k) t0) :
    OnlyProjectionsS cnfLangS ∧ ¬ AbsorbsLoss cnfLangS ∧
      (∀ {n : ℕ} (G S : Set (Fin n → Bool)) (r : ℕ), residual G (roundSet cnfLangS S r) = residual G S) ∧
      Last92 cnfLangS 0 (fun f => f 0) (fun _ => k) t0 ∧
      ¬ Last92 cnfLangS (1 / 100) (fun f => f 0) (fun _ => k) t0 := by
  refine ⟨onlyProjections_cnf, cnf_not_absorbs, fun G S r => loss_stays_set_cnf G S r,
    last92_closed0 (fun h => ?_) ht0, cnf_blocked92_free (by norm_num) k t0⟩
  rw [stepRetention_noSchaefer noSchaefer_cnf] at h
  exact residual_zero _ _ 0 h

end Limit


/-! ## DRAFT: "1 bit cannot keep up with 3-SAT's structure itself". The target-layer amount of a round is
  counted through the operations the environment supplies (its polymorphisms): one round = one application of the
  supplied operations to the current candidates. In an only-projections environment such a round settles nothing,
  so the whole amount is retained (fraction 1, a theorem). In the six, the Schaefer operation settles a new candidate
  in the first round, folding the loss into the first compression (fraction 0, a theorem). -/

section OneBit

/-- the environment's operations settle nothing: every round of its polymorphisms returns the given candidates. -/
def PolSettlesNothing (Γ : LangS) : Prop := ∀ (n : ℕ) (S : Set (Fin n → Bool)), roundStep Γ S = S

/-- only projections ⇒ the environment's operations settle nothing (any n, any candidates). -/
theorem polSettlesNothing_of_only {Γ : LangS} (hΓ : OnlyProjectionsS Γ) : PolSettlesNothing Γ := by
  intro n S
  ext t
  constructor
  · rintro (h | ⟨m, f, ts, hf, hts, rfl⟩)
    · exact h
    · obtain ⟨i, rfl⟩ := hΓ m f hf
      exact hts i
  · exact Or.inl

theorem polSettlesNothing_cnf : PolSettlesNothing cnfLangS := polSettlesNothing_of_only onlyProjections_cnf
theorem polSettlesNothing_presents {Γ : LangS} (hΓ : PresentsSat Γ) : PolSettlesNothing Γ :=
  polSettlesNothing_of_only (presents_onlyProjections hΓ)

/-- every finite round count: the candidates are unchanged, so the residual is unchanged. -/
theorem polSettles_rounds {Γ : LangS} (hΓ : PolSettlesNothing Γ) {n : ℕ} (S : Set (Fin n → Bool)) (r : ℕ) :
    roundSet Γ S r = S := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [roundSet, ih, hΓ n S]

theorem polSettles_new {Γ : LangS} (hΓ : PolSettlesNothing Γ) {m : ℕ} (f : (Fin m → Bool) → Bool)
    (hf : ClosedS Γ f) (ts : Fin m → Fin 3 → Bool) : ∃ i, ts i = fun j => f (fun i => ts i j) := by
  have h : (fun j => f (fun i => ts i j)) ∈ roundStep Γ (Set.range ts) :=
    Or.inr ⟨m, f, ts, hf, fun i => ⟨i, rfl⟩, rfl⟩
  rw [hΓ 3] at h
  exact h

/-- the six settle a new candidate in the first round (explicit candidates at n = 3). -/
theorem polSettlesNothing_noSchaefer {Γ : LangS} (hΓ : PolSettlesNothing Γ) : NoSchaefer Γ := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · have := polSettles_new hΓ op0 hc ![fun _ => true]; revert this; unfold op0; decide
  · have := polSettles_new hΓ op1 hc ![fun _ => false]; revert this; unfold op1; decide
  · have := polSettles_new hΓ opAnd hc ![![true, false, false], ![false, true, false]]
    revert this; unfold opAnd; decide
  · have := polSettles_new hΓ opOr hc ![![true, false, false], ![false, true, false]]
    revert this; unfold opOr; decide
  · have := polSettles_new hΓ opMaj hc ![![true, false, false], ![false, true, false], ![false, false, true]]
    revert this; unfold opMaj; decide
  · have := polSettles_new hΓ opMin hc ![![true, false, false], ![false, true, false], ![false, false, true]]
    revert this; unfold opMin; decide

theorem absorbs_not_polSettles {Γ : LangS} (hΓ : AbsorbsLoss Γ) : ¬ PolSettlesNothing Γ :=
  fun h => hΓ (polSettlesNothing_noSchaefer h)

open Classical in
/-- the retained fraction of the round's amount, counted through the environment's operations: 1 when they settle
  nothing; otherwise the step-1 value (0 when the loss is absorbed). -/
noncomputable def retention97 (Γ : LangS) : ℚ := if PolSettlesNothing Γ then 1 else stepRetention Γ 1

/-- 3-SAT and every presentation: the retained fraction is 1, by theorem (ρ = 0 is impossible here). -/
theorem retention97_only {Γ : LangS} (hΓ : OnlyProjectionsS Γ) : retention97 Γ = 1 := by
  unfold retention97; exact if_pos (polSettlesNothing_of_only hΓ)

theorem retention97_cnf : retention97 cnfLangS = 1 := retention97_only onlyProjections_cnf

/-- the six: retention 0, the loss folded into the first compression. -/
theorem retention97_absorbs {Γ : LangS} (hΓ : AbsorbsLoss Γ) : retention97 Γ = 0 := by
  unfold retention97; rw [if_neg (absorbs_not_polSettles hΓ)]; exact stepRetention_six hΓ 1

/-- any environment without the six: retention 1 (whichever branch). -/
theorem retention97_noSchaefer {Γ : LangS} (hΓ : NoSchaefer Γ) : retention97 Γ = 1 := by
  unfold retention97; split_ifs
  · rfl
  · exact stepRetention_noSchaefer hΓ 1

inductive MeetRound97 (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : ℕ → ((ℕ → ℕ) → ℕ) → Prop
  | start : MeetRound97 Γ xa kb t0 0 t0
  | again {i : ℕ} {W : (ℕ → ℕ) → ℕ} (j : (ℕ → ℕ) → ℕ) :
      MeetRound97 Γ xa kb t0 i W → meets xa kb W → ResidualOpen (retention97 Γ) xa kb i →
      (∀ f, j f < stepU xa kb f) → MeetRound97 Γ xa kb t0 (i + 1) (fun f => stepU xa kb f - j f)

def Last97 (Γ : LangS) (xa kb t0 : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ i W, MeetRound97 Γ xa kb t0 i W ∧ meets xa kb W ∧ ∀ W', ¬ MeetRound97 Γ xa kb t0 (i + 1) W'

theorem last97_closed0 {Γ : LangS} {xa kb t0 : (ℕ → ℕ) → ℕ} (h : ¬ ResidualOpen (retention97 Γ) xa kb 0)
    (ht0 : meets xa kb t0) : Last97 Γ xa kb t0 :=
  ⟨0, t0, .start, ht0, fun W' hW => by cases hW with | again _ _ _ hR _ => exact h hR⟩

/-- no last round without the six: retention 1 by theorem, residual open at every round by 命题 A. -/
theorem no_last97 {Γ : LangS} (hΓ : NoSchaefer Γ) {xa kb t0 : (ℕ → ℕ) → ℕ} (hT : SecondCompressionTask xa kb) :
    ¬ Last97 Γ xa kb t0 := by
  rintro ⟨i, W, hr, hm, hlast⟩
  refine hlast _ (.again (fun _ => 0) hr hm ?_ (fun f => polyBound_pos _ _))
  rw [retention97_noSchaefer hΓ]; exact residual_open_all one_pos hT i

theorem absorbed_last97 {Γ : LangS} (hΓ : AbsorbsLoss Γ) (xa kb t0 : (ℕ → ℕ) → ℕ) (ht0 : meets xa kb t0) :
    Last97 Γ xa kb t0 ∧ ∀ W, ¬ MeetRound97 Γ xa kb t0 1 W := by
  have h0 : ¬ ResidualOpen (retention97 Γ) xa kb 0 := by rw [retention97_absorbs hΓ]; exact residual_zero _ _ 0
  exact ⟨last97_closed0 h0 ht0, fun W h => by cases h with | again _ _ _ hR _ => exact h0 hR⟩

theorem staged_97 {Γ : LangS} (hΓ : NoSchaefer Γ) (k : ℕ) :
    (∀ (xa t0 : (ℕ → ℕ) → ℕ), (∃ B, ∀ f, inputLen (xa f) ≤ B) → meets xa (fun _ => k) t0 →
        Last97 Γ xa (fun _ => k) t0) ∧
      ∀ t0 : (ℕ → ℕ) → ℕ, ¬ Last97 Γ (fun f => f 0) (fun _ => k) t0 := by
  refine ⟨fun xa t0 ⟨B, hB⟩ ht0 => last97_closed0 (fun h => ?_) ht0,
    fun t0 => no_last97 hΓ (secondCompressionTask_of_propA k)⟩
  obtain ⟨f, -, -, hN, -⟩ := h (fun _ => 0) (B + 1)
  have := hB f; omega

theorem last97_whitebox (Γ : LangS) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    Last97 Γ (fun _ => x) (fun _ => k) (fun _ => t) ∧
      ∀ W, ¬ MeetRound97 Γ (fun _ => x) (fun _ => k) (fun _ => t) 1 W := by
  have h0 : ¬ ResidualOpen (retention97 Γ) (fun _ => x) (fun _ => k) 0 := fun h =>
    not_secondCompressionTask_closed x k (residual_window h)
  exact ⟨last97_closed0 h0 (fun _ => ht), fun W h => by cases h with | again _ _ _ hR _ => exact h0 hR⟩

theorem last97_n_one (k : ℕ) :
    Last97 cnfLangS (fun _ => Encodable.encode [false]) (fun _ => k)
      (fun _ => polyBound (Encodable.encode [false]) k) :=
  (last97_whitebox _ _ _ _ le_rfl).1

def ClaySteps97 (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          Last97 Γ (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1
            (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          Last97 Γ (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerives97 (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClaySteps97 Γ q.val

/-- THE CHAIN, no ratio parameter: neither end in any environment without the six. Only hCon. -/
theorem sat_side_chain_97 (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : NoSchaefer Γ) :
    ¬ ClayDerives97 Γ σ_SAT ∧ ¬ ClayDerives97 Γ (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact no_last97 hΓ (secondCompressionTask_exs m (w 1) τ hk) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact no_last97 hΓ (secondCompressionTask_target (w 0)) (hT Δ w x d hd)

theorem sat_side_chain_97_cnf (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives97 cnfLangS σ_SAT ∧ ¬ ClayDerives97 cnfLangS (∼σ_SAT) :=
  sat_side_chain_97 hCon noSchaefer_cnf

theorem sat_side_chain_97_presents (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : PresentsSat Γ) :
    ¬ ClayDerives97 Γ σ_SAT ∧ ¬ ClayDerives97 Γ (∼σ_SAT) :=
  sat_side_chain_97 hCon (noSchaefer_presents hΓ)

theorem sat_side_chain_97_nae (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives97 naeLangS σ_SAT ∧ ¬ ClayDerives97 naeLangS (∼σ_SAT) :=
  sat_side_chain_97 hCon noSchaefer_nae

theorem clayDerives97_verum (Γ : LangS) : ClayDerives97 Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

theorem cnf_blocked97_free (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) : ¬ Last97 cnfLangS (fun f => f 0) (fun _ => k) t0 :=
  no_last97 noSchaefer_cnf (secondCompressionTask_of_propA k)

theorem nae_blocked97_free (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) : ¬ Last97 naeLangS (fun f => f 0) (fun _ => k) t0 :=
  no_last97 noSchaefer_nae (secondCompressionTask_of_propA k)

theorem six_step1_free97 (t0 : (ℕ → ℕ) → ℕ) (k : ℕ) (ht0 : meets (fun f => f 0) (fun _ => k) t0) :
    Last97 twoLangS (fun f => f 0) (fun _ => k) t0 ∧ Last97 hornLangS (fun f => f 0) (fun _ => k) t0 ∧
    Last97 dualHornLangS (fun f => f 0) (fun _ => k) t0 ∧ Last97 xorLangS (fun f => f 0) (fun _ => k) t0 ∧
    Last97 onesLangS (fun f => f 0) (fun _ => k) t0 ∧ Last97 zerosLangS (fun f => f 0) (fun _ => k) t0 :=
  ⟨(absorbed_last97 six_absorb.1 _ _ _ ht0).1, (absorbed_last97 six_absorb.2.1 _ _ _ ht0).1,
   (absorbed_last97 six_absorb.2.2.1 _ _ _ ht0).1, (absorbed_last97 six_absorb.2.2.2.1 _ _ _ ht0).1,
   (absorbed_last97 six_absorb.2.2.2.2.1 _ _ _ ht0).1, (absorbed_last97 six_absorb.2.2.2.2.2 _ _ _ ht0).1⟩

/-- the audit witness is closed here: in 3-SAT's environment the retained fraction is not a parameter;
  it is 1 by theorem, and the clause is blocked at free n. -/
theorem amount_link_cnf97 (k : ℕ) (t0 : (ℕ → ℕ) → ℕ) :
    retention97 cnfLangS = 1 ∧ retention97 cnfLangS ≠ 0 ∧ ¬ Last97 cnfLangS (fun f => f 0) (fun _ => k) t0 :=
  ⟨retention97_cnf, by rw [retention97_cnf]; exact one_ne_zero, cnf_blocked97_free k t0⟩

/-- the read check (honest): reading instance bits builds a solution-writer at every n
  (read_bridge_counterexample (1)–(2)), while the environment's operations settle nothing from no candidates.
  The two counts differ: retention97 counts only the environment's operations. -/
theorem reads_vs_pol (n : ℕ) :
    (∀ j : Fin n, ∃ T : DTree (Fin n → Bool), ∀ b, T.eval b = solB b j) ∧
      roundStep cnfLangS (∅ : Set (Fin n → Bool)) = ∅ :=
  ⟨(read_bridge_counterexample n).1, polSettlesNothing_cnf n ∅⟩

/-- CORE: the projection construction itself, 1 bit per step. 3-SAT's environment supplies only
  projections (solution-combining, Pol). With only that construction, after EVERY finite round the residual is not
  folded into the compression: the residual set is unchanged and the retained fraction is positive (ρ = 1 > 0). -/
theorem proj_construction_keeps_residual {n : ℕ} (G S : Set (Fin n → Bool)) (hG : (residual G S).Nonempty) :
    (∀ r, residual G (roundSet cnfLangS S r) = residual G S) ∧
      (∀ r, (residual G (roundSet cnfLangS S r)).Nonempty) ∧ 0 < retention97 cnfLangS := by
  refine ⟨fun r => by rw [polSettles_rounds polSettlesNothing_cnf], fun r => ?_, ?_⟩
  · rw [polSettles_rounds polSettlesNothing_cnf]; exact hG
  · rw [retention97_cnf]; exact one_pos

/-- contrast: with majority / AND / OR / minority / a constant the same 1-bit round settles a new candidate
  (folds the loss into the first compression), and the retained fraction is 0. -/
theorem schaefer_construction_folds {Γ : LangS} (hΓ : AbsorbsLoss Γ) :
    ¬ PolSettlesNothing Γ ∧ retention97 Γ = 0 :=
  ⟨absorbs_not_polSettles hΓ, retention97_absorbs hΓ⟩

end OneBit


/-! ## DRAFT: the task is completed in its environment. For SAT(Γ) the environment is Γ with the
  construction it supplies (Pol Γ). Instance reading is folded in here, not excluded: at each white-box n reading
  completes; at free n the step data is the second compression (命题 A). Records where the reading route leaves
  the 3-SAT construction's theorem. -/

section InEnv

/-- at every white-box n, reading the instance completes: each output bit is a finite read tree, and the written
  assignment is a solution whenever one exists (paper 1.6/1.7, read_bridge_counterexample). -/
theorem reading_completes_whitebox (n : ℕ) :
    (∀ j : Fin n, ∃ T : DTree (Fin n → Bool), ∀ b, T.eval b = solB b j) ∧
      ∀ b : (Fin n → Bool) → Bool, (SolI (instB b)).Nonempty → solB b ∈ SolI (instB b) :=
  ⟨(read_bridge_counterexample n).1, (read_bridge_counterexample n).2.1⟩

/-- reading adds no operation to the environment's construction: Pol(3-SAT) is still projections, the
  construction's rounds are unchanged, and its retained fraction stays 1. -/
theorem reading_adds_no_pol :
    OnlyProjectionsS cnfLangS ∧ PolSettlesNothing cnfLangS ∧ retention97 cnfLangS = 1 :=
  ⟨onlyProjections_cnf, polSettlesNothing_cnf, retention97_cnf⟩

/-- staged for any route at the target layer: each white-box n closes at round 0 with no round 1; at free n the
  step data is the second compression and there is no last round. -/
theorem inEnv_staged (x k t : ℕ) (ht : t ≤ polyBound x k) (t0 : (ℕ → ℕ) → ℕ) :
    (Last97 cnfLangS (fun _ => x) (fun _ => k) (fun _ => t) ∧
        ∀ W, ¬ MeetRound97 cnfLangS (fun _ => x) (fun _ => k) (fun _ => t) 1 W) ∧
      SecondCompressionTask (fun f => f 0) (fun _ => k) ∧
      ¬ Last97 cnfLangS (fun f => f 0) (fun _ => k) t0 :=
  ⟨last97_whitebox cnfLangS x k t ht, secondCompressionTask_of_propA k, cnf_blocked97_free k t0⟩

open Classical in
/-- AUDIT: the retained fraction if the reading route is counted in the environment (per white-box instance):
  0 when the read writer has settled the goal (or there is no goal to settle). -/
noncomputable def readRetention {n : ℕ} (b : (Fin n → Bool) → Bool) : ℚ :=
  if solB b ∈ SolI (instB b) ∨ SolI (instB b) = ∅ then 0 else 1

/-- with reading counted, the retained fraction is 0 at EVERY white-box instance. -/
theorem readRetention_zero {n : ℕ} (b : (Fin n → Bool) → Bool) : readRetention b = 0 := by
  unfold readRetention
  rw [if_pos]
  by_cases h : (SolI (instB b)).Nonempty
  · exact Or.inl ((reading_completes_whitebox n).2 b h)
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.1 h)

/-- the two counts side by side: the environment's construction retains 1, the reading route retains 0 at
  each white-box instance. The chain uses the first. -/
theorem two_counts {n : ℕ} (b : (Fin n → Bool) → Bool) :
    retention97 cnfLangS = 1 ∧ readRetention b = 0 :=
  ⟨retention97_cnf, readRetention_zero b⟩

/-- the endpoint chain is unchanged (sat_side_chain_97_cnf), only hCon. -/
theorem sat_side_chain_inEnv (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives97 cnfLangS σ_SAT ∧ ¬ ClayDerives97 cnfLangS (∼σ_SAT) :=
  sat_side_chain_97_cnf hCon

end InEnv


/-! ## DRAFT: the task's environment IS 3-SAT, identified with (Γ, Pol Γ) by the Galois
  correspondence. Pol(3-SAT) = projections is what makes it the 3-SAT environment; a construction using an
  operation outside Pol Γ belongs to a different environment (different Inv). Also classifies instance reading. -/

section Identity

/-- the 3-SAT environment's construction is exactly the projections. -/
theorem env_identity_cnf {m : ℕ} (f : (Fin m → Bool) → Bool) :
    ClosedS cnfLangS f ↔ ∃ i : Fin m, f = fun t => t i := by
  constructor
  · exact onlyProjections_cnf m f
  · rintro ⟨i, rfl⟩ R _; exact closed_proj R.2 i

/-- Galois: Pol(3-SAT) = projections, and so its Inv is every relation (with equality). The environment is
  determined by its Pol. -/
theorem env_galois_threeSAT :
    OnlyProjections threeSATLang ∧
      ∀ (w : ℕ) (R : (Fin w → Bool) → Bool), PPDefinable (⟨2, eqRel2⟩ :: threeSATLang) R := by
  have h : OnlyProjections threeSATLang := fun m f hf => by
    obtain ⟨i, hi⟩ := pol_threeSAT_proj f hf; exact ⟨i, funext hi⟩
  exact ⟨h, (galois_pair threeSATLang).1 h⟩

/-- a construction using an operation outside the projections is not in the 3-SAT environment: any language
  closed under it does not present SAT. -/
theorem leaving_env {Γ : LangS} {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : ClosedS Γ f)
    (hnp : ∀ i : Fin m, f ≠ fun t => t i) : ¬ PresentsSat Γ := by
  intro hΓ
  obtain ⟨i, hi⟩ := presents_onlyProjections hΓ m f hf
  exact hnp i hi

/-- so the six's operations each leave the 3-SAT environment. -/
theorem six_leave_env {Γ : LangS} (hΓ : AbsorbsLoss Γ) : ¬ PresentsSat Γ :=
  fun h => hΓ (noSchaefer_presents h)

/-- within the 3-SAT environment (every presentation), counting over the environment's construction is counting
  over projections, retained fraction 1, by theorem. -/
theorem env_count_identity {Γ : LangS} (hΓ : PresentsSat Γ) :
    PolSettlesNothing Γ ∧ retention97 Γ = 1 :=
  ⟨polSettlesNothing_presents hΓ, retention97_only (presents_onlyProjections hΓ)⟩

/-- CLASSIFICATION OF READING: reading the instance does not change the environment. At every n the read writer
  completes, while 3-SAT's language still presents SAT and its Pol is still projections. Reading is not an
  operation on candidate solutions, so the identity (Γ, Pol Γ) neither contains nor excludes it: it is the rule 1.1
  interface, the same in every environment. -/
theorem reading_keeps_env (n : ℕ) :
    (∀ b : (Fin n → Bool) → Bool, (SolI (instB b)).Nonempty → solB b ∈ SolI (instB b)) ∧
      PresentsSat cnfLangS ∧ OnlyProjectionsS cnfLangS ∧ readRetention (n := n) (fun _ => true) = 0 :=
  ⟨(reading_completes_whitebox n).2, presentsSat_cnf, onlyProjections_cnf, readRetention_zero _⟩

theorem sat_side_chain_identity (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives97 cnfLangS σ_SAT ∧ ¬ ClayDerives97 cnfLangS (∼σ_SAT) :=
  sat_side_chain_97_cnf hCon

end Identity


/-! ## DRAFT: 写得下但是算不完. The reading route is GRANTED (writable, fits); nothing here negates
  fits. Under 1.1–1.3 (2.2.1 steps 3–4) reading the compressed result is itself counted in the same window, in the
  same 3-SAT environment; at free n its task is again the second compression. -/

section Writable

/-- math layer (day-one model, dayone_pure_math_one_step): with the step unit free, SAT is WRITTEN as one
  step for every x, and that one step is within n^k+k for every k. -/
theorem math_layer_writable :
    (∃ g : ℕ → Bool, ∀ x, g x = true ↔ SatNat x) ∧ ∀ x k, 1 ≤ polyBound x k := by
  classical
  exact ⟨⟨fun x => decide (SatNat x), fun x => by simp⟩, fun x k => polyBound_pos x k⟩

/-- the reading route is granted at every white-box n: it writes a solution whenever one exists. -/
theorem reading_granted (n : ℕ) :
    ∀ b : (Fin n → Bool) → Bool, (SolI (instB b)).Nonempty → solB b ∈ SolI (instB b) :=
  (reading_completes_whitebox n).2

/-- under 1.1 (one cell per step) the one-block step is read cell by cell: while j < U cells are read the rest is
  positive, and the window U itself is not bounded at fixed k ≥ 1 (dayone_block_under_clay). -/
theorem reading_by_cells (k : ℕ) (hk : 1 ≤ k) :
    (∀ x j, j < polyBound x k → 0 < polyBound x k - j) ∧ ∀ T : ℕ, ∃ x, T < polyBound x k := by
  refine ⟨fun x j hj => Nat.sub_pos_of_lt hj, fun T => ?_⟩
  have hU := (secondCompressionTask_iff_unbounded _ _).1 (secondCompressionTask_of_propA k)
  obtain ⟨f, -, hN⟩ := hU (fun _ => 0) (T + 1)
  refine ⟨f 0, ?_⟩
  unfold polyBound
  have : inputLen (f 0) ≤ inputLen (f 0) ^ k := Nat.le_self_pow (by omega) _
  omega

/-- the reading round's task at the step's data is the residual's task of that data: at free n it is the second
  compression (命题 A), at every positive retention. -/
theorem reading_round_task {ρ : ℚ} (hρ : 0 < ρ) (k : ℕ) (i : ℕ) :
    ResidualOpen ρ (fun f => f 0) (fun _ => k) i ∧ SecondCompressionTask (fun f => f 0) (fun _ => k) :=
  ⟨residual_open_all hρ (secondCompressionTask_of_propA k) i, secondCompressionTask_of_propA k⟩

/-- the reading round is in the same environment (reading adds no Pol operation), so its retained fraction
  is the environment's: 1. -/
theorem reading_round_same_env : PresentsSat cnfLangS ∧ retention97 cnfLangS = 1 :=
  ⟨presentsSat_cnf, retention97_cnf⟩

/-- 写得下但是算不完: granted a writable reading route whose count c fits n^k+k at EVERY data, the clause at free n
  still has no last round, while each white-box n (n = 1 included) closes at round 0. -/
theorem writable_not_completed (k : ℕ) (c : (ℕ → ℕ) → ℕ) (hc : meets (fun f => f 0) (fun _ => k) c)
    (x : ℕ) (hx : c (fun _ => x) ≤ polyBound x k) :
    meets (fun f => f 0) (fun _ => k) c ∧ ¬ Last97 cnfLangS (fun f => f 0) (fun _ => k) c ∧
      Last97 cnfLangS (fun _ => x) (fun _ => k) (fun _ => c (fun _ => x)) :=
  ⟨hc, cnf_blocked97_free k c, (last97_whitebox cnfLangS x k _ hx).1⟩

/-- such a fitting count exists (the grant is satisfiable): c = n^k+k itself. -/
theorem writable_exists (k : ℕ) : ∃ c, meets (fun f => f 0) (fun _ => k) c :=
  ⟨fun f => polyBound (f 0) k, fun _ => le_rfl⟩

theorem sat_side_chain_writable (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives97 cnfLangS σ_SAT ∧ ¬ ClayDerives97 cnfLangS (∼σ_SAT) :=
  sat_side_chain_97_cnf hCon

end Writable


/-! ## DRAFT: two measures. (a) math-layer WRITTEN length: cells of a subdivided object, each cell may
  carry m ≥ 1 bits (day-one model,: the unit is not locked to 1 bit). (b) rule 1.1 read-out count: one bit
  per step. 'Writable' is (a) within n^k+k; '算完' is (b): actually reading out what was written. -/

section TwoMeasures

/-- a math-layer written object: the list of cell sizes (bits carried by each cell). -/
abbrev Written := List ℕ

def cellsOf (w : Written) : ℕ := w.length
def bitsOf (w : Written) : ℕ := w.sum

/-- writable in the math layer: the number of cells fits the window. -/
def WritableIn (U : ℕ) (w : Written) : Prop := cellsOf w ≤ U

/-- READ-OUT COUNTING (about the written object only): reading a cell's m bits on fewer than m positions leaves
  two different contents that read the same, so the read-out has not read out what was written. -/
theorem readout_needs_all {m : ℕ} (P : Finset (Fin m)) (hP : P.card < m) :
    ∃ c c' : Fin m → Bool, c ≠ c' ∧ ∀ i ∈ P, c i = c' i := by
  classical
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset (Fin m)), j ∉ P := by
    by_contra h
    push_neg at h
    have : (Finset.univ : Finset (Fin m)) ⊆ P := fun j hj => h j hj
    have := Finset.card_le_card this
    simp at this; omega
  refine ⟨fun _ => false, Function.update (fun _ => false) j true, fun h => ?_, fun i hi => ?_⟩
  · have := congrFun h j; simp at this
  · have : i ≠ j := fun e => hj (e ▸ hi)
    simp [Function.update_of_ne this]

/-- so the 1-bit read-out count of a written object is its bit count; while j of them are read, the rest is
  positive. -/
theorem readout_residual (w : Written) (j : ℕ) (hj : j < bitsOf w) : 0 < bitsOf w - j := Nat.sub_pos_of_lt hj

theorem sum_all_one : ∀ w : List ℕ, (∀ m ∈ w, m = 1) → w.sum = w.length
  | [], _ => rfl
  | a :: w, h => by
    rw [List.sum_cons, List.length_cons, h a (by simp), sum_all_one w (fun m hm => h m (by simp [hm]))]
    omega

theorem length_le_sum : ∀ w : List ℕ, (∀ m ∈ w, 1 ≤ m) → w.length ≤ w.sum
  | [], _ => le_rfl
  | a :: w, h => by
    have ha := h a (by simp)
    have := length_le_sum w (fun m hm => h m (by simp [hm]))
    rw [List.sum_cons, List.length_cons]; omega

/-- the two measures differ exactly by the cells carrying more than one bit. -/
theorem cells_le_bits (w : Written) (h : ∀ m ∈ w, 1 ≤ m) : cellsOf w ≤ bitsOf w := length_le_sum w h

/-- a 1-bit written object: written length = read-out count, so writable ⇒ read out within the window (算完). -/
theorem onebit_written_completes (U : ℕ) (w : Written) (h1 : ∀ m ∈ w, m = 1) (hw : WritableIn U w) :
    bitsOf w ≤ U := by
  unfold WritableIn cellsOf at hw; unfold bitsOf; rw [sum_all_one w h1]; exact hw

/-- the measure difference is satisfiable: one subdivided cell carrying U+1 bits is writable (1 cell) and its
  read-out count is not within U. -/
theorem writable_compressed_exists (U : ℕ) (hU : 1 ≤ U) :
    WritableIn U [U + 1] ∧ U < bitsOf [U + 1] := by
  simp [WritableIn, cellsOf, bitsOf]; omega

/-- the read-out task at the step's data: the written object's bit count is not within n^k+k on the unbounded
  n-range at the fixed k. -/
def ReadOutOpen (wr : (ℕ → ℕ) → Written) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ (g : ℕ → ℕ) (N : ℕ), ∃ f, kb f = kb g ∧ N ≤ inputLen (xa f) ∧ polyBound (xa f) (kb g) < bitsOf (wr f)

/-- the read-out task is again the second compression (unbounded n-range at the fixed k), hence by the residual
  theorem it is open at every round: no last round. -/
theorem readOut_is_task {wr : (ℕ → ℕ) → Written} {xa kb : (ℕ → ℕ) → ℕ} (h : ReadOutOpen wr xa kb) :
    SecondCompressionTask xa kb ∧ ∀ {ρ : ℚ}, 0 < ρ → ∀ i, ResidualOpen ρ xa kb i := by
  have hT : SecondCompressionTask xa kb := by
    rw [secondCompressionTask_iff_unbounded]
    intro g N; obtain ⟨f, hk, hN, -⟩ := h g N; exact ⟨f, hk, hN⟩
  exact ⟨hT, fun hρ i => residual_open_all hρ hT i⟩

/-- at white-box data there is no read-out task (the range is bounded): it finishes; n = 1 included. -/
theorem readOut_whitebox (wr : (ℕ → ℕ) → Written) (x k : ℕ) :
    ¬ ReadOutOpen wr (fun _ => x) (fun _ => k) := by
  intro h
  obtain ⟨f, -, hN, -⟩ := h (fun _ => 0) (inputLen x + 1)
  simp only at hN
  omega

/-- the read-out task is satisfiable at free n (non-emptiness): the one-cell object carrying n^k+k+1 bits. -/
theorem readOut_free_exists (k : ℕ) :
    ReadOutOpen (fun f => [polyBound (f 0) k + 1]) (fun f => f 0) (fun _ => k) := by
  intro g N
  obtain ⟨f, hk, hN⟩ := (secondCompressionTask_iff_unbounded _ _).1 (secondCompressionTask_of_propA k) g N
  exact ⟨f, hk, hN, by simp [bitsOf]⟩

/-- a 1-bit written object that is writable at every data has no read-out task: it is read out (算完). -/
theorem onebit_no_readOut (wr : (ℕ → ℕ) → Written) (xa kb : (ℕ → ℕ) → ℕ)
    (h1 : ∀ f, ∀ m ∈ wr f, m = 1) (hw : ∀ f, WritableIn (polyBound (xa f) (kb f)) (wr f)) :
    ¬ ReadOutOpen wr xa kb := by
  intro h
  obtain ⟨f, hk, -, hlt⟩ := h (fun _ => 0) 0
  have := onebit_written_completes _ _ (h1 f) (hw f)
  rw [hk] at this; omega

/-! ### the EQUATION. A reading round that fits n^k+k on every datum IS the re-compression after
  step one: the whole task, for all n, into one window. It is not an alternative route. -/

/-- the second compression completed as a window condition: the whole task, at every datum, in one window. -/
def SecondCompressionFits (xa kb c : (ℕ → ℕ) → ℕ) : Prop := meets xa kb c

/-- THE EQUATION (same meaning, by the rule encoding): fitting on every datum ⇔ the second compression fits. -/
theorem reading_fits_iff_second_compression (xa kb c : (ℕ → ℕ) → ℕ) :
    meets xa kb c ↔ SecondCompressionFits xa kb c := Iff.rfl

/-- so the reading round's 算完 is the second compression's 算完 in 3-SAT's environment, with the environment's
  retention (theorem, no separate assignment for reading): at free n no last round; at white-box n it finishes. -/
theorem reading_is_second_compression (k : ℕ) (c : (ℕ → ℕ) → ℕ)
    (hc : SecondCompressionFits (fun f => f 0) (fun _ => k) c) (x : ℕ) (hx : c (fun _ => x) ≤ polyBound x k) :
    SecondCompressionFits (fun f => f 0) (fun _ => k) c ∧ retention97 cnfLangS = 1 ∧
      ¬ Last97 cnfLangS (fun f => f 0) (fun _ => k) c ∧
      Last97 cnfLangS (fun _ => x) (fun _ => k) (fun _ => c (fun _ => x)) :=
  ⟨hc, retention97_cnf, cnf_blocked97_free k c, (last97_whitebox cnfLangS x k _ hx).1⟩

/-- written but 1 bit does not carry it to a last round: a written object whose 1-bit read-out is open at free n
  hands the second compression, and the clause there has no last round (any handed count). -/
theorem written_not_carried {wr : (ℕ → ℕ) → Written} {k : ℕ}
    (h : ReadOutOpen wr (fun f => f 0) (fun _ => k)) (c : (ℕ → ℕ) → ℕ) :
    SecondCompressionTask (fun f => f 0) (fun _ => k) ∧ ¬ Last97 cnfLangS (fun f => f 0) (fun _ => k) c :=
  ⟨(readOut_is_task h).1, no_last97 noSchaefer_cnf (readOut_is_task h).1⟩

/-- AUDIT: the gap between 'fits' and '算完' in the clause is the residual's task, which at free n does not
  mention the handed count at all. -/
theorem fits_vs_last_gap (k : ℕ) :
    (∃ c, SecondCompressionFits (fun f => f 0) (fun _ => k) c) ∧
      ResidualOpen (retention97 cnfLangS) (fun f => f 0) (fun _ => k) 0 := by
  refine ⟨writable_exists k, ?_⟩
  rw [retention97_cnf]; exact residual_open_all one_pos (secondCompressionTask_of_propA k) 0

theorem sat_side_chain_twoMeasures (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives97 cnfLangS σ_SAT ∧ ¬ ClayDerives97 cnfLangS (∼σ_SAT) :=
  sat_side_chain_97_cnf hCon

end TwoMeasures


/-! ## DRAFT: the delivered step count is the OUTPUT of the second-compression computation. By paper
  2.2.1 steps 3–4 (1.2: making the task fit is itself a computation; 1.1: one step per cell; 1.3: its steps count
  within n^k+k; 2.2.4 point 8) a fitting count is not handed over freely: it is delivered only as a completed run
  (last round) of that computation. 算不完 appears only as 'no last round'. -/

section Output

/-- a delivered count: it fits the window AND it is the output of a completed run of the second-compression
  computation (the fitting process counted by 1.2, completed in the 2.2.1 steps 3–4 loop). -/
def DeliveredOut (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ) : Prop := meets xa kb c ∧ Last97 Γ xa kb c

/-- without the six, at data handing the second compression, no count is a delivered output: no last round. -/
theorem deliveredOut_none {Γ : LangS} (hΓ : NoSchaefer Γ) {xa kb : (ℕ → ℕ) → ℕ}
    (hT : SecondCompressionTask xa kb) (c : (ℕ → ℕ) → ℕ) : ¬ DeliveredOut Γ xa kb c :=
  fun h => no_last97 hΓ hT h.2

theorem deliveredOut_cnf_free (k : ℕ) (c : (ℕ → ℕ) → ℕ) :
    ¬ DeliveredOut cnfLangS (fun f => f 0) (fun _ => k) c :=
  deliveredOut_none noSchaefer_cnf (secondCompressionTask_of_propA k) c

theorem deliveredOut_nae_free (k : ℕ) (c : (ℕ → ℕ) → ℕ) :
    ¬ DeliveredOut naeLangS (fun f => f 0) (fun _ => k) c :=
  deliveredOut_none noSchaefer_nae (secondCompressionTask_of_propA k) c

/-- a fitting function exists at free n (so the clause is not about non-existence of fitting counts), and none of
  them is a delivered output of the second compression. -/
theorem fitting_is_not_output (k : ℕ) :
    (∃ c, meets (fun f => f 0) (fun _ => k) c) ∧
      ∀ c, ¬ DeliveredOut cnfLangS (fun f => f 0) (fun _ => k) c :=
  ⟨writable_exists k, deliveredOut_cnf_free k⟩

/-- white-box n (n = 1 included): delivered at round 0 (non-emptiness). -/
theorem deliveredOut_whitebox (Γ : LangS) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    DeliveredOut Γ (fun _ => x) (fun _ => k) (fun _ => t) :=
  ⟨fun _ => ht, (last97_whitebox Γ x k t ht).1⟩

theorem deliveredOut_n_one (k : ℕ) :
    DeliveredOut cnfLangS (fun _ => Encodable.encode [false]) (fun _ => k)
      (fun _ => polyBound (Encodable.encode [false]) k) :=
  deliveredOut_whitebox _ _ _ _ le_rfl

/-- the six: the loss folded into the first compression, delivered at step 1 at every data incl. free n. -/
theorem deliveredOut_six {Γ : LangS} (hΓ : AbsorbsLoss Γ) (xa kb c : (ℕ → ℕ) → ℕ) (hc : meets xa kb c) :
    DeliveredOut Γ xa kb c :=
  ⟨hc, (absorbed_last97 hΓ xa kb c hc).1⟩

theorem six_deliveredOut_free (k : ℕ) (c : (ℕ → ℕ) → ℕ) (hc : meets (fun f => f 0) (fun _ => k) c) :
    DeliveredOut twoLangS (fun f => f 0) (fun _ => k) c ∧ DeliveredOut hornLangS (fun f => f 0) (fun _ => k) c ∧
    DeliveredOut dualHornLangS (fun f => f 0) (fun _ => k) c ∧
    DeliveredOut xorLangS (fun f => f 0) (fun _ => k) c ∧
    DeliveredOut onesLangS (fun f => f 0) (fun _ => k) c ∧ DeliveredOut zerosLangS (fun f => f 0) (fun _ => k) c :=
  ⟨deliveredOut_six six_absorb.1 _ _ _ hc, deliveredOut_six six_absorb.2.1 _ _ _ hc,
   deliveredOut_six six_absorb.2.2.1 _ _ _ hc, deliveredOut_six six_absorb.2.2.2.1 _ _ _ hc,
   deliveredOut_six six_absorb.2.2.2.2.1 _ _ _ hc, deliveredOut_six six_absorb.2.2.2.2.2 _ _ _ hc⟩

def ClayStepsOutput (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          DeliveredOut Γ (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1
            (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          DeliveredOut Γ (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

def ClayDerivesOutput (Γ : LangS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsOutput Γ q.val

/-- THE CHAIN on delivered outputs: neither end, only hCon. -/
theorem sat_side_chain_output (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : NoSchaefer Γ) :
    ¬ ClayDerivesOutput Γ σ_SAT ∧ ¬ ClayDerivesOutput Γ (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact deliveredOut_none hΓ (secondCompressionTask_exs m (w 1) τ hk) _ (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact deliveredOut_none hΓ (secondCompressionTask_target (w 0)) _ (hT Δ w x d hd)

theorem sat_side_chain_output_cnf (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesOutput cnfLangS σ_SAT ∧ ¬ ClayDerivesOutput cnfLangS (∼σ_SAT) :=
  sat_side_chain_output hCon noSchaefer_cnf

theorem sat_side_chain_output_presents (hCon : Entailment.Consistent 𝗣𝗔) {Γ : LangS} (hΓ : PresentsSat Γ) :
    ¬ ClayDerivesOutput Γ σ_SAT ∧ ¬ ClayDerivesOutput Γ (∼σ_SAT) :=
  sat_side_chain_output hCon (noSchaefer_presents hΓ)

theorem sat_side_chain_output_nae (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesOutput naeLangS σ_SAT ∧ ¬ ClayDerivesOutput naeLangS (∼σ_SAT) :=
  sat_side_chain_output hCon noSchaefer_nae

theorem clayDerivesOutput_verum (Γ : LangS) : ClayDerivesOutput Γ ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

end Output


/-! ## DRAFT: the environment READ OFF the sentence. envOfFormula ρ:= the relations every CSP
  presentation of ρ's predicate must contain. For σ_SAT's satFormula (general CNF-SAT, satNat_iff_SATΓ) this is a
  derived language: it contains every 3-clause relation and lies inside cnfLangS (theorems), so its polymorphisms
  are projections. The chain is restated with NO environment parameter. -/

section EnvSentence

/-- the environment read off a predicate formula: what every presentation of it as SAT(Γ) contains. -/
def envOfFormula (ρ : ArithmeticSemisentence 1) : LangS :=
  {R | ∀ Γ : LangS, (∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) → R ∈ Γ}

/-- σ_SAT's environment. -/
noncomputable def envOfSat : LangS := envOfFormula satFormula

/-- satFormula decides general CNF-SAT on the decoded instance (any clause width). -/
theorem satFormula_is_cnfSat (x : ℕ) : satFormula.Evalb ![x] ↔ SatNat x ∧ SATΓ cnfLangS x :=
  ⟨fun h => ⟨(satFormula_spec x).1 h, satFormula_csp x |>.1 h⟩, fun h => (satFormula_spec x).2 h.1⟩

theorem envOfSat_sub_cnf : envOfSat ⊆ cnfLangS := fun _ hR => hR cnfLangS presentsSat_cnf

theorem threeSAT_sub_envOfSat : ofLang threeSATLang ⊆ envOfSat :=
  fun _ hR _ hΓ => threeSAT_sub_of_presents hΓ hR

/-- σ_SAT's environment is projection-only: derived from the sentence (3-clauses forced into every presentation,
  pol_threeSAT_proj). -/
theorem envOfSat_only : OnlyProjectionsS envOfSat :=
  onlyProjectionsS_mono threeSAT_sub_envOfSat ((onlyProjectionsS_ofLang _).2 onlyProjections_threeSAT)

theorem envOfSat_noSchaefer : NoSchaefer envOfSat := noSchaefer_of_only envOfSat_only
theorem envOfSat_not_absorbs : ¬ AbsorbsLoss envOfSat := onlyProj_not_absorbs envOfSat_only

/-- same polymorphisms as cnfLangS (both are exactly the projections). -/
theorem envOfSat_pol_eq {m : ℕ} (f : (Fin m → Bool) → Bool) : ClosedS envOfSat f ↔ ClosedS cnfLangS f := by
  constructor
  · intro hf; obtain ⟨i, rfl⟩ := envOfSat_only m f hf; exact (env_identity_cnf _).2 ⟨i, rfl⟩
  · intro hf; exact galois_carve envOfSat_sub_cnf f hf

def ClayDerivesS (φ : Sentence ℒₒᵣ) : Prop := ClayDerivesOutput envOfSat φ

/-- THE CHAIN with no environment parameter: the environment is read off σ_SAT. Only hCon. -/
theorem sat_side_chain_S (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesS σ_SAT ∧ ¬ ClayDerivesS (∼σ_SAT) :=
  sat_side_chain_output hCon envOfSat_noSchaefer

theorem clayDerivesS_verum : ClayDerivesS ⊤ := clayDerivesOutput_verum envOfSat

theorem deliveredS_whitebox (x k t : ℕ) (ht : t ≤ polyBound x k) :
    DeliveredOut envOfSat (fun _ => x) (fun _ => k) (fun _ => t) := deliveredOut_whitebox _ x k t ht

theorem deliveredS_n_one (k : ℕ) :
    DeliveredOut envOfSat (fun _ => Encodable.encode [false]) (fun _ => k)
      (fun _ => polyBound (Encodable.encode [false]) k) := deliveredOut_whitebox _ _ _ _ le_rfl

theorem deliveredS_free_none (k : ℕ) (c : (ℕ → ℕ) → ℕ) :
    ¬ DeliveredOut envOfSat (fun f => f 0) (fun _ => k) c :=
  deliveredOut_none envOfSat_noSchaefer (secondCompressionTask_of_propA k) c

/-! ### the 2-SAT sentence-level analogue: the environment read off sat2Formula absorbs the loss -/

noncomputable def envOf2Sat : LangS := envOfFormula sat2Formula

theorem envOf2Sat_sub_two : envOf2Sat ⊆ twoLangS := fun _ hR => hR twoLangS sat2Formula_spec

/-- read off the 2-SAT formula: majority-closed (carved from twoLangS), so the loss is folded at step 1. -/
theorem envOf2Sat_absorbs : AbsorbsLoss envOf2Sat :=
  fun h => h.2.2.2.2.1 (galois_carve envOf2Sat_sub_two opMaj twoLangS_maj)

theorem envOf2Sat_delivers_free (k : ℕ) (c : (ℕ → ℕ) → ℕ) (hc : meets (fun f => f 0) (fun _ => k) c) :
    DeliveredOut envOf2Sat (fun f => f 0) (fun _ => k) c :=
  deliveredOut_six envOf2Sat_absorbs _ _ _ hc

end EnvSentence


/-! ## DRAFT: opening definitions contain ONLY rules 1.1–1.3 applied to the FITTING PROCESS of the t-cell
  step (the process of putting the step's task into n^k+k), plus the derivation-step structure. No DeliveredOut,
  Last97, MeetRound97, ResidualOpen, retention or no-last-round in the opening definitions. The clause is DERIVED
  afterwards (paper 2.2.1 steps 3–4). No machine appears. -/

section RulesDerive

/-! ### opening definitions (rules only) -/

/-- the step's task still has to be put into the window: at the fixed k (Clay 1.3: k fixed once) the n the step's
  data ranges over is not bounded (each n a white box, paper 1.7). -/
def FitOpen (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ (g : ℕ → ℕ) (N : ℕ), ∃ f, kb f = kb g ∧ N ≤ inputLen (xa f)

/-- the fitting task handed in environment Γ: the task still has to be put into the window and the environment's
  own construction does not fold it into the first compression. -/
def TaskHanded (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) : Prop := FitOpen xa kb ∧ ¬ AbsorbsLoss Γ

/-- rules 1.1–1.3 on the fitting process. A fitting process with count c (1.1: one step per cell) is completed
  when its count is within n^k+k at every datum (1.3) and
  * `direct`: no fitting task is handed, or
  * `fitted` (1.2: the process of making the task fit is itself a computation, of the same task, subject to the same
    rules): the fitting process of that task is itself completed. -/
inductive FitDone (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) : ((ℕ → ℕ) → ℕ) → Prop
  | direct {c : (ℕ → ℕ) → ℕ} : ¬ TaskHanded Γ xa kb → meets xa kb c → FitDone Γ xa kb c
  | fitted {c c' : (ℕ → ℕ) → ℕ} : TaskHanded Γ xa kb → FitDone Γ xa kb c' → meets xa kb c → FitDone Γ xa kb c

def ClayStepsRule (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          FitDone Γ (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1
            (exsData &m (Rew.bShift (w 1)) τ).2.2) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          FitDone Γ (targetData (w 0)).1 (targetData (w 0)).2.1 (targetData (w 0)).2.2)

/-- derivable under the rules, in the environment read off σ_SAT. -/
def ClayDerivesRule (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRule envOfSat q.val

/-! ### derived (steps 3–4) -/

theorem fitOpen_iff_task (xa kb : (ℕ → ℕ) → ℕ) : FitOpen xa kb ↔ SecondCompressionTask xa kb :=
  (secondCompressionTask_iff_unbounded xa kb).symm

/-- step 3–4 core: when the fitting task is handed, the fitting process is never completed (the fitting of the
  fitting is the same task). No last round, derived by induction on the rules. -/
theorem fitDone_none {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} (h : TaskHanded Γ xa kb) (c : (ℕ → ℕ) → ℕ) :
    ¬ FitDone Γ xa kb c := by
  intro hd
  induction hd with
  | direct hn _ => exact hn h
  | fitted _ _ _ ih => exact ih

theorem fitDone_iff_direct (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ) :
    FitDone Γ xa kb c ↔ ¬ TaskHanded Γ xa kb ∧ meets xa kb c := by
  constructor
  · intro hd
    by_cases h : TaskHanded Γ xa kb
    · exact absurd hd (fitDone_none h c)
    · cases hd with
      | direct hn hm => exact ⟨hn, hm⟩
      | fitted ht _ _ => exact absurd ht h
  · rintro ⟨hn, hm⟩; exact .direct hn hm

/-- THE CLAUSE, DERIVED: rule-completion of the fitting process is exactly DeliveredOut (fits ∧ last round of
  the residual loop), in every environment. -/
theorem fitDone_iff_deliveredOut (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ) :
    FitDone Γ xa kb c ↔ DeliveredOut Γ xa kb c := by
  rw [fitDone_iff_direct]
  by_cases hΓ : NoSchaefer Γ
  · have hT : TaskHanded Γ xa kb ↔ SecondCompressionTask xa kb :=
      ⟨fun h => (fitOpen_iff_task _ _).1 h.1, fun h => ⟨(fitOpen_iff_task _ _).2 h, fun ha => ha hΓ⟩⟩
    rw [hT]
    constructor
    · rintro ⟨hn, hm⟩
      refine ⟨hm, last97_closed0 (fun hR => hn (residual_window hR)) hm⟩
    · rintro ⟨hm, hl⟩
      exact ⟨fun hS => no_last97 hΓ hS hl, hm⟩
  · have hA : AbsorbsLoss Γ := hΓ
    constructor
    · rintro ⟨-, hm⟩; exact deliveredOut_six hA _ _ _ hm
    · rintro ⟨hm, -⟩; exact ⟨fun h => h.2 hA, hm⟩

theorem clayStepsRule_iff (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) :
    ClayStepsRule Γ p ↔ ClayStepsOutput Γ p := by
  unfold ClayStepsRule ClayStepsOutput
  simp only [fitDone_iff_deliveredOut]

theorem clayDerivesRule_iff (φ : Sentence ℒₒᵣ) : ClayDerivesRule φ ↔ ClayDerivesS φ := by
  unfold ClayDerivesRule ClayDerivesS ClayDerivesOutput
  simp only [clayStepsRule_iff]

theorem envOfSat_handed {xa kb : (ℕ → ℕ) → ℕ} (h : SecondCompressionTask xa kb) : TaskHanded envOfSat xa kb :=
  ⟨(fitOpen_iff_task _ _).2 h, envOfSat_not_absorbs⟩

/-- THE CHAIN from the rules-only definition, directly by fitDone_none (no clause used). Only hCon. -/
theorem sat_side_chain_rule (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesRule σ_SAT ∧ ¬ ClayDerivesRule (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact fitDone_none (envOfSat_handed (secondCompressionTask_exs m (w 1) τ hk)) _ (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact fitDone_none (envOfSat_handed (secondCompressionTask_target (w 0))) _ (hT Δ w x d hd)

theorem clayDerivesRule_verum : ClayDerivesRule ⊤ := (clayDerivesRule_iff _).2 clayDerivesS_verum

/-- white-box n (n = 1 included): the fitting is completed directly (non-emptiness). -/
theorem fitDone_whitebox (Γ : LangS) (x k t : ℕ) (ht : t ≤ polyBound x k) :
    FitDone Γ (fun _ => x) (fun _ => k) (fun _ => t) :=
  .direct (fun h => by
    obtain ⟨f, -, hN⟩ := h.1 (fun _ => 0) (inputLen x + 1)
    simp only at hN; omega) (fun _ => ht)

theorem fitDone_n_one (k : ℕ) :
    FitDone envOfSat (fun _ => Encodable.encode [false]) (fun _ => k)
      (fun _ => polyBound (Encodable.encode [false]) k) :=
  fitDone_whitebox _ _ _ _ le_rfl

/-- the six fold the fitting into the first compression: completed directly at free n. -/
theorem fitDone_six {Γ : LangS} (hΓ : AbsorbsLoss Γ) (xa kb c : (ℕ → ℕ) → ℕ) (hc : meets xa kb c) :
    FitDone Γ xa kb c := .direct (fun h => h.2 hΓ) hc

theorem fitDone_2sat_sentence_free (k : ℕ) (c : (ℕ → ℕ) → ℕ) (hc : meets (fun f => f 0) (fun _ => k) c) :
    FitDone envOf2Sat (fun f => f 0) (fun _ => k) c := fitDone_six envOf2Sat_absorbs _ _ _ hc

theorem fitDone_free_none (k : ℕ) (c : (ℕ → ℕ) → ℕ) : ¬ FitDone envOfSat (fun f => f 0) (fun _ => k) c :=
  fitDone_none (envOfSat_handed (secondCompressionTask_of_propA k)) c

theorem fitDone_nae_free (k : ℕ) (c : (ℕ → ℕ) → ℕ) : ¬ FitDone naeLangS (fun f => f 0) (fun _ => k) c :=
  fitDone_none ⟨(fitOpen_iff_task _ _).2 (secondCompressionTask_of_propA k), fun h => h noSchaefer_nae⟩ c

end RulesDerive

end PCNPStep2
#print axioms PCNPStep2.exists_free_inst
#print axioms PCNPStep2.freeStep_requires_certified
#print axioms PCNPStep2.rawStep_cnf
#print axioms PCNPStep2.rawSet_cnf
#print axioms PCNPStep2.meetRoundW_cnf_iff
#print axioms PCNPStep2.route_invariance_raw
#print axioms PCNPStep2.no_route_raw
#print axioms PCNPStep2.sat_side_chain_raw
#print axioms PCNPStep2.sat_side_chain_raw_wired
#print axioms PCNPStep2.raw_not_trivial
#print axioms PCNPStep2.twoSAT_route_raw
#print axioms PCNPStep2.sound_opOne
#print axioms PCNPStep2.ones_route_raw
#print axioms PCNPStep2.clayDerivesW_verum
#print axioms PCNPStep2.nonempty_route_raw
#print axioms PCNPStep2.claimFormula_spec
#print axioms PCNPStep2.delivery_step_every_substitution
#print axioms PCNPStep2.claim_every_instance
#print axioms PCNPStep2.pp_of_pol
#print axioms PCNPStep2.closed_eqRel2
#print axioms PCNPStep2.galois_inv_pol
#print axioms PCNPStep2.σ_SAT_matrix_access
#print axioms PCNPStep2.ancEqA_moves
#print axioms PCNPStep2.deliveryStep_access
#print axioms PCNPStep2.negTarget_access
#print axioms PCNPStep2.env_component
#print axioms PCNPStep2.rules_supply_no_compression
#print axioms PCNPStep2.polClosure_sub_rel
#print axioms PCNPStep2.rel_sub_polClosure
#print axioms PCNPStep2.relClosure_eq_polClosure
#print axioms PCNPStep2.polClosure_threeSAT
#print axioms PCNPStep2.relClosure_threeSAT
#print axioms PCNPStep2.relSet_eq_polSet
#print axioms PCNPStep2.relSet_threeSAT
#print axioms PCNPStep2.deliveredA_iff_route
#print axioms PCNPStep2.route_invariance_access
#print axioms PCNPStep2.no_access_delivery
#print axioms PCNPStep2.sat_side_chain_access_wired
#print axioms PCNPStep2.twoSAT_access
#print axioms PCNPStep2.ones_access
#print axioms PCNPStep2.nonempty_access
#print axioms PCNPStep2.clayDerivesA_verum
#print axioms PCNPStep2.access_empty_start
#print axioms PCNPStep2.satFormula_csp
#print axioms PCNPStep2.presentsSat_cnf
#print axioms PCNPStep2.threeSAT_sub_of_presents
#print axioms PCNPStep2.presents_onlyProjections
#print axioms PCNPStep2.closed_of_ppS
#print axioms PCNPStep2.ppDefS_mem
#print axioms PCNPStep2.ppDefS_of_threeSAT
#print axioms PCNPStep2.admissible_le_forced
#print axioms PCNPStep2.forced_presents
#print axioms PCNPStep2.admissible_sat
#print axioms PCNPStep2.dSet_sat
#print axioms PCNPStep2.no_deliveredD_sat
#print axioms PCNPStep2.sat_side_chain_admissible
#print axioms PCNPStep2.closedS_congr
#print axioms PCNPStep2.opD_admissible
#print axioms PCNPStep2.idD_admissible
#print axioms PCNPStep2.twoSAT_admissible_delivers
#print axioms PCNPStep2.ones_admissible_delivers
#print axioms PCNPStep2.nonempty_admissible
#print axioms PCNPStep2.clayDerivesD_verum
#print axioms PCNPStep2.admissible_nontrivial
#print axioms PCNPStep2.access_terms_only
#print axioms PCNPStep2.access_step_every_substitution
#print axioms PCNPStep2.step_formula_varies
#print axioms PCNPStep2.solD_correct_on_instance
#print axioms PCNPStep2.solD_delivers
#print axioms PCNPStep2.ppDefS_false
#print axioms PCNPStep2.solD_not_correct
#print axioms PCNPStep2.trap_witness
#print axioms PCNPStep2.op_split
#print axioms PCNPStep2.countedPart_empty_of_blind
#print axioms PCNPStep2.entry_correct
#print axioms PCNPStep2.cnf_exact
#print axioms PCNPStep2.entry_sat
#print axioms PCNPStep2.counted_loop_data_only
#print axioms PCNPStep2.eSet_sat
#print axioms PCNPStep2.no_deliveredO_sat
#print axioms PCNPStep2.sat_side_chain_counted
#print axioms PCNPStep2.solX_correct
#print axioms PCNPStep2.solX_counted
#print axioms PCNPStep2.whitebox_solX_delivers
#print axioms PCNPStep2.entry_blindX
#print axioms PCNPStep2.twoSAT_counted_delivers
#print axioms PCNPStep2.ones_counted_delivers
#print axioms PCNPStep2.opD_correct_on_instance
#print axioms PCNPStep2.clayDerivesO_verum
#print axioms PCNPStep2.counted_loop_language_blind
#print axioms PCNPStep2.maj3_glue
#print axioms PCNPStep2.pairOK_insert
#print axioms PCNPStep2.extend_maj
#print axioms PCNPStep2.glue_full
#print axioms PCNPStep2.gpc_pathCons
#print axioms PCNPStep2.sol_of_pairOK
#print axioms PCNPStep2.solFam_pathCons
#print axioms PCNPStep2.twoSAT_general
#print axioms PCNPStep2.twoSAT_glued_solution
#print axioms PCNPStep2.gpcOf_pathCons
#print axioms PCNPStep2.bp_majority
#print axioms PCNPStep2.entryP_correct
#print axioms PCNPStep2.sol_frag
#print axioms PCNPStep2.sol_glued
#print axioms PCNPStep2.entryP_eq_sol
#print axioms PCNPStep2.entry_glues_solution
#print axioms PCNPStep2.opMaj_not_proj
#print axioms PCNPStep2.entryP_empty_of_proj
#print axioms PCNPStep2.entryP_sat_presents
#print axioms PCNPStep2.proj_glues_nothing
#print axioms PCNPStep2.sat_glue_is_proj
#print axioms PCNPStep2.free_glue_wrong
#print axioms PCNPStep2.start_sat
#print axioms PCNPStep2.sat_side_chain_partial
#print axioms PCNPStep2.maj_partial_delivers
#print axioms PCNPStep2.twoSAT_partial_delivers
#print axioms PCNPStep2.onesLangS_maj
#print axioms PCNPStep2.ones_partial_delivers
#print axioms PCNPStep2.whitebox_partial_delivers
#print axioms PCNPStep2.clayDerivesE_verum
#print axioms PCNPStep2.entryP_reads_instance
#print axioms PCNPStep2.gacOf_isGAC
#print axioms PCNPStep2.entryH_correct
#print axioms PCNPStep2.entryH_glues_solution
#print axioms PCNPStep2.entryH_empty_of_proj
#print axioms PCNPStep2.carved
#print axioms PCNPStep2.galois_carve
#print axioms PCNPStep2.closed_proj
#print axioms PCNPStep2.allRelS_onlyProjections
#print axioms PCNPStep2.threeSAT_ppUniversal
#print axioms PCNPStep2.presents_whole
#print axioms PCNPStep2.proj_env_glue
#print axioms PCNPStep2.whole_env_no_local_glue
#print axioms PCNPStep2.local_k_not_enough
#print axioms PCNPStep2.carved_block_delivers
#print axioms PCNPStep2.shortcut_dichotomy
#print axioms PCNPStep2.meetRoundD_start
#print axioms PCNPStep2.step1_is_step2_goal
#print axioms PCNPStep2.step1_goal_free_n
#print axioms PCNPStep2.carved_delivers_with_task
#print axioms PCNPStep2.clayDerivesE_sat_eq
#print axioms PCNPStep2.sat_side_chain_whole
#print axioms PCNPStep2.deliveredC_all_counted
#print axioms PCNPStep2.iterP_sub
#print axioms PCNPStep2.iterP_stable
#print axioms PCNPStep2.iterP_fixed_after
#print axioms PCNPStep2.card_quad
#print axioms PCNPStep2.iterP_fixed
#print axioms PCNPStep2.fam23_sub_iterP
#print axioms PCNPStep2.iterP_eq_fam23
#print axioms PCNPStep2.pcProc_correct
#print axioms PCNPStep2.twoLangS_arity2
#print axioms PCNPStep2.onesLangS_arity2
#print axioms PCNPStep2.readCost_le
#print axioms PCNPStep2.pcProc_cost_le
#print axioms PCNPStep2.pcProc_meets
#print axioms PCNPStep2.twoSAT_deliveredC
#print axioms PCNPStep2.ones_deliveredC
#print axioms PCNPStep2.free_n_twoSAT_counted
#print axioms PCNPStep2.twoSAT_no_workCompression
#print axioms PCNPStep2.bruteProc_correct
#print axioms PCNPStep2.whitebox_deliveredC
#print axioms PCNPStep2.blind_step_adds_nothing
#print axioms PCNPStep2.pol_glue_from_empty
#print axioms PCNPStep2.xreading_step_not_pol
#print axioms PCNPStep2.nae_check
#print axioms PCNPStep2.clayDerivesC_verum
#print axioms PCNPStep2.twoSAT_step_requirement
#print axioms PCNPStep2.counted_target_is_task
#print axioms PCNPStep2.counted_target_is_task_presents
#print axioms PCNPStep2.loop_free_n
#print axioms PCNPStep2.loop_closes_whitebox
#print axioms PCNPStep2.secondCompressionTask_iff_unbounded
#print axioms PCNPStep2.loop_does_not_block_counted
#print axioms PCNPStep2.trivial_sized
#print axioms PCNPStep2.wiring_is_process_statement
#print axioms PCNPStep2.swallow_width
#print axioms PCNPStep2.clausesOf_length
#print axioms PCNPStep2.swallow_counts
#print axioms PCNPStep2.swallow_spec
#print axioms PCNPStep2.galois_pair
#print axioms PCNPStep2.threeSAT_galois_pair
#print axioms PCNPStep2.taskW_task
#print axioms PCNPStep2.projected_space
#print axioms PCNPStep2.exp_dom
#print axioms PCNPStep2.projW_task
#print axioms PCNPStep2.projW_does_not_bind
#print axioms PCNPStep2.wiring_projW
#print axioms PCNPStep2.read_is_projection
#print axioms PCNPStep2.dtree_complete
#print axioms PCNPStep2.solI_instB
#print axioms PCNPStep2.read_bridge_counterexample
#print axioms PCNPStep2.roundC_work
#print axioms PCNPStep2.lastRoundC_iff
#print axioms PCNPStep2.lastRoundC_whitebox
#print axioms PCNPStep2.twoSAT_lastRound
#print axioms PCNPStep2.lastRound_is_process_statement
#print axioms PCNPStep2.sc2_threeSAT_free
#print axioms PCNPStep2.sc2_threeSAT_whitebox
#print axioms PCNPStep2.sc2_twoSAT
#print axioms PCNPStep2.lastT_iff
#print axioms PCNPStep2.threeSAT_whitebox_deliveredT
#print axioms PCNPStep2.deliveredT_whitebox_iff
#print axioms PCNPStep2.twoSAT_deliveredT
#print axioms PCNPStep2.sc2_ones
#print axioms PCNPStep2.threeSAT_free_noLast
#print axioms PCNPStep2.taskLoop_vs_ruleText
#print axioms PCNPStep2.sat_side_chain_task
#print axioms PCNPStep2.clayDerivesTK_verum
#print axioms PCNPStep2.noSchaefer_of_only
#print axioms PCNPStep2.noSchaefer_cnf
#print axioms PCNPStep2.noSchaefer_presents
#print axioms PCNPStep2.noSchaefer_nae
#print axioms PCNPStep2.xorL_min
#print axioms PCNPStep2.twoSAT_noSC2S
#print axioms PCNPStep2.horn_noSC2S
#print axioms PCNPStep2.dualHorn_noSC2S
#print axioms PCNPStep2.xor_noSC2S
#print axioms PCNPStep2.ones_noSC2S
#print axioms PCNPStep2.zeros_noSC2S
#print axioms PCNPStep2.sc2S_free
#print axioms PCNPStep2.sc2S_whitebox
#print axioms PCNPStep2.lastSch_iff
#print axioms PCNPStep2.nae_blocked_free
#print axioms PCNPStep2.threeSAT_blocked_free
#print axioms PCNPStep2.whitebox_deliveredS
#print axioms PCNPStep2.deliveredS_whitebox_iff
#print axioms PCNPStep2.deliveredS_carved
#print axioms PCNPStep2.twoSAT_deliveredS
#print axioms PCNPStep2.ones_deliveredS
#print axioms PCNPStep2.sat_side_chain_schaefer
#print axioms PCNPStep2.sat_side_chain_schaefer_cnf
#print axioms PCNPStep2.clayDerivesSch_verum
#print axioms PCNPStep2.iterG_fixed
#print axioms PCNPStep2.gacStar_iff
#print axioms PCNPStep2.horn_decision
#print axioms PCNPStep2.hornProc_correct
#print axioms PCNPStep2.hornProc_cost_le
#print axioms PCNPStep2.hornProc_meets
#print axioms PCNPStep2.horn_deliveredC
#print axioms PCNPStep2.horn_deliveredSch
#print axioms PCNPStep2.horn3_mem
#print axioms PCNPStep2.sum_symmDiff
#print axioms PCNPStep2.gElim_spec
#print axioms PCNPStep2.oddSet_sum
#print axioms PCNPStep2.con_sat_iff
#print axioms PCNPStep2.xorProc_correct
#print axioms PCNPStep2.xorProc_cost_le
#print axioms PCNPStep2.xorProc_meets
#print axioms PCNPStep2.xor_deliveredC
#print axioms PCNPStep2.xor_deliveredSch
#print axioms PCNPStep2.zeroCost_deliveredC
#print axioms PCNPStep2.deliveredSch_unfold
#print axioms PCNPStep2.cnf_block_is_keying
#print axioms PCNPStep2.roundStepA_only
#print axioms PCNPStep2.roundSetA_only
#print axioms PCNPStep2.goalOf_nonempty_iff
#print axioms PCNPStep2.roundOpenA_window
#print axioms PCNPStep2.roundOpenA_same_only
#print axioms PCNPStep2.no_last87_of_open
#print axioms PCNPStep2.last87_of_closed0
#print axioms PCNPStep2.last87_only_iff
#print axioms PCNPStep2.negNeg2_iff
#print axioms PCNPStep2.roundStepA_sub_oneBit
#print axioms PCNPStep2.roundSetA_sub_oneBit
#print axioms PCNPStep2.negNeg2_cnf
#print axioms PCNPStep2.negNeg2_two
#print axioms PCNPStep2.negNeg2_horn
#print axioms PCNPStep2.aStar_eval
#print axioms PCNPStep2.aStar_not_oneBit
#print axioms PCNPStep2.aStar_mem_goal
#print axioms PCNPStep2.witC_long
#print axioms PCNPStep2.freeData_exs
#print axioms PCNPStep2.freeData_target
#print axioms PCNPStep2.freeData_free
#print axioms PCNPStep2.roundOpenA_free
#print axioms PCNPStep2.staged_cnf
#print axioms PCNPStep2.last87_whitebox
#print axioms PCNPStep2.sat_side_chain_round
#print axioms PCNPStep2.sat_side_chain_round_cnf
#print axioms PCNPStep2.clayDerives87_verum
#print axioms PCNPStep2.whitebox_delivered87
#print axioms PCNPStep2.twoSAT_blocked87_free
#print axioms PCNPStep2.horn_blocked87_free
#print axioms PCNPStep2.cnf_block87_independent_of_cost
#print axioms PCNPStep2.nae_round_moves
#print axioms PCNPStep2.opsAt_succ
#print axioms PCNPStep2.six_free_iff
#print axioms PCNPStep2.taskOpenTg_noSchaefer
#print axioms PCNPStep2.taskOpenTg_same
#print axioms PCNPStep2.taskOpenTg_schaefer
#print axioms PCNPStep2.no_lastTg_of_open
#print axioms PCNPStep2.no_lastTg_noSchaefer
#print axioms PCNPStep2.lastTg_closed0
#print axioms PCNPStep2.lastTg_schaefer
#print axioms PCNPStep2.staged_tg
#print axioms PCNPStep2.lastTg_whitebox
#print axioms PCNPStep2.lastTg_n_one
#print axioms PCNPStep2.sat_side_chain_target
#print axioms PCNPStep2.sat_side_chain_target_cnf
#print axioms PCNPStep2.sat_side_chain_target_presents
#print axioms PCNPStep2.sat_side_chain_target_nae
#print axioms PCNPStep2.clayDerivesTg_verum
#print axioms PCNPStep2.nae_blockedTg_free
#print axioms PCNPStep2.cnf_blockedTg_free
#print axioms PCNPStep2.twoSAT_deliveredTg_free
#print axioms PCNPStep2.horn_deliveredTg_free
#print axioms PCNPStep2.xor_deliveredTg_free
#print axioms PCNPStep2.ones_deliveredTg_free
#print axioms PCNPStep2.zerosLangS_maj
#print axioms PCNPStep2.zerosLangS_arity2
#print axioms PCNPStep2.zeros_deliveredC
#print axioms PCNPStep2.zeros_deliveredTg_free
#print axioms PCNPStep2.dualHorn_deliveredTg_free
#print axioms PCNPStep2.lastTg_iff_noSchaefer
#print axioms PCNPStep2.six_backed
#print axioms PCNPStep2.gluedOr_correct
#print axioms PCNPStep2.dual_decision
#print axioms PCNPStep2.hornProc_correct_or
#print axioms PCNPStep2.dualHornLangS_arity3
#print axioms PCNPStep2.dualHorn_deliveredC
#print axioms PCNPStep2.last91_iff
#print axioms PCNPStep2.step1_completes
#print axioms PCNPStep2.task2_noSchaefer
#print axioms PCNPStep2.no_last91
#print axioms PCNPStep2.staged_91
#print axioms PCNPStep2.last91_whitebox
#print axioms PCNPStep2.last91_n_one
#print axioms PCNPStep2.sat_side_chain_91
#print axioms PCNPStep2.sat_side_chain_91_cnf
#print axioms PCNPStep2.sat_side_chain_91_presents
#print axioms PCNPStep2.sat_side_chain_91_nae
#print axioms PCNPStep2.clayDerives91_verum
#print axioms PCNPStep2.nae_blocked91_free
#print axioms PCNPStep2.six_step1_free
#print axioms PCNPStep2.six_backed_all
#print axioms PCNPStep2.last91_cnf_iff
#print axioms PCNPStep2.residual_open_all
#print axioms PCNPStep2.residual_one_percent
#print axioms PCNPStep2.residual_zero
#print axioms PCNPStep2.residual_window
#print axioms PCNPStep2.residual_iff
#print axioms PCNPStep2.stepRetention_six
#print axioms PCNPStep2.stepRetention_noSchaefer
#print axioms PCNPStep2.no_last92_of_open
#print axioms PCNPStep2.last92_closed0
#print axioms PCNPStep2.no_last92
#print axioms PCNPStep2.step1_completes92
#print axioms PCNPStep2.staged_92
#print axioms PCNPStep2.last92_whitebox
#print axioms PCNPStep2.last92_n_one
#print axioms PCNPStep2.sat_side_chain_92
#print axioms PCNPStep2.sat_side_chain_92_cnf
#print axioms PCNPStep2.sat_side_chain_92_nae
#print axioms PCNPStep2.sat_side_chain_92_presents
#print axioms PCNPStep2.clayDerives92_verum
#print axioms PCNPStep2.nae_blocked92_free
#print axioms PCNPStep2.cnf_blocked92_free
#print axioms PCNPStep2.six_step1_free92
#print axioms PCNPStep2.residualOpen_iff_unbounded
#print axioms PCNPStep2.absorbsLoss_iff_step1
#print axioms PCNPStep2.onlyProj_not_absorbs
#print axioms PCNPStep2.cnf_not_absorbs
#print axioms PCNPStep2.presents_not_absorbs
#print axioms PCNPStep2.six_absorb
#print axioms PCNPStep2.loss_stays_set_cnf
#print axioms PCNPStep2.loss_stays_set_presents
#print axioms PCNPStep2.absorbed_last92
#print axioms PCNPStep2.notAbsorbed_no_last92
#print axioms PCNPStep2.sat_side_chain_94
#print axioms PCNPStep2.sat_side_chain_94_cnf
#print axioms PCNPStep2.sat_side_chain_94_presents
#print axioms PCNPStep2.amount_link_not_from_sets
#print axioms PCNPStep2.polSettlesNothing_of_only
#print axioms PCNPStep2.polSettlesNothing_cnf
#print axioms PCNPStep2.polSettlesNothing_presents
#print axioms PCNPStep2.polSettles_rounds
#print axioms PCNPStep2.polSettles_new
#print axioms PCNPStep2.polSettlesNothing_noSchaefer
#print axioms PCNPStep2.absorbs_not_polSettles
#print axioms PCNPStep2.retention97_only
#print axioms PCNPStep2.retention97_cnf
#print axioms PCNPStep2.retention97_absorbs
#print axioms PCNPStep2.retention97_noSchaefer
#print axioms PCNPStep2.last97_closed0
#print axioms PCNPStep2.no_last97
#print axioms PCNPStep2.absorbed_last97
#print axioms PCNPStep2.staged_97
#print axioms PCNPStep2.last97_whitebox
#print axioms PCNPStep2.last97_n_one
#print axioms PCNPStep2.sat_side_chain_97
#print axioms PCNPStep2.sat_side_chain_97_cnf
#print axioms PCNPStep2.sat_side_chain_97_presents
#print axioms PCNPStep2.sat_side_chain_97_nae
#print axioms PCNPStep2.clayDerives97_verum
#print axioms PCNPStep2.cnf_blocked97_free
#print axioms PCNPStep2.nae_blocked97_free
#print axioms PCNPStep2.six_step1_free97
#print axioms PCNPStep2.amount_link_cnf97
#print axioms PCNPStep2.reads_vs_pol
#print axioms PCNPStep2.proj_construction_keeps_residual
#print axioms PCNPStep2.schaefer_construction_folds
#print axioms PCNPStep2.reading_completes_whitebox
#print axioms PCNPStep2.reading_adds_no_pol
#print axioms PCNPStep2.inEnv_staged
#print axioms PCNPStep2.readRetention_zero
#print axioms PCNPStep2.two_counts
#print axioms PCNPStep2.sat_side_chain_inEnv
#print axioms PCNPStep2.env_identity_cnf
#print axioms PCNPStep2.env_galois_threeSAT
#print axioms PCNPStep2.leaving_env
#print axioms PCNPStep2.six_leave_env
#print axioms PCNPStep2.env_count_identity
#print axioms PCNPStep2.reading_keeps_env
#print axioms PCNPStep2.sat_side_chain_identity
#print axioms PCNPStep2.math_layer_writable
#print axioms PCNPStep2.reading_granted
#print axioms PCNPStep2.reading_by_cells
#print axioms PCNPStep2.reading_round_task
#print axioms PCNPStep2.reading_round_same_env
#print axioms PCNPStep2.writable_not_completed
#print axioms PCNPStep2.writable_exists
#print axioms PCNPStep2.sat_side_chain_writable
#print axioms PCNPStep2.readout_needs_all
#print axioms PCNPStep2.readout_residual
#print axioms PCNPStep2.cells_le_bits
#print axioms PCNPStep2.onebit_written_completes
#print axioms PCNPStep2.writable_compressed_exists
#print axioms PCNPStep2.readOut_is_task
#print axioms PCNPStep2.readOut_whitebox
#print axioms PCNPStep2.readOut_free_exists
#print axioms PCNPStep2.onebit_no_readOut
#print axioms PCNPStep2.sat_side_chain_twoMeasures
#print axioms PCNPStep2.reading_fits_iff_second_compression
#print axioms PCNPStep2.reading_is_second_compression
#print axioms PCNPStep2.written_not_carried
#print axioms PCNPStep2.fits_vs_last_gap
#print axioms PCNPStep2.deliveredOut_none
#print axioms PCNPStep2.deliveredOut_cnf_free
#print axioms PCNPStep2.deliveredOut_nae_free
#print axioms PCNPStep2.fitting_is_not_output
#print axioms PCNPStep2.deliveredOut_whitebox
#print axioms PCNPStep2.deliveredOut_n_one
#print axioms PCNPStep2.deliveredOut_six
#print axioms PCNPStep2.six_deliveredOut_free
#print axioms PCNPStep2.sat_side_chain_output
#print axioms PCNPStep2.sat_side_chain_output_cnf
#print axioms PCNPStep2.sat_side_chain_output_presents
#print axioms PCNPStep2.sat_side_chain_output_nae
#print axioms PCNPStep2.clayDerivesOutput_verum
#print axioms PCNPStep2.satFormula_is_cnfSat
#print axioms PCNPStep2.envOfSat_sub_cnf
#print axioms PCNPStep2.threeSAT_sub_envOfSat
#print axioms PCNPStep2.envOfSat_only
#print axioms PCNPStep2.envOfSat_noSchaefer
#print axioms PCNPStep2.envOfSat_not_absorbs
#print axioms PCNPStep2.envOfSat_pol_eq
#print axioms PCNPStep2.sat_side_chain_S
#print axioms PCNPStep2.clayDerivesS_verum
#print axioms PCNPStep2.deliveredS_whitebox
#print axioms PCNPStep2.deliveredS_n_one
#print axioms PCNPStep2.deliveredS_free_none
#print axioms PCNPStep2.envOf2Sat_sub_two
#print axioms PCNPStep2.envOf2Sat_absorbs
#print axioms PCNPStep2.envOf2Sat_delivers_free
#print axioms PCNPStep2.fitOpen_iff_task
#print axioms PCNPStep2.fitDone_none
#print axioms PCNPStep2.fitDone_iff_direct
#print axioms PCNPStep2.fitDone_iff_deliveredOut
#print axioms PCNPStep2.clayStepsRule_iff
#print axioms PCNPStep2.clayDerivesRule_iff
#print axioms PCNPStep2.envOfSat_handed
#print axioms PCNPStep2.sat_side_chain_rule
#print axioms PCNPStep2.clayDerivesRule_verum
#print axioms PCNPStep2.fitDone_whitebox
#print axioms PCNPStep2.fitDone_n_one
#print axioms PCNPStep2.fitDone_six
#print axioms PCNPStep2.fitDone_2sat_sentence_free
#print axioms PCNPStep2.fitDone_free_none
#print axioms PCNPStep2.fitDone_nae_free
