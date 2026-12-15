import Audit.DatumTaskCount
/-! FoldsBack read off the target's requirement (Defs `Reads`, `readsOf`, `AbsorbsRound`,
  `FoldsBack`, `CellFoldedBack`); the classes settled by proof from their polymorphisms; the intrinsic loss of the
  target's 1-bit computation; the one-expression remainder and the loop. Not in the default build. -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section FoldsBackFromTarget

/-! ### reading counts, by proof -/

theorem two_reads {m : ℕ} {f : (Fin m → Bool) → Bool} {a b : Fin m} (ha : Reads f a) (hb : Reads f b)
    (hab : a ≠ b) : 1 < readsOf f := by
  classical
  unfold readsOf
  have : ({a, b} : Finset (Fin m)) ⊆ Finset.univ.filter (Reads f) := by
    intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    · rw [Finset.mem_singleton.1 hx]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
  have h2 := Finset.card_le_card this
  rw [Finset.card_pair hab] at h2; omega

/-- a round that reads one coordinate through g : Bool → Bool and is not constant reads exactly one handed cell. -/
theorem readsOf_single {m : ℕ} {i : Fin m} {g : Bool → Bool} (hg : g false ≠ g true) :
    readsOf (fun t : Fin m → Bool => g (t i)) = 1 := by
  have h1 := readsOf_le_one_of (f := fun t : Fin m → Bool => g (t i)) (i := i) (g := g) rfl
  have h0 : readsOf (fun t : Fin m → Bool => g (t i)) ≠ 0 := by
    intro h; obtain ⟨b, hb⟩ := (readsOf_zero_iff _).1 h
    have e0 := congrFun hb (fun _ => false); have e1 := congrFun hb (fun _ => true)
    exact hg (e0.trans e1.symm)
  omega

/-- a projection reads exactly one handed cell: it absorbs nothing. -/
theorem proj_not_absorbs {m : ℕ} (i : Fin m) : ¬ AbsorbsRound (fun t : Fin m → Bool => t i) := by
  have := readsOf_single (m := m) (i := i) (g := id) (by decide)
  unfold AbsorbsRound; simp only [id] at this; omega

/-- negation of one coordinate reads exactly one handed cell: excluded by this computation, not by naming. -/
theorem negProj_not_absorbs {m : ℕ} (i : Fin m) : ¬ AbsorbsRound (fun t : Fin m → Bool => !t i) := by
  have := readsOf_single (m := m) (i := i) (g := fun b => !b) (by decide)
  unfold AbsorbsRound; omega

theorem opNeg_not_absorbs : ¬ AbsorbsRound opNeg := negProj_not_absorbs 0

theorem absorbs_const {m : ℕ} (b : Bool) : AbsorbsRound (fun _ : Fin m → Bool => b) :=
  Or.inl ((readsOf_zero_iff _).2 ⟨b, rfl⟩)

theorem op0_absorbs : AbsorbsRound op0 := absorbs_const false
theorem op1_absorbs : AbsorbsRound op1 := absorbs_const true
theorem opAnd_absorbs : AbsorbsRound opAnd :=
  Or.inr (two_reads (a := 0) (b := 1) ⟨![true, true], by unfold opAnd; decide⟩
    ⟨![true, true], by unfold opAnd; decide⟩ (by decide))
theorem opOr_absorbs : AbsorbsRound opOr :=
  Or.inr (two_reads (a := 0) (b := 1) ⟨![false, false], by unfold opOr; decide⟩
    ⟨![false, false], by unfold opOr; decide⟩ (by decide))
theorem opMaj_absorbs : AbsorbsRound opMaj :=
  Or.inr (two_reads (a := 0) (b := 1) ⟨![true, false, true], by unfold opMaj; decide⟩
    ⟨![false, true, true], by unfold opMaj; decide⟩ (by decide))
theorem opMin_absorbs : AbsorbsRound opMin :=
  Or.inr (two_reads (a := 0) (b := 1) ⟨![false, false, false], by unfold opMin; decide⟩
    ⟨![false, false, false], by unfold opMin; decide⟩ (by decide))

/-! ### the classes, from their polymorphisms -/

/-- the six Schaefer environments fold back: each has a polymorphism whose output reads not exactly one cell. -/
theorem six_foldsBack : FoldsBack twoLangS ∧ FoldsBack hornLangS ∧ FoldsBack dualHornLangS ∧ FoldsBack xorLangS ∧
    FoldsBack onesLangS ∧ FoldsBack zerosLangS :=
  ⟨⟨3, opMaj, twoLangS_maj, opMaj_absorbs⟩, ⟨2, opAnd, horn_and, opAnd_absorbs⟩,
   ⟨2, opOr, dualHorn_or, opOr_absorbs⟩, ⟨3, opMin, xorL_min, opMin_absorbs⟩,
   ⟨1, op1, ones_op1, op1_absorbs⟩, ⟨1, op0, zeros_op0, op0_absorbs⟩⟩

/-- the environment read off the 2-SAT formula folds back (majority is carved from twoLangS). -/
theorem envOf2Sat_foldsBack : FoldsBack envOf2Sat :=
  ⟨3, opMaj, galois_carve envOf2Sat_sub_two opMaj twoLangS_maj, opMaj_absorbs⟩

/-- the full 3-SAT clause language: every polymorphism (`pol_threeSAT_proj`) reads exactly one handed cell. -/
theorem threeSAT_pol_reads_one {m : ℕ} (f : (Fin m → Bool) → Bool) (hf : ClosedL threeSATLang f) :
    ¬ AbsorbsRound f := by
  obtain ⟨i, hi⟩ := pol_threeSAT_proj f hf
  have : f = fun t => t i := funext hi
  rw [this]; exact proj_not_absorbs i

/-- σ_SAT's environment does not fold back (its polymorphisms are projections, `envOfSat_only` ←
  `pol_threeSAT_proj`). -/
theorem envOfSat_not_foldsBack : ¬ FoldsBack envOfSat := by
  rintro ⟨m, f, hf, ha⟩
  obtain ⟨i, rfl⟩ := envOfSat_only m f hf
  exact proj_not_absorbs i ha

/-- NAE does not fold back (`nae_pol_direct`: projections and negated projections, each reads one cell). -/
theorem nae_not_foldsBack : ¬ FoldsBack naeLangS := by
  rintro ⟨m, f, hf, ha⟩
  obtain ⟨i, rfl | rfl⟩ := (nae_pol_direct f).1 hf
  · exact proj_not_absorbs i ha
  · exact negProj_not_absorbs i ha

/-- connecting theorems only: FoldsBack ↔ FoldsLoss ↔ AbsorbsLoss. -/
theorem foldsBack_iff_absorbsLoss (Γ : LangS) : (FoldsBack Γ ↔ FoldsLoss Γ) ∧ (FoldsBack Γ ↔ AbsorbsLoss Γ) :=
  ⟨foldsBack_iff_foldsLoss Γ, (foldsBack_iff_foldsLoss Γ).trans (foldsLoss_iff_absorbsLoss Γ)⟩

end FoldsBackFromTarget
end PCNPStep2
