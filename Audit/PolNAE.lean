import Audit.Clone
/-! Pol(NAE₃) computed directly; the honest points of restated as theorems; the obstructions
  met in (a per-datum count from the rule-1.1 reading; a fixed-k constrained step in σ_SAT's environment)
  recorded as theorems. Not in the default build. -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section PolNAE

/-- NAE is preserved under negating every reading (each column is NAE iff its negation is). -/
theorem naeRel_neg (t : Fin 3 → Bool) : naeRel (fun j => !t j) = naeRel t := by
  unfold naeRel; simp only; cases t 0 <;> cases t 1 <;> cases t 2 <;> rfl

theorem closed_nae_negate {m : ℕ} {f : (Fin m → Bool) → Bool} (hf : Closed naeRel f) :
    Closed naeRel (fun t => !f t) := by
  intro ts hts
  have := hf ts hts
  rw [← naeRel_neg] at this; exact this

/-- a polymorphism of NAE is self-dual: the readings (t, ¬t, ¬t) are NAE in every column. -/
theorem nae_selfDual {m : ℕ} {f : (Fin m → Bool) → Bool} (hf : Closed naeRel f) : SelfDual f := by
  intro s
  have h := hf (fun i => ![s i, !s i, !s i]) (fun i => by cases s i <;> rfl)
  have e0 : (fun i => (![s i, !s i, !s i] : Fin 3 → Bool) 0) = s := rfl
  have e1 : (fun i => (![s i, !s i, !s i] : Fin 3 → Bool) 1) = fun i => !s i := rfl
  have e2 : (fun i => (![s i, !s i, !s i] : Fin 3 → Bool) 2) = fun i => !s i := rfl
  simp only [naeRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  revert h
  generalize f s = a; generalize f (fun i => !s i) = b
  cases a <;> cases b <;> simp

theorem not_closed_maj : ¬ Closed naeRel opMaj := by unfold Closed naeRel opMaj; decide
theorem not_closed_min : ¬ Closed naeRel opMin := by unfold Closed naeRel opMin; decide
theorem not_closed_gNx : ¬ Closed naeRel gNx := by unfold Closed naeRel gNx opMaj; decide
theorem not_closed_gNy : ¬ Closed naeRel gNy := by unfold Closed naeRel gNy opMaj; decide
theorem not_closed_gNz : ¬ Closed naeRel gNz := by unfold Closed naeRel gNz opMaj; decide

/-- the idempotent case: a polymorphism of NAE that maps the constant readings to themselves reads one coordinate. -/
theorem nae_proj_of_idem {m : ℕ} {f : (Fin m → Bool) → Bool} (hf : Closed naeRel f) (hi : Idem f) :
    ∃ i, f = fun t => t i := by
  have hs := nae_selfDual hf
  refine proj_of_minors hs hi fun c => ?_
  have hc : Closed naeRel (minorOf f c) := closed_minor c hf
  have hcs : SelfDual (minorOf f c) := fun s => hs _
  have hci : Idem (minorOf f c) := fun b => hi b
  rcases tern_classify hcs hci with h | h | h | h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact absurd (h ▸ hc) not_closed_maj
  · exact absurd (h ▸ hc) not_closed_min
  · exact absurd (h ▸ hc) not_closed_gNx
  · exact absurd (h ▸ hc) not_closed_gNy
  · exact absurd (h ▸ hc) not_closed_gNz

/-- Pol(NAE₃), computed directly (no clone lemma, no Schaefer list): every polymorphism of any arity is a
  projection or a negated projection. -/
theorem nae_pol_direct {m : ℕ} (f : (Fin m → Bool) → Bool) :
    ClosedS naeLangS f ↔ ∃ i : Fin m, f = (fun t => t i) ∨ f = (fun t => !t i) := by
  rw [closedS_nae_iff]
  constructor
  · intro hf
    have hs := nae_selfDual hf
    cases h0 : f (fun _ => false)
    · have hi : Idem f := by
        intro b; cases b
        · exact h0
        · have := hs (fun _ => false); simp only [Bool.not_false] at this; rw [this, h0]; rfl
      obtain ⟨i, hi⟩ := nae_proj_of_idem hf hi
      exact ⟨i, Or.inl hi⟩
    · have hg := closed_nae_negate hf
      have hi : Idem (fun t => !f t) := by
        intro b; cases b
        · simp [h0]
        · have := hs (fun _ => false); simp only [Bool.not_false] at this; simp [this, h0]
      obtain ⟨i, hi⟩ := nae_proj_of_idem hg hi
      refine ⟨i, Or.inr (funext fun t => ?_)⟩
      have h : (!f t) = t i := congrFun hi t
      rw [← h]; simp
  · rintro ⟨i, rfl | rfl⟩
    · exact closed_projC _ i
    · exact closed_minor (fun _ : Fin 1 => i) nae_closed_neg

/-- NAE folds nothing, from `nae_pol_direct`: each polymorphism reads one coordinate (identity or negation)
  and is not constant. -/
theorem nae_notFolds_direct : ¬ FoldsLoss naeLangS := by
  rintro ⟨m, f, hf, hc⟩
  obtain ⟨i, hi⟩ := (nae_pol_direct f).1 hf
  rcases hc with ⟨b, hb⟩ | hn
  · rcases hi with hi | hi
    · have := congrFun (hb.symm.trans hi) (fun _ => !b); simp at this
    · have := congrFun (hb.symm.trans hi) (fun _ => b); simp at this
  · rcases hi with hi | hi
    · exact hn ⟨i, id, hi⟩
    · exact hn ⟨i, fun b => !b, hi⟩

/-! ### honest points as theorems -/

/-- the retained fraction takes only the values 0 and 1. -/
theorem retention97_zero_or_one (Γ : LangS) : retention97 Γ = 0 ∨ retention97 Γ = 1 := by
  by_cases h : FoldsLoss Γ
  · exact Or.inl (retentionAt_folds h 1)
  · exact Or.inr (retentionAt_notFolds h one_pos)

/-- with no fold-back the round map is n ↦ n. -/
theorem roundMap_copy {Γ : LangS} (hΓ : ¬ FoldsLoss Γ) (n : ℕ) : (retainedCells Γ n).card = n := by
  rw [retainedCells_notFolds hΓ, Finset.card_univ, Fintype.card_fin]

/-- the two readings off an unpresented predicate: the plain intersection reading gives every relation, the
  presented reading gives none. -/
theorem unpresented_two_readings {ρ : ArithmeticSemisentence 1} (h : ∀ Γ : LangS, ¬ ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) :
    envOfFormula ρ = Set.univ ∧ envOfFormulaP ρ = ∅ :=
  ⟨envOfFormula_unpresented h, envOfFormulaP_unpresented h⟩

end PolNAE
end PCNPStep2
