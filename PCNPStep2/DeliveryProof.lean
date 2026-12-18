/-
  Proofs of the 8.2 and 8.3 delivery/judgement steps (statements in PCNPStep2/Delivery.lean, unchanged).

  The proof follows only the proof rules of E:
  * `principal_or_drop`: for any cut-free LK derivation d and quantifier-headed, shift-invariant formula θ,
    either d contains an exs/all step introducing θ (`StepOf`), or removing all occurrences of θ from the conclusion remains derivable.
    (Cut-freedom ensures θ can only enter via exs/all or weakening; identity only has rel/nrel, verum only ⊤.)
  * For a cut-free proof p in 𝗭𝗙𝗖: if no step introduces φ_Clay (or ∼φ_Clay), removing it yields a derivation of ∼(used axioms),
    contradicting the explicit consistency hypothesis hCon.
    Only Con(𝗭𝗙𝗖) is used here; soundness is not used for the 8.2/8.3 delivery steps.
  No sorry, no new axioms.
-/
import PCNPStep2.Delivery

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

universe u

section General

set_option linter.unusedSectionVars false

variable {L : Language.{u}} [DecidableEq (Proposition L)]

/-- Multiset weakening: if Δ ≤ Γ and ⊢ Δ, then ⊢ Γ (using weakening only). -/
lemma nonempty_derivation_of_le {Δ Γ : LK.Sequent L} (h : Δ ≤ Γ) (d : Nonempty (⊢ᴸᴷ¹ Δ)) :
    Nonempty (⊢ᴸᴷ¹ Γ) := by
  obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.mp h
  obtain ⟨d⟩ := d
  exact ⟨Structural.weakenMany default d⟩

lemma seq_one (φ : Proposition L) : (⦃φ⦄ : LK.Sequent L) = {φ} := rfl

lemma seq_two (φ ψ : Proposition L) : (⦃φ, ψ⦄ : LK.Sequent L) = {φ, ψ} := rfl

lemma filter_shifts_eq (θ : Proposition L) (hθ : Rewriting.shift θ = θ) (Γ : LK.Sequent L) :
    (Γ⁺).filter (· ≠ θ) = (Γ.filter (· ≠ θ))⁺ := by
  simp only [Rewriting.shifts, Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro x _
  simp only [Function.comp_apply, ne_eq]
  constructor
  · intro h hx; exact h (hx ▸ hθ)
  · intro h hx
    apply h
    have : Rewriting.shift x = Rewriting.shift θ := hx.trans hθ.symm
    exact LawfulSyntacticRewriting.shift_injective this

/-- In a cut-free derivation, a quantifier formula θ is either introduced by an exs/all step or can be dropped entirely. -/
theorem principal_or_drop (θ : Proposition L) (hθ : Rewriting.shift θ = θ)
    (hq : (∃ ψ : Semiproposition L 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition L 1, θ = ∀¹ ψ))
    {Γ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ) (hd : LK.Derivation.IsCutFree d) :
    (∃ (Δ : LK.Sequent L) (ψ : Semiproposition L 1) (t : SyntacticTerm L)
        (s : ⊢ᴸᴷ¹ Δ + ⦃ψ/[t]⦄), ∃¹ ψ = θ ∧ StepOf (LK.Derivation.exs s) d) ∨
    (∃ (Δ : LK.Sequent L) (ψ : Semiproposition L 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free ψ⦄), ∀¹ ψ = θ ∧ StepOf (LK.Derivation.all s) d) ∨
    Nonempty (⊢ᴸᴷ¹ Γ.filter (· ≠ θ)) := by
  have hne_rel : ∀ {k} (r : L.Rel k) v, (Semiformula.rel r v : Proposition L) ≠ θ := by
    intro k r v h; rcases hq with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;> simp at h
  have hne_nrel : ∀ {k} (r : L.Rel k) v, (Semiformula.nrel r v : Proposition L) ≠ θ := by
    intro k r v h; rcases hq with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;> simp at h
  have hne_top : (⊤ : Proposition L) ≠ θ := by
    intro h; rcases hq with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;> simp at h
  have hne_or : ∀ φ ψ : Proposition L, φ ⋎ ψ ≠ θ := by
    intro φ ψ h; rcases hq with ⟨χ, rfl⟩ | ⟨χ, rfl⟩ <;> simp at h
  have hne_and : ∀ φ ψ : Proposition L, φ ⋏ ψ ≠ θ := by
    intro φ ψ h; rcases hq with ⟨χ, rfl⟩ | ⟨χ, rfl⟩ <;> simp at h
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
      have hle : (Γ + ⦃φ, ψ⦄).filter (· ≠ θ) ≤ Γ.filter (· ≠ θ) + ⦃φ, ψ⦄ := by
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
    have hle : ∀ χ, (Γ + ⦃χ⦄).filter (· ≠ θ) ≤ Γ.filter (· ≠ θ) + ⦃χ⦄ := by
      intro χ; rw [Multiset.filter_add]; exact add_le_add le_rfl (Multiset.filter_le _ _)
    obtain ⟨eφ'⟩ := nonempty_derivation_of_le (hle φ) eφ
    obtain ⟨eψ'⟩ := nonempty_derivation_of_le (hle ψ) eψ
    refine ⟨(LK.Derivation.and eφ' eψ').cast ?_⟩
    simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hne_and φ ψ]
  | @all Γ φ d _ ih =>
    by_cases hθφ : ∀¹ φ = θ
    · exact Or.inr (Or.inl ⟨Γ, φ, d, hθφ, StepOf.refl⟩)
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.all d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.all d hs⟩)
    · right; right
      have hle : (Γ⁺ + ⦃Rewriting.free φ⦄).filter (· ≠ θ) ≤
          (Γ.filter (· ≠ θ))⁺ + ⦃Rewriting.free φ⦄ := by
        rw [Multiset.filter_add, filter_shifts_eq θ hθ]
        exact add_le_add le_rfl (Multiset.filter_le _ _)
      obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
      refine ⟨(LK.Derivation.all e').cast ?_⟩
      simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hθφ]
  | @exs Γ φ t d _ ih =>
    by_cases hθφ : ∃¹ φ = θ
    · exact Or.inl ⟨Γ, φ, t, d, hθφ, StepOf.refl⟩
    rcases ih with ⟨Δ, χ, t', s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t', s, h, StepOf.exs d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.exs d hs⟩)
    · right; right
      have hle : (Γ + ⦃φ/[t]⦄).filter (· ≠ θ) ≤ Γ.filter (· ≠ θ) + ⦃φ/[t]⦄ := by
        rw [Multiset.filter_add]; exact add_le_add le_rfl (Multiset.filter_le _ _)
      obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
      refine ⟨(LK.Derivation.exs e').cast ?_⟩
      simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hθφ]
  | @contraction Γ φ d _ ih =>
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.contraction d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.contraction d hs⟩)
    · right; right
      by_cases hφ : φ = θ
      · obtain ⟨e⟩ := e
        refine ⟨e.cast ?_⟩
        subst hφ
        simp [Multiset.filter_add, seq_one]
      · obtain ⟨e⟩ := e
        refine ⟨(LK.Derivation.contraction (Γ := Γ.filter (· ≠ θ)) (φ := φ) (e.cast ?_)).cast ?_⟩
        · simp [Multiset.filter_add, seq_one, hφ]
        · simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hφ]
  | @weakening Γ φ d _ ih =>
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.weakening d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.weakening d hs⟩)
    · right; right
      refine nonempty_derivation_of_le ?_ e
      rw [Multiset.filter_add]
      exact le_add_right le_rfl

end General

/-- If deleting all occurrences of conclusion σ from a 𝗭𝗙𝗖 proof remains derivable, then 𝗭𝗙𝗖 is inconsistent, contradiction.
  Uses only the explicit hypothesis hCon (no models). -/
lemma not_drop_conclusion (hCon : Entailment.Consistent 𝗭𝗙𝗖) {σ : Sentence ℒₛₑₜ} (p : 𝗭𝗙𝗖.Proof σ)
    (e : ⊢ᴸᴷ¹ ((⦃σ⦄ + ∼p.axioms).map Rewriting.emb).filter (· ≠ Rewriting.emb σ)) : False := by
  have hle : ((⦃σ⦄ + ∼p.axioms).map Rewriting.emb).filter (· ≠ Rewriting.emb σ) ≤
      ∼LK.Sequent.embed p.axioms := by
    rw [Multiset.map_add, Multiset.filter_add]
    have h0 : (((⦃σ⦄ : Multiset (Sentence ℒₛₑₜ)).map Rewriting.emb : LK.Sequent ℒₛₑₜ)).filter
        (· ≠ Rewriting.emb σ) = 0 := by
      rw [Multiset.filter_eq_nil]; intro x hx; simpa [seq_one] using hx
    rw [h0, zero_add, LK.Sequent.embed, Multiset.map_tilde_comm]
    exact Multiset.filter_le _ _
  obtain ⟨e'⟩ := nonempty_derivation_of_le hle ⟨e⟩
  have hinc : Entailment.Inconsistent 𝗭𝗙𝗖 :=
    Theory.Proof.inconsistent_iff.mpr ⟨p.axioms, p.axioms_mem, ⟨e'⟩⟩
  exact hCon.not_inc hinc

lemma emb_φ_Clay_eq :
    Rewriting.emb φ_Clay =
      (∃¹ Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
        Proposition ℒₛₑₜ) := by
  have : φ_Clay = ∃¹ (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) := by
    unfold φ_Clay σ_SAT; rfl
  rw [this]; simp

lemma emb_neg_φ_Clay_eq :
    Rewriting.emb (∼φ_Clay) =
      (∀¹ Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))) :
        Proposition ℒₛₑₜ) := by
  have : φ_Clay = ∃¹ (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) := by
    unfold φ_Clay σ_SAT; rfl
  rw [this]; simp

/-- 8.2 delivery step: every cut-free proof of φ_Clay contains an exs step introducing its leading ∃. -/
theorem delivery_8_2 (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Delivery_8_2 := by
  intro p hp
  rcases principal_or_drop (Rewriting.emb φ_Clay) (by simp) (Or.inl ⟨_, emb_φ_Clay_eq⟩)
      (p.derivation : ⊢ᴸᴷ¹ (⦃φ_Clay⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, h, hs⟩ | ⟨Δ, ψ, s, h, hs⟩ | ⟨e⟩
  · exact ⟨Δ, ψ, t, s, h, hs⟩
  · rw [emb_φ_Clay_eq] at h; simp at h
  · exact (not_drop_conclusion hCon p (Classical.choice e)).elim

/-- 8.3 final-judgement step: every cut-free proof of ∼φ_Clay contains an all step introducing its leading ∀. -/
theorem delivery_8_3 (hCon : Entailment.Consistent 𝗭𝗙𝗖) : Delivery_8_3 := by
  intro p hp
  rcases principal_or_drop (Rewriting.emb (∼φ_Clay)) (by simp) (Or.inr ⟨_, emb_neg_φ_Clay_eq⟩)
      (p.derivation : ⊢ᴸᴷ¹ (⦃∼φ_Clay⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, h, hs⟩ | ⟨Δ, ψ, s, h, hs⟩ | ⟨e⟩
  · rw [emb_neg_φ_Clay_eq] at h; simp at h
  · exact ⟨Δ, ψ, s, h, hs⟩
  · exact (not_drop_conclusion hCon p (Classical.choice e)).elim

end PCNPStep2

#print axioms PCNPStep2.delivery_8_2
#print axioms PCNPStep2.delivery_8_3
