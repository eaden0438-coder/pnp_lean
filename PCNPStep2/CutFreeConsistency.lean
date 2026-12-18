/-
  Re-proof of the three consistency lemmas with original statements unchanged and without using any model
  (no zfc_consistent / Universe / consistent_of_model / soundness; only cut-free LK rules and Hauptsatz).
  The earlier proof indirectly used Foundation's zfc_consistent instance via bounce_8_x_iff_bridge / delivery_8_2.
  Here we construct the derivation directly:
  If 𝗭𝗙𝗖 is inconsistent, take a derivation of ∼A for the finite axioms A used, eliminate cuts via Hauptsatz,
  weaken to ψ[&0], and apply exs (or all) to introduce φ_Clay (or ∼φ_Clay) as a cut-free proof
  whose final step is the delivery (or judgement) step.
-/
import PCNPStep2.BounceAttempt

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

lemma stepOf_cast {L : Language} {Θ : LK.Sequent L} {s : ⊢ᴸᴷ¹ Θ} {Γ Γ' : LK.Sequent L}
    (h : Γ = Γ') (d : ⊢ᴸᴷ¹ Γ) (hs : StepOf s d) : StepOf s (h ▸ d) := by
  subst h; exact hs

lemma isCutFree_cast {L : Language} {Γ Γ' : LK.Sequent L}
    (h : Γ = Γ') (d : ⊢ᴸᴷ¹ Γ) (hd : LK.Derivation.IsCutFree d) :
    LK.Derivation.IsCutFree (h ▸ d) := by
  subst h; exact hd

/-- A completed step inside a cut-free derivation is itself cut-free (by induction on StepOf). -/
theorem isCutFree_of_stepOf {L : Language} {Θ : LK.Sequent L} {s : ⊢ᴸᴷ¹ Θ} {Γ : LK.Sequent L}
    {d : ⊢ᴸᴷ¹ Γ} (h : StepOf s d) (hd : LK.Derivation.IsCutFree d) : LK.Derivation.IsCutFree s := by
  induction h with
  | refl => exact hd
  | cutL d e _ _ => exact absurd hd (LK.Derivation.IsCutFree.not_cut d e)
  | cutR d e _ _ => exact absurd hd (LK.Derivation.IsCutFree.not_cut d e)
  | contraction d _ ih => exact ih (by simpa using hd)
  | weakening d _ ih => exact ih (by simpa using hd)
  | or d _ ih => exact ih (by simpa using hd)
  | andL d e _ ih => exact ih (by simp at hd; exact hd.1)
  | andR d e _ ih => exact ih (by simp at hd; exact hd.2)
  | all d _ ih => exact ih (by simpa using hd)
  | exs d _ ih => exact ih (by simpa using hd)

/-- Syntactic inconsistency of 𝗭𝗙𝗖 (without models): there is a finite A ⊆ 𝗭𝗙𝗖 with a cut-free derivation of ∼A. -/
lemma cutFree_neg_axioms_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :
    ∃ A : Multiset (Sentence ℒₛₑₜ), (∀ a ∈ A, a ∈ 𝗭𝗙𝗖) ∧
      ∃ d : ⊢ᴸᴷ¹ (∼A).map Rewriting.emb, LK.Derivation.IsCutFree d := by
  obtain ⟨A, hA, ⟨e⟩⟩ := Theory.Proof.inconsistent_iff.mp hinc
  have hEq : ∼LK.Sequent.embed A = (∼A).map Rewriting.emb := by
    rw [LK.Sequent.embed, Multiset.map_tilde_comm]
  exact ⟨A, hA, (LK.Derivation.Canonical.hauptsatz (hEq ▸ e)).val,
    (LK.Derivation.Canonical.hauptsatz (hEq ▸ e)).property⟩

/-- If 𝗭𝗙𝗖 is inconsistent, there is a cut-free proof of φ_Clay containing a delivery step (model-free). -/
theorem delivery_step_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :
    ∃ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation ∧
      ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
        (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs s) p.derivation := by
  obtain ⟨A, hA, d, hd⟩ := cutFree_neg_axioms_of_inconsistent hinc
  let ψ0 : Semiproposition ℒₛₑₜ 1 :=
    Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))
  let s : ⊢ᴸᴷ¹ (∼A).map Rewriting.emb + ⦃ψ0/[&0]⦄ := d.weakening
  have hseq : (∼A).map Rewriting.emb + ⦃∃¹ ψ0⦄ = (⦃φ_Clay⦄ + ∼A).map Rewriting.emb := by
    rw [Multiset.map_add, add_comm, emb_φ_Clay_eq.symm]; rfl
  let D : ⊢ᴸᴷ¹ (⦃φ_Clay⦄ + ∼A).map Rewriting.emb := hseq ▸ s.exs
  exact ⟨⟨A, hA, D⟩,
    isCutFree_cast hseq _ (LK.Derivation.IsCutFree.exs _ (LK.Derivation.IsCutFree.weakening hd)),
    _, ψ0, &0, s, emb_φ_Clay_eq.symm, stepOf_cast hseq _ StepOf.refl⟩

/-- If 𝗭𝗙𝗖 is inconsistent, there is a cut-free proof of ∼φ_Clay containing an all judgement step (model-free). -/
theorem judgement_step_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :
    ∃ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation ∧
      ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
        (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) p.derivation := by
  obtain ⟨A, hA, d, hd⟩ := cutFree_neg_axioms_of_inconsistent hinc
  let ψ0 : Semiproposition ℒₛₑₜ 1 :=
    Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)))
  have hsh : ((∼A).map Rewriting.emb : LK.Sequent ℒₛₑₜ)⁺ = (∼A).map Rewriting.emb := by
    simp [Rewriting.shifts, Multiset.map_map]
  let d' : ⊢ᴸᴷ¹ ((∼A).map Rewriting.emb : LK.Sequent ℒₛₑₜ)⁺ := hsh.symm ▸ d
  let s : ⊢ᴸᴷ¹ ((∼A).map Rewriting.emb : LK.Sequent ℒₛₑₜ)⁺ + ⦃Rewriting.free ψ0⦄ :=
    d'.weakening
  have hseq : (∼A).map Rewriting.emb + ⦃∀¹ ψ0⦄ = (⦃∼φ_Clay⦄ + ∼A).map Rewriting.emb := by
    rw [Multiset.map_add, add_comm, emb_neg_φ_Clay_eq.symm]; rfl
  have hs : LK.Derivation.IsCutFree s :=
    LK.Derivation.IsCutFree.weakening (isCutFree_cast hsh.symm d hd)
  let D : ⊢ᴸᴷ¹ (⦃∼φ_Clay⦄ + ∼A).map Rewriting.emb := hseq ▸ s.all
  exact ⟨⟨A, hA, D⟩,
    isCutFree_cast hseq _ (LK.Derivation.IsCutFree.all hs),
    _, ψ0, s, emb_neg_φ_Clay_eq.symm, stepOf_cast hseq _ StepOf.refl⟩

/-- Bounce 8.2 implies consistency of 𝗭𝗙𝗖 (original statement, model-free). -/
theorem consistent_of_bounce_8_2 (h : Bounce_8_2) : Entailment.Consistent 𝗭𝗙𝗖 := by
  refine ⟨fun hinc => ?_⟩
  obtain ⟨p, hp, Γ, ψ, t, s, hψ, hs⟩ := delivery_step_of_inconsistent hinc
  exact h p hp Γ ψ t s hψ hs

/-- Bounce 8.3 implies consistency of 𝗭𝗙𝗖 (original statement, model-free). -/
theorem consistent_of_bounce_8_3 (h : Bounce_8_3) : Entailment.Consistent 𝗭𝗙𝗖 := by
  refine ⟨fun hinc => ?_⟩
  obtain ⟨p, hp, Γ, ψ, s, hψ, hs⟩ := judgement_step_of_inconsistent hinc
  exact h p hp Γ ψ s hψ hs

end PCNPStep2

#print axioms PCNPStep2.isCutFree_of_stepOf
#print axioms PCNPStep2.delivery_step_of_inconsistent
#print axioms PCNPStep2.judgement_step_of_inconsistent
#print axioms PCNPStep2.consistent_of_bounce_8_2
#print axioms PCNPStep2.consistent_of_bounce_8_3
