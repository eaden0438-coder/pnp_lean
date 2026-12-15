import Audit.SecondCompression
/-! (1)(2): Pol(NAE₃) = projections and their negations. (the Boolean clone lemma,
  `folds_absorbs` and `foldsLoss_iff_absorbsLoss` moved, unchanged, to Audit/Defs.lean section Fold, so that the
  retention can be derived from them.) -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2

section Clone

/-- negation reads a single coordinate: FoldsLoss as defined excludes it (no adjustment needed). -/
theorem opNeg_not_folding :
    ¬ ((∃ b, opNeg = fun _ => b) ∨ ¬ ∃ (i : Fin 1) (g : Bool → Bool), opNeg = fun t => g (t i)) := by
  rintro (⟨b, hb⟩ | h)
  · have h1 := congrFun hb (fun _ => false); have h2 := congrFun hb (fun _ => true)
    simp [opNeg] at h1 h2; simp_all
  · exact h ⟨0, fun b => !b, rfl⟩

/-! ### (2) Pol(NAE₃) = projections and their negations -/

theorem nae_not_folds : ¬ FoldsLoss naeLangS := fun h => folds_absorbs h noSchaefer_nae

/-- every polymorphism of NAE₃, any arity, is a projection or a negated projection; conversely these are all
  polymorphisms. -/
theorem nae_pol {m : ℕ} (f : (Fin m → Bool) → Bool) :
    ClosedS naeLangS f ↔ ∃ i : Fin m, f = (fun t => t i) ∨ f = (fun t => !t i) := by
  constructor
  · intro hf
    by_contra hno
    apply nae_not_folds
    refine ⟨m, f, hf, ?_⟩
    by_cases hu : ∃ (i : Fin m) (g : Bool → Bool), f = fun t => g (t i)
    · obtain ⟨i, g, rfl⟩ := hu
      left
      cases h0 : g false <;> cases h1 : g true
      · exact ⟨false, funext fun t => by cases t i <;> simp [h0, h1]⟩
      · exact absurd ⟨i, Or.inl (funext fun t => by cases h : t i <;> simp [h0, h1, h])⟩ hno
      · exact absurd ⟨i, Or.inr (funext fun t => by cases h : t i <;> simp [h0, h1, h])⟩ hno
      · exact ⟨true, funext fun t => by cases t i <;> simp [h0, h1]⟩
    · exact Or.inr hu
  · rintro ⟨i, rfl | rfl⟩
    · exact (closedS_nae_iff _).2 (closed_projC _ i)
    · refine (closedS_nae_iff _).2 ?_
      exact closed_minor (fun _ : Fin 1 => i) nae_closed_neg

/-- not folding ⇒ none of the six (via FoldsLoss ↔ AbsorbsLoss). -/
theorem noSchaefer_of_notFolds {Γ : LangS} (h : ¬ FoldsLoss Γ) : NoSchaefer Γ :=
  not_not.1 fun hA => h (absorbs_folds hA)

/-- the existing NAE blocking chains, now fed by the operational fact ¬FoldsLoss NAE (Pol(NAE) computed). -/
theorem nae_chain_op97 (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerives97 naeLangS σ_SAT ∧ ¬ ClayDerives97 naeLangS (∼σ_SAT) :=
  sat_side_chain_97 hCon (noSchaefer_of_notFolds nae_not_folds)

end Clone
end PCNPStep2
