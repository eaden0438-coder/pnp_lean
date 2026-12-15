import Audit.PADiagSent

/-! # reduction of the official-component endpoint to two PA sentences (purely syntactic, LK2).

`𝗣𝗔 ⊢ diagSent ρDiagTH` (pinned graphs) is transported to `diagSentOff ρDiagTH` (official graphs
`polyBoundGraph`, `acceptsWithinFormula`) along the two PA-internal equivalence sentences `pbEqSent`,
`accEqSent`. No soundness, completeness or models.
Earlier, the two sentences were not derivable while the official graphs were `codeOfPartrec'` (ε-chosen codes).
Now the official graphs are now spelled with the explicit codes `c_poly` / `c_acc`
(PCNPStep2/SigmaSAT.lean, ℕ-agreement `*_agree_eps`), so the two sentences are derived below by LK2. -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.CU
open PCNPStep2.Pin

/-- universal-closure elimination (converse of `thm_allClosure`). -/
theorem hyp_allClosure_embInst {T : ArithmeticTheory} : ∀ {m : ℕ} (φ : ArithmeticSemisentence m),
    Thm T (Rewriting.emb (∀¹* φ : ArithmeticSentence)) →
    ∀ (τ : Fin m → SyntacticTerm ℒₒᵣ) (H : Finset (Proposition ℒₒᵣ)), Hyp T H (Rew.embSubsts τ ▹ φ)
  | 0, φ, h, τ, H => by
    have hc : (Rew.embSubsts τ) = (Rew.emb : Rew ℒₒᵣ Empty 0 ℕ 0) :=
      Rew.ext _ _ (fun i => i.elim0) (fun i => i.elim)
    rw [hc]; exact Hyp.ofThm h
  | m + 1, φ, h, τ, H => by
    have h1 := hyp_allClosure_embInst (∀¹ φ) h (fun i => τ i.succ) H
    rw [Rewriting.app_all] at h1
    have h2 := Hyp.allE h1 (τ 0)
    rw [embSubsts_q_subst] at h2
    have e : (τ 0 :> fun i => τ i.succ) = τ := by funext i; cases i using Fin.cases <;> rfl
    rwa [e] at h2

lemma embSubsts_subst_gen {k m : ℕ} (φ : ArithmeticSemisentence k) (τ : Fin m → SyntacticTerm ℒₒᵣ)
    (v : Fin k → Semiterm ℒₒᵣ Empty m) :
    (Rew.embSubsts τ ▹ (Rew.subst v ▹ φ) : Proposition ℒₒᵣ) =
      Rew.embSubsts (fun i => Rew.embSubsts τ (v i)) ▹ φ := by
  rw [← TransitiveRewriting.comp_app]
  have hc : (Rew.embSubsts τ).comp (Rew.subst v) = Rew.embSubsts (fun i => Rew.embSubsts τ (v i)) :=
    Rew.ext _ _ (fun i => by simp [Rew.comp_app]) (fun i : Empty => i.elim)
  rw [hc]

/-- `∀t ∀x ∀k (polyBoundGraph(t,x,k) ↔ polyBoundGraphPinned(t,x,k))`. -/
noncomputable def pbEqSent : ArithmeticSentence := ∀¹* (polyBoundGraph 🡘 polyBoundGraphPinned)

/-- `∀e ∀x ∀t (acceptsWithinFormula(e,x,t) ↔ acceptsWithinFormulaPinned(e,x,t))`. -/
noncomputable def accEqSent : ArithmeticSentence := ∀¹* (acceptsWithinFormula 🡘 acceptsWithinFormulaPinned)

/-- propositional transport: `p' → (r ↔ ¬a')`, `p → p'`, `a ↔ a'` give `p → (r ↔ ¬a)`. -/
theorem hyp_transport {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {p p' r a a' : Proposition ℒₒᵣ}
    (h : Hyp T H (p' 🡒 (r 🡘 ∼a'))) (hp : Hyp T H (p 🡒 p')) (ha : Hyp T H (a 🡘 a')) :
    Hyp T H (p 🡒 (r 🡘 ∼a)) := by
  refine Hyp.impI ?_
  set H1 := insert p H
  have hra : Hyp T H1 (r 🡘 ∼a') :=
    Hyp.mp (h.wk (by simp [H1])) (Hyp.mp (hp.wk (by simp [H1])) (Hyp.hyp (by simp [H1])))
  have h3 : Hyp T H1 (r 🡒 ∼a') := Hyp.andL hra
  have h4 : Hyp T H1 (∼a' 🡒 r) := Hyp.andR hra
  have haa : Hyp T H1 (a 🡒 a') := Hyp.andL (ha.wk (by simp [H1]))
  have hab : Hyp T H1 (a' 🡒 a) := Hyp.andR (ha.wk (by simp [H1]))
  refine Hyp.andI ?_ ?_
  · refine Hyp.impI (Hyp.notI ?_)
    have hr : Hyp T (insert a (insert r H1)) r := Hyp.hyp (by simp)
    have hA : Hyp T (insert a (insert r H1)) a := Hyp.hyp (by simp)
    exact Hyp.absurd (Hyp.mp (haa.wk (by intro x; simp; tauto)) hA)
      (Hyp.mp (h3.wk (by intro x; simp; tauto)) hr)
  · refine Hyp.impI ?_
    refine Hyp.mp (h4.wk (by simp)) (Hyp.notI ?_)
    have hA : Hyp T (insert a' (insert (∼a) H1)) a' := Hyp.hyp (by simp)
    have hn : Hyp T (insert a' (insert (∼a) H1)) (∼a) := Hyp.hyp (by simp)
    exact Hyp.absurd (Hyp.mp (hab.wk (by intro x; simp; tauto)) hA) hn

/-- the pinned diagonal matrix entails the official one, given the two PA sentences. -/
theorem uimp_diagMat_off (ρ : ArithmeticSemisentence 1) (hpb : 𝗣𝗔 ⊢ pbEqSent) (hac : 𝗣𝗔 ⊢ accEqSent) :
    UImp 𝗣𝗔 (diagMat ρ) (diagMatOff ρ) := by
  intro τ H h
  simp only [diagMat, diagMatOff, LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff,
    LogicalConnective.HomClass.map_neg, embSubsts_subst_gen] at h ⊢
  have ip := hyp_allClosure_embInst _ (Thm.of_provable hpb)
    (fun i => Rew.embSubsts τ ((![#0, #1, #2] : Fin 3 → Semiterm ℒₒᵣ Empty 4) i)) H
  have ia := hyp_allClosure_embInst _ (Thm.of_provable hac)
    (fun i => Rew.embSubsts τ ((![#3, #1, #0] : Fin 3 → Semiterm ℒₒᵣ Empty 4) i)) H
  simp only [LogicalConnective.HomClass.map_iff] at ip ia
  exact hyp_transport h (Hyp.andL ip) ia

/-- **reduction**: `𝗣𝗔 ⊢ diagSentOff ρDiagTH` from `PA_diagSent_TH` and the two PA sentences. -/
theorem PA_diagSentOff_of_eq (hpb : 𝗣𝗔 ⊢ pbEqSent) (hac : 𝗣𝗔 ⊢ accEqSent) : 𝗣𝗔 ⊢ diagSentOff ρDiagTH :=
  Thm.provable (UImp.thm ((uimp_diagMat_off ρDiagTH hpb hac).all.ex.all.all) (Thm.of_provable PA_diagSent_TH))

theorem PA_not_σOf_of_eq (hpb : 𝗣𝗔 ⊢ pbEqSent) (hac : 𝗣𝗔 ⊢ accEqSent) :
    𝗣𝗔 ⊢ (∼σOf ρDiagTH : ArithmeticSentence) :=
  provable_not_σOf_of_diag ρDiagTH (PA_diagSentOff_of_eq hpb hac)

/-- **conditional** transfer: the only premises are the two PA-internal graph equivalences (no hacc). -/
theorem diagTH_transfer_of_graphEq (hpb : 𝗣𝗔 ⊢ pbEqSent) (hac : 𝗣𝗔 ⊢ accEqSent) :
    ClayDerivesOf envOfFormulaP ρDiagTH (∼σOf ρDiagTH) :=
  diagTH_transfer_of_diag (PA_diagSentOff_of_eq hpb hac)

/-! ### the official components are the standard codes; the two PA sentences, and the unconditional transfer -/

/-- the official clock graph is (syntactically) the standard code `c_poly`. -/
theorem polyBoundGraph_eq_pinned : polyBoundGraph = polyBoundGraphPinned := rfl

/-- the official acceptance formula is (syntactically) the standard code `c_acc` at output `1`. -/
theorem acceptsWithinFormula_eq_pinned : acceptsWithinFormula = acceptsWithinFormulaPinned := rfl

theorem hyp_iff_refl {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} (φ : Proposition ℒₒᵣ) :
    Hyp T H (φ 🡘 φ) :=
  Hyp.andI (Hyp.impI (Hyp.hyp (by simp))) (Hyp.impI (Hyp.hyp (by simp)))

/-- **`𝗣𝗔 ⊢ ∀t ∀x ∀k (polyBoundGraph ↔ polyBoundGraphPinned)`** (LK2). -/
theorem PA_pbEqSent : 𝗣𝗔 ⊢ pbEqSent := by
  refine Thm.provable (thm_allClosure _ (fun τ H => ?_))
  rw [polyBoundGraph_eq_pinned]
  simp only [LogicalConnective.HomClass.map_iff]
  exact hyp_iff_refl _

/-- **`𝗣𝗔 ⊢ ∀e ∀x ∀t (acceptsWithinFormula ↔ acceptsWithinFormulaPinned)`** (LK2). -/
theorem PA_accEqSent : 𝗣𝗔 ⊢ accEqSent := by
  refine Thm.provable (thm_allClosure _ (fun τ H => ?_))
  rw [acceptsWithinFormula_eq_pinned]
  simp only [LogicalConnective.HomClass.map_iff]
  exact hyp_iff_refl _

/-- **`𝗣𝗔 ⊢ diagSentOff ρDiagTH`** (official components). -/
theorem PA_diagSentOff_TH : 𝗣𝗔 ⊢ diagSentOff ρDiagTH := PA_diagSentOff_of_eq PA_pbEqSent PA_accEqSent

/-- **`𝗣𝗔 ⊢ ∼σOf ρDiagTH`** (official components). -/
theorem PA_not_σOf_TH : 𝗣𝗔 ⊢ (∼σOf ρDiagTH : ArithmeticSentence) := PA_not_σOf_of_eq PA_pbEqSent PA_accEqSent

/-- **Unconditional transfer**: no hacc, no "PA proves it" premise. -/
theorem diagTH_transfer_uncond : ClayDerivesOf envOfFormulaP ρDiagTH (∼σOf ρDiagTH) :=
  diagTH_transfer_of_graphEq PA_pbEqSent PA_accEqSent

end PCNPStep2.CU
