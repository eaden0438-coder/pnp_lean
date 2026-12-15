import Audit.PinnedTH
import Audit.Sigma1Syn

/-! # PA-internal stage for `σOfTH` — syntactic reduction (no soundness, completeness, models)

All derivations here are LK2 derivations built with the `Hyp`/`Thm` toolkit of `Audit/Sigma1Syn.lean`. -/

set_option linter.all false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.Pin

section Reduce
variable {T : ArithmeticTheory}

/-- `P` entails `Q` uniformly under every term substitution of its bound variables. -/
def UImp {n : ℕ} (T : ArithmeticTheory) (P Q : ArithmeticSemisentence n) : Prop :=
  ∀ (τ : Fin n → SyntacticTerm ℒₒᵣ) (H : Finset (Proposition ℒₒᵣ)),
    Hyp T H (Rew.embSubsts τ ▹ P) → Hyp T H (Rew.embSubsts τ ▹ Q)

lemma shift_embSubsts {n} (τ : Fin n → SyntacticTerm ℒₒᵣ) (φ : ArithmeticSemisentence n) :
    Rewriting.shift (Rew.embSubsts τ ▹ φ : Proposition ℒₒᵣ) =
      Rew.embSubsts (fun i => Rew.shift (τ i)) ▹ φ := by
  have hc : Rew.shift.comp (Rew.embSubsts τ) = Rew.embSubsts (fun i => Rew.shift (τ i)) := by
    refine Rew.ext _ _ (fun i => ?_) (fun i => ?_)
    · simp [Rew.comp_app]
    · exact i.elim
  unfold Rewriting.shift
  rw [← TransitiveRewriting.comp_app, hc]

theorem UImp.all {n} {P Q : ArithmeticSemisentence (n + 1)} (h : UImp T P Q) : UImp T (∀¹ P) (∀¹ Q) := by
  intro τ H hP
  rw [Rewriting.app_all] at hP ⊢
  refine Hyp.allI ?_
  rw [embSubsts_q_free]
  apply h
  have h1 := hP.shift
  rw [← Rewriting.app_all, shift_embSubsts, Rewriting.app_all] at h1
  have h2 := Hyp.allE h1 &0
  rwa [embSubsts_q_subst] at h2

theorem UImp.ex {n} {P Q : ArithmeticSemisentence (n + 1)} (h : UImp T P Q) : UImp T (∃¹ P) (∃¹ Q) := by
  intro τ H hP
  rw [Rewriting.app_exs] at hP ⊢
  refine Hyp.exE hP ?_
  rw [embSubsts_q_free, ← Rewriting.app_exs, shift_embSubsts, Rewriting.app_exs]
  refine Hyp.exI &0 ?_
  rw [embSubsts_q_subst]
  exact h _ _ (Hyp.hyp (by simp))

lemma embSubsts_nil (φ : ArithmeticSentence) :
    (Rew.embSubsts (![] : Fin 0 → SyntacticTerm ℒₒᵣ) ▹ (φ : ArithmeticSemisentence 0)) = (φ : Proposition ℒₒᵣ) := by
  have hc : (Rew.embSubsts (![] : Fin 0 → SyntacticTerm ℒₒᵣ)) = Rew.emb := by
    refine Rew.ext _ _ (fun i => i.elim0) (fun i => i.elim)
  rw [hc]

theorem UImp.thm {P Q : ArithmeticSentence} (h : UImp T P Q) (hp : Thm T (Rewriting.emb P)) :
    Thm T (Rewriting.emb Q) := by
  have := h ![] ∅ (by rw [embSubsts_nil]; exact Hyp.thm_iff.mpr hp)
  rw [embSubsts_nil] at this
  exact Hyp.thm_iff.mp this

/-- The propositional core: `p → (r ↔ ¬a)` refutes `p ∧ (a ↔ r)`. -/
theorem hyp_diag_core {H : Finset (Proposition ℒₒᵣ)} {p a r : Proposition ℒₒᵣ}
    (h : Hyp T H (p 🡒 (r 🡘 ∼a))) : Hyp T H (∼(p ⋏ (a 🡘 r))) := by
  refine Hyp.notI ?_
  set H' := insert (p ⋏ (a 🡘 r)) H
  have hc : Hyp T H' (p ⋏ (a 🡘 r)) := Hyp.hyp (by simp [H'])
  have hp : Hyp T H' p := Hyp.andL hc
  have har : Hyp T H' (a 🡘 r) := Hyp.andR hc
  have hra : Hyp T H' (r 🡘 ∼a) := Hyp.mp (h.wk (by simp [H'])) hp
  have h1 : Hyp T H' (a 🡒 r) := Hyp.andL har
  have h2 : Hyp T H' (r 🡒 a) := Hyp.andR har
  have h3 : Hyp T H' (r 🡒 ∼a) := Hyp.andL hra
  have h4 : Hyp T H' (∼a 🡒 r) := Hyp.andR hra
  refine Hyp.cases a ?_ ?_
  · have ha : Hyp T (insert a H') a := Hyp.hyp (by simp)
    exact Hyp.absurd ha (Hyp.mp (h3.wk (by simp)) (Hyp.mp (h1.wk (by simp)) ha))
  · have hna : Hyp T (insert (∼a) H') (∼a) := Hyp.hyp (by simp)
    exact Hyp.absurd (Hyp.mp (h2.wk (by simp)) (Hyp.mp (h4.wk (by simp)) hna)) hna

/-- The diagonal-property matrix (variables `#0 = t, #1 = x, #2 = k, #3 = e`):
`PB(t,x,k) → (ρ(x) ↔ ¬Acc(e,x,t))`. -/
def diagMat (ρ : ArithmeticSemisentence 1) : ArithmeticSemisentence 4 :=
  polyBoundGraphPinned /[#0, #1, #2] 🡒 ((ρ /[#1]) 🡘 ∼(acceptsWithinFormulaPinned /[#3, #1, #0]))

/-- `∀e ∀k ∃x ∀t (PB(t,x,k) → (ρ(x) ↔ ¬Acc(e,x,t)))`. -/
def diagSent (ρ : ArithmeticSemisentence 1) : ArithmeticSentence := ∀¹ ∀¹ ∃¹ ∀¹ diagMat ρ

theorem uimp_diagMat (ρ : ArithmeticSemisentence 1) : UImp T (diagMat ρ) (∼matOfPinned ρ) := by
  intro τ H h
  simp only [diagMat, matOfPinned, LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff,
    LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_and] at h ⊢
  exact hyp_diag_core h

theorem neg_σOfPinned (ρ : ArithmeticSemisentence 1) :
    (∼σOfPinned ρ : ArithmeticSentence) = ∀¹ ∀¹ ∃¹ ∀¹ ∼matOfPinned ρ := by
  simp [σOfPinned]

/-- **Syntactic reduction**: a derivation of the diagonal property gives a derivation of `∼σOfPinned ρ`. -/
theorem thm_not_σOfPinned_of_diag (ρ : ArithmeticSemisentence 1)
    (h : Thm T (Rewriting.emb (diagSent ρ))) :
    Thm T (Rewriting.emb (∼σOfPinned ρ : ArithmeticSentence)) := by
  rw [neg_σOfPinned]
  exact UImp.thm ((uimp_diagMat ρ).all.ex.all.all) h

theorem provable_not_σOfPinned_of_diag (ρ : ArithmeticSemisentence 1)
    (h : T ⊢ diagSent ρ) : T ⊢ (∼σOfPinned ρ : ArithmeticSentence) :=
  Thm.provable (thm_not_σOfPinned_of_diag ρ (Thm.of_provable h))

/-- For `σOfTH`. -/
theorem PA_not_σOfTH_of_diag (h : 𝗣𝗔 ⊢ diagSent ρDiagTH) : 𝗣𝗔 ⊢ (∼σOfTH : ArithmeticSentence) :=
  provable_not_σOfPinned_of_diag ρDiagTH h

end Reduce

/-! ### ℕ-sanity (semantic audit fact only; not used in any PA derivation) -/

lemma diagMat_spec (ρ : ArithmeticSemisentence 1) (t x k e : ℕ) :
    (diagMat ρ).Evalb (t :> x :> k :> e :> finZeroElim) ↔
      (t = polyBound x k → (ρ.Evalb ![x] ↔ ¬ acceptsWithin e x t)) := by
  simp only [diagMat, LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff,
    LogicalConnective.HomClass.map_neg, Semiformula.eval_substs]
  have h1 : (Semiterm.val (L := ℒₒᵣ) (M := ℕ) (t :> x :> k :> e :> finZeroElim) Empty.elim ∘ (![#0, #1, #2] : Fin 3 → Semiterm ℒₒᵣ Empty 4)) = (t :> ![x, k]) := by
    funext i; fin_cases i <;> rfl
  have h2 : (Semiterm.val (L := ℒₒᵣ) (M := ℕ) (t :> x :> k :> e :> finZeroElim) Empty.elim ∘ (![#1] : Fin 1 → Semiterm ℒₒᵣ Empty 4)) = ![x] := by
    funext i; fin_cases i; rfl
  have h3 : (Semiterm.val (L := ℒₒᵣ) (M := ℕ) (t :> x :> k :> e :> finZeroElim) Empty.elim ∘ (![#3, #1, #0] : Fin 3 → Semiterm ℒₒᵣ Empty 4)) = ![e, x, t] := by
    funext i; fin_cases i <;> rfl
  rw [h1, h2, h3]
  have hp := polyBoundGraphPinned_spec t x k
  have ha := acceptsWithinFormulaPinned_spec e x t
  simp only [Semiformula.Evalb] at hp ha
  simp only [LogicalConnective.Prop.arrow_eq, LogicalConnective.Prop.iff_eq, LogicalConnective.Prop.neg_eq, hp, ha]

theorem nat_models_diagSent_TH : ℕ↓[ℒₒᵣ] ⊧ diagSent ρDiagTH := by
  rw [models_iff]
  unfold diagSent
  simp only [Semiformula.eval_ex, Semiformula.eval_all]
  intro e k
  refine ⟨encode (diagInput e k), fun t => ?_⟩
  exact (diagMat_spec ρDiagTH t (encode (diagInput e k)) k e).mpr (by
    rintro rfl; exact ρDiagTH_diagInput e k)


/-! ### The same reduction with the official components (`σOf`), and the transfer -/

section ReduceOff
variable {T : ArithmeticTheory}

noncomputable def diagMatOff (ρ : ArithmeticSemisentence 1) : ArithmeticSemisentence 4 :=
  polyBoundGraph /[#0, #1, #2] 🡒 ((ρ /[#1]) 🡘 ∼(acceptsWithinFormula /[#3, #1, #0]))

noncomputable def diagSentOff (ρ : ArithmeticSemisentence 1) : ArithmeticSentence := ∀¹ ∀¹ ∃¹ ∀¹ diagMatOff ρ

theorem uimp_diagMatOff (ρ : ArithmeticSemisentence 1) : UImp T (diagMatOff ρ) (∼matOf ρ) := by
  intro τ H h
  simp only [diagMatOff, matOf, accessMatrix, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg,
    LogicalConnective.HomClass.map_and] at h ⊢
  exact hyp_diag_core h

theorem neg_σOf (ρ : ArithmeticSemisentence 1) :
    (∼σOf ρ : ArithmeticSentence) = ∀¹ ∀¹ ∃¹ ∀¹ ∼matOf ρ := by
  simp [σOf]

theorem provable_not_σOf_of_diag (ρ : ArithmeticSemisentence 1)
    (h : T ⊢ diagSentOff ρ) : T ⊢ (∼σOf ρ : ArithmeticSentence) := by
  have h' := Thm.of_provable h
  have : Thm T (Rewriting.emb (∼σOf ρ : ArithmeticSentence)) := by
    rw [neg_σOf]; exact UImp.thm ((uimp_diagMatOff ρ).all.ex.all.all) h'
  exact Thm.provable this

end ReduceOff

/-! ### `ρDiagTH` is not a CSP predicate (witness: the well-formed word `[true]`) -/

section Unpresented
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib Cslib.Complexity Cslib.Encoding Cslib.Logic.PL

/-- Machine code 1: one transition, no output, then no further transition. -/
def desc1 : Desc := ⟨0, 0, [(⟨0, none, []⟩, ⟨0, [], none, none⟩)]⟩

theorem encode_desc1 : encode desc1 = 1 := rfl

theorem decode_one_desc : decode (α := Desc) 1 = some desc1 := by
  rw [← encode_desc1, encodek]

theorem step_out_none (d : Desc) (hd : ∀ e ∈ d.table, e.2.output = none) (x : List ℕ) (c : SCfg) :
    (Universal.step d x c).2 = none := by
  unfold Universal.step
  split
  · rfl
  · split
    · rfl
    · rename_i e he; exact hd e (List.mem_of_find?_eq_some he)

theorem iter_out_nil (d : Desc) (hd : ∀ e ∈ d.table, e.2.output = none) (x : List ℕ) :
    ∀ t, ((stepOut d x)^[t] (init d, [])).2 = []
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    simp only [stepOut, step_out_none d hd, Option.toList_none, List.append_nil]
    exact iter_out_nil d hd x t

theorem not_acceptsWithin_one (x t : ℕ) : ¬ acceptsWithin 1 x t := by
  unfold acceptsWithin
  rw [decode_one_desc]
  cases decode (α := List Bool) x with
  | none => simp
  | some w =>
    simp only [universal, simulate]
    rw [iter_out_nil desc1 (by intro e he; simp [desc1] at he; rw [he]) _ t]
    simp

theorem ρDiagTH_two : ρDiagTH.Evalb ![encode [true]] := by
  rw [ρDiagTH_spec, Ex.DiagTHP_encode]
  exact not_acceptsWithin_one _ _

theorem encCNF_ne_true (φ : CNF ℕ) : encCNF φ ≠ [true] := by
  intro h
  cases φ with
  | nil => exact absurd h (by simp [encCNF])
  | cons c l =>
    rw [encCNF, Turing.MultiTapeTM.encList_cons] at h
    have hl := congrArg List.length h
    rw [List.length_append, Turing.MultiTapeTM.frame, length_delimit] at hl
    have h0 : ((Turing.MultiTapeTM.encList (encPair encNat encBool)) c).length = 0 := by simp only [List.length_singleton] at hl; omega
    rw [List.length_eq_zero_iff] at h0
    have hR : ((Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList (encPair encNat encBool))) l).length = 0 := by
      simp only [List.length_singleton] at hl; omega
    rw [List.length_eq_zero_iff] at hR
    rw [h0, hR] at h
    have : Turing.MultiTapeTM.frame ([] : List Bool) = [false] := rfl
    rw [this] at h
    simp at h

theorem ρDiagTH_unpresented : ∀ Γ : LangS, ¬ ∀ x, ρDiagTH.Evalb ![x] ↔ SATΓ Γ x := by
  intro Γ h
  obtain ⟨w, hw, φ, hφ, -⟩ := (h (encode [true])).mp ρDiagTH_two
  rw [encodek] at hw; cases hw
  exact encCNF_ne_true φ hφ

end Unpresented

/-! ### Transfer (no hacc): the only remaining premise is the PA derivation itself -/

/-- `σOf ρDiagTH` (official components) is rule-derivable as soon as PA proves it. -/
theorem diagTH_transfer_free (hp : 𝗣𝗔 ⊢ ∼σOf ρDiagTH) :
    ClayDerivesOf envOfFormulaP ρDiagTH (∼σOf ρDiagTH) :=
  transfer_free ρDiagTH_unpresented hp

/-- … and the PA premise reduces syntactically to the diagonal property. -/
theorem diagTH_transfer_of_diag (h : 𝗣𝗔 ⊢ diagSentOff ρDiagTH) :
    ClayDerivesOf envOfFormulaP ρDiagTH (∼σOf ρDiagTH) :=
  diagTH_transfer_free (provable_not_σOf_of_diag ρDiagTH h)

theorem nat_models_not_σOf_ρDiagTH : ¬ ℕ↓[ℒₒᵣ] ⊧ σOf ρDiagTH := by
  rw [models_σOf]; exact not_decides_ρDiagTH

end PCNPStep2.Pin
