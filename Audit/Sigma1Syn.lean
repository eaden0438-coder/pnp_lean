import Audit.Hacc
import Foundation.FirstOrder.LK.Simplified
/-! stage ①: purely syntactic arithmetic in Foundation's LK2 calculus (no soundness,
  completeness or models). `Thm T φ` = a cut-ful LK2 derivation of the one-formula sequent {φ}
  from axioms of T (formulas may carry &-variables &i, read as eigenvariables). -/
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable

set_option linter.all false

namespace PCNPStep2
section Syn

variable {L : Language} [L.DecidableEq]

/-- derivable sequent (Finset of propositions) from axioms of T. -/
def Der (T : Theory L) (Γ : Finset (Proposition L)) : Prop := Nonempty (LK2.Derivation T Γ)

/-- derivable formula. -/
abbrev Thm (T : Theory L) (φ : Proposition L) : Prop := Der T {φ}

variable {T : Theory L}

theorem Der.closed {Γ : Finset (Proposition L)} (φ : Proposition L) (h1 : φ ∈ Γ) (h2 : ∼φ ∈ Γ) :
    Der T Γ := ⟨LK2.Derivation.closed Γ φ h1 h2⟩

theorem Der.axm {Γ : Finset (Proposition L)} (σ : Sentence L) (h : σ ∈ T) (h' : (σ : Proposition L) ∈ Γ) :
    Der T Γ := ⟨LK2.Derivation.axm σ h h'⟩

theorem Der.verum {Γ : Finset (Proposition L)} (h : ⊤ ∈ Γ) : Der T Γ := ⟨LK2.Derivation.verum h⟩

theorem Der.and {Γ : Finset (Proposition L)} {φ ψ : Proposition L} (h : φ ⋏ ψ ∈ Γ)
    (d1 : Der T (insert φ Γ)) (d2 : Der T (insert ψ Γ)) : Der T Γ :=
  let ⟨d1⟩ := d1; let ⟨d2⟩ := d2; ⟨LK2.Derivation.and h d1 d2⟩

theorem Der.or {Γ : Finset (Proposition L)} {φ ψ : Proposition L} (h : φ ⋎ ψ ∈ Γ)
    (d : Der T (insert φ (insert ψ Γ))) : Der T Γ :=
  let ⟨d⟩ := d; ⟨LK2.Derivation.or h d⟩

theorem Der.all {Γ : Finset (Proposition L)} {φ : Semiproposition L 1} (h : ∀¹ φ ∈ Γ)
    (d : Der T (insert (Rewriting.free φ) (Γ.image Rewriting.shift))) : Der T Γ :=
  let ⟨d⟩ := d; ⟨LK2.Derivation.all h d⟩

theorem Der.exs {Γ : Finset (Proposition L)} {φ : Semiproposition L 1} (h : ∃¹ φ ∈ Γ)
    (t : SyntacticTerm L) (d : Der T (insert (φ/[t]) Γ)) : Der T Γ :=
  let ⟨d⟩ := d; ⟨LK2.Derivation.exs h t d⟩

theorem Der.wk {Γ Δ : Finset (Proposition L)} (d : Der T Δ) (h : Δ ⊆ Γ) : Der T Γ :=
  let ⟨d⟩ := d; ⟨LK2.Derivation.wk d h⟩

theorem Der.cut {Γ : Finset (Proposition L)} (φ : Proposition L)
    (d1 : Der T (insert φ Γ)) (d2 : Der T (insert (∼φ) Γ)) : Der T Γ :=
  let ⟨d1⟩ := d1; let ⟨d2⟩ := d2; ⟨LK2.Derivation.cut d1 d2⟩

/-- the bridge back to Foundation's `T ⊢ σ` (syntactic: `Proof2.toProof`). -/
theorem Thm.provable {σ : Sentence L} (h : Thm T (σ : Proposition L)) : T ⊢ σ :=
  let ⟨d⟩ := h; ⟨Theory.Proof2.toProof d⟩

theorem Thm.of_provable {σ : Sentence L} (h : T ⊢ σ) : Thm T (σ : Proposition L) :=
  let ⟨b⟩ := h; ⟨b.toProof2⟩

/-- weakening a theorem into any sequent containing it. -/
theorem Thm.wk {φ : Proposition L} {Γ : Finset (Proposition L)} (h : Thm T φ) (hφ : φ ∈ Γ) : Der T Γ :=
  Der.wk h (by simpa using hφ)

theorem Der.mp {Γ : Finset (Proposition L)} {φ : Proposition L} (h : Thm T φ) (d : Der T (insert (∼φ) Γ)) :
    Der T Γ :=
  Der.cut φ (h.wk (by simp)) d

theorem Thm.axm {σ : Sentence L} (h : σ ∈ T) : Thm T (σ : Proposition L) := Der.axm σ h (by simp)

/-- modus ponens. -/
theorem Thm.mp {φ ψ : Proposition L} (h1 : Thm T (φ 🡒 ψ)) (h2 : Thm T φ) : Thm T ψ := by
  refine Der.mp h2 (Der.mp h1 ?_)
  rw [Semiformula.imp_eq]
  have : ∼(∼φ ⋎ ψ) = φ ⋏ ∼ψ := by simp
  rw [this]
  exact Der.and (φ := φ) (ψ := ∼ψ) (by simp) (Der.closed φ (by simp) (by simp)) (Der.closed ψ (by simp) (by simp))

/-- ∀-instantiation. -/
theorem Thm.inst {φ : Semiproposition L 1} (h : Thm T (∀¹ φ)) (t : SyntacticTerm L) : Thm T (φ/[t]) := by
  refine Der.mp h ?_
  rw [Semiformula.neg_all]
  exact Der.exs (φ := ∼φ) (by simp) t (Der.closed (φ/[t]) (by simp) (by simp))

/-- generalisation over the eigenvariable &0 (after shifting). -/
theorem Thm.gen {φ : Semiproposition L 1} (h : Thm T (Rewriting.free φ)) : Thm T (∀¹ φ) :=
  Der.all (φ := φ) (by simp) (Der.wk h (by simp))

/-! ### natural deduction with a finite hypothesis set (all rules derived in LK2) -/

/-- `Hyp T H φ`: φ derivable from hypotheses H (sequent {φ} ∪ ∼H). -/
def Hyp (T : Theory L) (H : Finset (Proposition L)) (φ : Proposition L) : Prop :=
  Der T (insert φ (H.image (∼·)))

theorem Hyp.thm_iff {φ : Proposition L} : Hyp T ∅ φ ↔ Thm T φ := by
  simp [Hyp, Thm]

theorem Hyp.ofThm {H : Finset (Proposition L)} {φ : Proposition L} (h : Thm T φ) : Hyp T H φ :=
  Der.wk h (by simp)

theorem Hyp.hyp {H : Finset (Proposition L)} {φ : Proposition L} (h : φ ∈ H) : Hyp T H φ :=
  Der.closed φ (by simp) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))

theorem Hyp.wk {H H' : Finset (Proposition L)} {φ : Proposition L} (h : Hyp T H φ) (hs : H ⊆ H') :
    Hyp T H' φ :=
  Der.wk h (Finset.insert_subset_insert _ (Finset.image_subset_image hs))

theorem Hyp.mp {H : Finset (Proposition L)} {φ ψ : Proposition L} (h1 : Hyp T H (φ 🡒 ψ))
    (h2 : Hyp T H φ) : Hyp T H ψ := by
  unfold Hyp at *
  refine Der.cut φ (Der.wk h2 (by intro x; simp <;> tauto)) ?_
  refine Der.cut (φ 🡒 ψ) (Der.wk h1 (by intro x; simp <;> tauto)) ?_
  rw [Semiformula.imp_eq]
  have : ∼(∼φ ⋎ ψ) = φ ⋏ ∼ψ := by simp
  rw [this]
  exact Der.and (φ := φ) (ψ := ∼ψ) (by simp) (Der.closed φ (by simp) (by simp))
    (Der.closed ψ (by simp) (by simp))

theorem Hyp.impI {H : Finset (Proposition L)} {φ ψ : Proposition L} (h : Hyp T (insert φ H) ψ) :
    Hyp T H (φ 🡒 ψ) := by
  unfold Hyp at *
  rw [Semiformula.imp_eq]
  exact Der.or (φ := ∼φ) (ψ := ψ) (by simp) (Der.wk h (by intro x; simp <;> tauto))

theorem Hyp.andI {H : Finset (Proposition L)} {φ ψ : Proposition L} (h1 : Hyp T H φ) (h2 : Hyp T H ψ) :
    Hyp T H (φ ⋏ ψ) := by
  unfold Hyp at *
  exact Der.and (φ := φ) (ψ := ψ) (by simp) (Der.wk h1 (by intro x; simp <;> tauto))
    (Der.wk h2 (by intro x; simp <;> tauto))

theorem Hyp.andL {H : Finset (Proposition L)} {φ ψ : Proposition L} (h : Hyp T H (φ ⋏ ψ)) :
    Hyp T H φ := by
  unfold Hyp at *
  refine Der.cut (φ ⋏ ψ) (Der.wk h (by intro x; simp <;> tauto)) ?_
  have : ∼(φ ⋏ ψ) = ∼φ ⋎ ∼ψ := by simp
  rw [this]
  exact Der.or (φ := ∼φ) (ψ := ∼ψ) (by simp) (Der.closed φ (by simp) (by simp))

theorem Hyp.andR {H : Finset (Proposition L)} {φ ψ : Proposition L} (h : Hyp T H (φ ⋏ ψ)) :
    Hyp T H ψ := by
  unfold Hyp at *
  refine Der.cut (φ ⋏ ψ) (Der.wk h (by intro x; simp <;> tauto)) ?_
  have : ∼(φ ⋏ ψ) = ∼φ ⋎ ∼ψ := by simp
  rw [this]
  exact Der.or (φ := ∼φ) (ψ := ∼ψ) (by simp) (Der.closed ψ (by simp) (by simp))

theorem Hyp.orIL {H : Finset (Proposition L)} {φ ψ : Proposition L} (h : Hyp T H φ) :
    Hyp T H (φ ⋎ ψ) := by
  unfold Hyp at *
  exact Der.or (φ := φ) (ψ := ψ) (by simp) (Der.wk h (by intro x; simp <;> tauto))

theorem Hyp.orIR {H : Finset (Proposition L)} {φ ψ : Proposition L} (h : Hyp T H ψ) :
    Hyp T H (φ ⋎ ψ) := by
  unfold Hyp at *
  exact Der.or (φ := φ) (ψ := ψ) (by simp) (Der.wk h (by intro x; simp <;> tauto))

theorem Hyp.verum {H : Finset (Proposition L)} : Hyp T H ⊤ := Der.verum (by simp)

/-- ex falso: from φ and ∼φ anything. -/
theorem Hyp.absurd {H : Finset (Proposition L)} {φ ψ : Proposition L} (h1 : Hyp T H φ)
    (h2 : Hyp T H (∼φ)) : Hyp T H ψ := by
  unfold Hyp at *
  exact Der.cut φ (Der.wk h1 (by intro x; simp <;> tauto)) (Der.wk h2 (by intro x; simp <;> tauto))

/-- ∼-introduction: if φ yields a contradiction pair then ∼φ. -/
theorem Hyp.notI {H : Finset (Proposition L)} {φ : Proposition L} (h : Hyp T (insert φ H) ⊥) :
    Hyp T H (∼φ) := by
  unfold Hyp at *
  refine Der.cut ⊥ (Der.wk h (by intro x; simp <;> tauto)) ?_
  exact Der.verum (by simp)

/-- classical case split. -/
theorem Hyp.cases {H : Finset (Proposition L)} (φ : Proposition L) {ψ : Proposition L}
    (h1 : Hyp T (insert φ H) ψ) (h2 : Hyp T (insert (∼φ) H) ψ) : Hyp T H ψ := by
  unfold Hyp at *
  refine Der.cut φ (Der.wk h2 (by intro x; simp <;> tauto)) ?_
  exact Der.wk h1 (by intro x; simp <;> tauto)

theorem Hyp.orE {H : Finset (Proposition L)} {φ ψ χ : Proposition L} (h : Hyp T H (φ ⋎ ψ))
    (h1 : Hyp T (insert φ H) χ) (h2 : Hyp T (insert ψ H) χ) : Hyp T H χ := by
  refine Hyp.cases φ h1 (Hyp.cases ψ (h2.wk (by intro x; simp <;> tauto)) ?_)
  exact Hyp.absurd (φ := φ ⋎ ψ) (h.wk (by intro x; simp <;> tauto))
    (by have : ∼(φ ⋎ ψ) = ∼φ ⋏ ∼ψ := by simp
        rw [this]; exact Hyp.andI (Hyp.hyp (by simp)) (Hyp.hyp (by simp)))

theorem Hyp.allE {H : Finset (Proposition L)} {φ : Semiproposition L 1} (h : Hyp T H (∀¹ φ))
    (t : SyntacticTerm L) : Hyp T H (φ/[t]) := by
  unfold Hyp at *
  refine Der.cut (∀¹ φ) (Der.wk h (by intro x; simp <;> tauto)) ?_
  rw [Semiformula.neg_all]
  exact Der.exs (φ := ∼φ) (by simp) t (Der.closed (φ/[t]) (by simp) (by simp))

theorem Hyp.exI {H : Finset (Proposition L)} {φ : Semiproposition L 1} (t : SyntacticTerm L)
    (h : Hyp T H (φ/[t])) : Hyp T H (∃¹ φ) := by
  unfold Hyp at *
  exact Der.exs (φ := φ) (by simp) t (Der.wk h (by intro x; simp <;> tauto))

theorem Der.shift {Γ : Finset (Proposition L)} (d : Der T Γ) : Der T (Γ.image Rewriting.shift) :=
  let ⟨d⟩ := d; ⟨LK2.Derivation.shift d⟩

theorem Hyp.shift {H : Finset (Proposition L)} {φ : Proposition L} (h : Hyp T H φ) :
    Hyp T (H.image Rewriting.shift) (Rewriting.shift φ) := by
  unfold Hyp at *
  refine Der.wk (Der.shift h) ?_
  intro x; simp [Finset.mem_image]

theorem Hyp.allI {H : Finset (Proposition L)} {ψ : Semiproposition L 1}
    (h : Hyp T (H.image Rewriting.shift) (Rewriting.free ψ)) : Hyp T H (∀¹ ψ) := by
  unfold Hyp at *
  refine Der.all (φ := ψ) (by simp) (Der.wk h ?_)
  intro x; simp [Finset.mem_image]
  rintro (rfl | ⟨a, ha, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨a, ha, by simp⟩)

theorem Hyp.exE {H : Finset (Proposition L)} {φ : Semiproposition L 1} {χ : Proposition L}
    (h : Hyp T H (∃¹ φ))
    (k : Hyp T (insert (Rewriting.free φ) (H.image Rewriting.shift)) (Rewriting.shift χ)) : Hyp T H χ := by
  unfold Hyp at *
  refine Der.cut (∃¹ φ) (Der.wk h (by intro x; simp <;> tauto)) ?_
  rw [Semiformula.neg_ex]
  refine Der.all (φ := ∼φ) (by simp) (Der.wk k ?_)
  intro x; simp [Finset.mem_image]
  rintro (rfl | rfl | ⟨a, ha, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, by simp⟩))

theorem Thm.ofHyp {φ : Proposition L} (h : Hyp T ∅ φ) : Thm T φ := Hyp.thm_iff.1 h

end Syn

/-! ### PA⁻ arithmetic, syntactically -/
section Arith

@[simp] lemma q_bvar_one' {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ₁ (n₁+1) ξ₂ n₂) :
    ω.q (#1 : Semiterm ℒₒᵣ ξ₁ (n₁ + 2)) = Rew.bShift (ω #0) := Rew.q_bvar_succ ω 0
@[simp] lemma q_bvar_two' {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ₁ (n₁+2) ξ₂ n₂) :
    ω.q (#2 : Semiterm ℒₒᵣ ξ₁ (n₁ + 3)) = Rew.bShift (ω #1) := Rew.q_bvar_succ ω 1
@[simp] lemma q_bvar_three' {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ₁ (n₁+3) ξ₂ n₂) :
    ω.q (#3 : Semiterm ℒₒᵣ ξ₁ (n₁ + 4)) = Rew.bShift (ω #2) := Rew.q_bvar_succ ω 2

abbrev PAm : ArithmeticTheory := 𝗣𝗔⁻

/-- instantiate the outermost ∀ of a theorem and normalise the substitution. -/
macro "inst! " h:ident t:term:max : tactic => `(tactic| (replace $h := Thm.inst $h $t; simp at $h:ident))

theorem thm_ax {σ : ArithmeticSentence} (h : IsPeanoMinusAxiom σ) : Thm PAm (σ : Proposition ℒₒᵣ) :=
  Thm.axm h

theorem funcExt_add_eq : (Rewriting.emb (Theory.Eq.funcExt (L := ℒₒᵣ) Language.Add.add) : Proposition ℒₒᵣ) =
    ∀¹ ∀¹ ∀¹ ∀¹ (“#0 = #2” ⋏ (“#1 = #3” ⋏ ⊤) 🡒 “#0 + #1 = #2 + #3”) := by
  simp [Matrix.conj, Matrix.vecTail, Function.comp_def]
  show (∀¹ ∀¹ ∀¹ ∀¹ _ : Proposition ℒₒᵣ) = _
  congr
  all_goals (try (funext x; fin_cases x)) <;> rfl

theorem funcExt_mul_eq : (Rewriting.emb (Theory.Eq.funcExt (L := ℒₒᵣ) Language.Mul.mul) : Proposition ℒₒᵣ) =
    ∀¹ ∀¹ ∀¹ ∀¹ (“#0 = #2” ⋏ (“#1 = #3” ⋏ ⊤) 🡒 “#0 * #1 = #2 * #3”) := by
  simp [Matrix.conj, Matrix.vecTail, Function.comp_def]
  show (∀¹ ∀¹ ∀¹ ∀¹ _ : Proposition ℒₒᵣ) = _
  congr
  all_goals (try (funext x; fin_cases x)) <;> rfl

theorem relExt_lt_eq : (Rewriting.emb (Theory.Eq.relExt (L := ℒₒᵣ) Language.LT.lt) : Proposition ℒₒᵣ) =
    ∀¹ ∀¹ ∀¹ ∀¹ (“#0 = #2” ⋏ (“#1 = #3” ⋏ ⊤) 🡒 “#0 < #1” 🡒 “#2 < #3”) := by
  simp [Matrix.conj, Matrix.vecTail, Function.comp_def]
  show (∀¹ ∀¹ ∀¹ ∀¹ _ : Proposition ℒₒᵣ) = _
  congr
  all_goals (try (funext x; fin_cases x)) <;> rfl

variable {H : Finset (Proposition ℒₒᵣ)}

theorem PA_eq_refl_syn (t : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!t = !!t” := by
  have h := thm_ax (IsPeanoMinusAxiom.equal _ Theory.IsEqAxiom.refl)
  simp at h
  have h1 := h
  inst! h1 t
  exact Hyp.ofThm h1

theorem PA_eq_symm_syn {t u : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!t = !!u”) : Hyp PAm H “!!u = !!t” := by
  have h := thm_ax (IsPeanoMinusAxiom.equal _ Theory.IsEqAxiom.symm)
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  exact (Hyp.ofThm h1).mp e

theorem PA_eq_trans_syn {t u v : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!t = !!u”)
    (e2 : Hyp PAm H “!!u = !!v”) : Hyp PAm H “!!t = !!v” := by
  have h := thm_ax (IsPeanoMinusAxiom.equal _ Theory.IsEqAxiom.trans)
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  inst! h1 v
  exact ((Hyp.ofThm h1).mp e1).mp e2

theorem PA_add_congr_syn {t u t' u' : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!t = !!t'”)
    (e2 : Hyp PAm H “!!u = !!u'”) : Hyp PAm H “!!t + !!u = !!t' + !!u'” := by
  have h := thm_ax (IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt Language.Add.add))
  rw [funcExt_add_eq] at h
  have h1 := h
  inst! h1 u'
  inst! h1 t'
  inst! h1 u
  inst! h1 t
  exact (Hyp.ofThm h1).mp (Hyp.andI e1 (Hyp.andI e2 Hyp.verum))

theorem PA_mul_congr_syn {t u t' u' : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!t = !!t'”)
    (e2 : Hyp PAm H “!!u = !!u'”) : Hyp PAm H “!!t * !!u = !!t' * !!u'” := by
  have h := thm_ax (IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt Language.Mul.mul))
  rw [funcExt_mul_eq] at h
  have h1 := h
  inst! h1 u'
  inst! h1 t'
  inst! h1 u
  inst! h1 t
  exact (Hyp.ofThm h1).mp (Hyp.andI e1 (Hyp.andI e2 Hyp.verum))

theorem PA_lt_congr_syn {t u t' u' : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!t = !!t'”)
    (e2 : Hyp PAm H “!!u = !!u'”) (l : Hyp PAm H “!!t < !!u”) : Hyp PAm H “!!t' < !!u'” := by
  have h := thm_ax (IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.relExt Language.LT.lt))
  rw [relExt_lt_eq] at h
  have h1 := h
  inst! h1 u'
  inst! h1 t'
  inst! h1 u
  inst! h1 t
  exact ((Hyp.ofThm h1).mp (Hyp.andI e1 (Hyp.andI e2 Hyp.verum))).mp l

theorem PA_add_zero_syn (t : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!t + 0 = !!t” := by
  have h := thm_ax IsPeanoMinusAxiom.addZero
  simp at h
  have h1 := h
  inst! h1 t
  exact Hyp.ofThm h1

theorem PA_add_assoc_syn (t u v : SyntacticTerm ℒₒᵣ) : Hyp PAm H “(!!t + !!u) + !!v = !!t + (!!u + !!v)” := by
  have h := thm_ax IsPeanoMinusAxiom.addAssoc
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  inst! h1 v
  exact Hyp.ofThm h1

theorem PA_add_comm_syn (t u : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!t + !!u = !!u + !!t” := by
  have h := thm_ax IsPeanoMinusAxiom.addComm
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  exact Hyp.ofThm h1

theorem PA_mul_zero_syn (t : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!t * 0 = 0” := by
  have h := thm_ax IsPeanoMinusAxiom.mulZero
  simp at h
  have h1 := h
  inst! h1 t
  exact Hyp.ofThm h1

theorem PA_mul_one_syn (t : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!t * 1 = !!t” := by
  have h := thm_ax IsPeanoMinusAxiom.mulOne
  simp at h
  have h1 := h
  inst! h1 t
  exact Hyp.ofThm h1

theorem PA_mul_assoc_syn (t u v : SyntacticTerm ℒₒᵣ) : Hyp PAm H “(!!t * !!u) * !!v = !!t * (!!u * !!v)” := by
  have h := thm_ax IsPeanoMinusAxiom.mulAssoc
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  inst! h1 v
  exact Hyp.ofThm h1

theorem PA_mul_comm_syn (t u : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!t * !!u = !!u * !!t” := by
  have h := thm_ax IsPeanoMinusAxiom.mulComm
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  exact Hyp.ofThm h1

theorem PA_distr_syn (t u v : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!t * (!!u + !!v) = !!t * !!u + !!t * !!v” := by
  have h := thm_ax IsPeanoMinusAxiom.distr
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  inst! h1 v
  exact Hyp.ofThm h1

theorem PA_zero_lt_one_syn : Hyp PAm H “0 < 1” := by
  have h := thm_ax IsPeanoMinusAxiom.zeroLtOne
  simp at h
  exact Hyp.ofThm h

theorem PA_lt_irrefl_syn (t : SyntacticTerm ℒₒᵣ) : Hyp PAm H (∼“!!t < !!t”) := by
  have h := thm_ax IsPeanoMinusAxiom.ltIrrefl
  simp at h
  have h1 := h
  inst! h1 t
  simpa using Hyp.ofThm h1

theorem PA_lt_trans_syn {t u v : SyntacticTerm ℒₒᵣ} (l1 : Hyp PAm H “!!t < !!u”) (l2 : Hyp PAm H “!!u < !!v”) :
    Hyp PAm H “!!t < !!v” := by
  have h := thm_ax IsPeanoMinusAxiom.ltTrans
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  inst! h1 v
  exact (Hyp.ofThm h1).mp (Hyp.andI l1 l2)

theorem PA_add_lt_add_syn {t u : SyntacticTerm ℒₒᵣ} (v : SyntacticTerm ℒₒᵣ) (l : Hyp PAm H “!!t < !!u”) :
    Hyp PAm H “!!t + !!v < !!u + !!v” := by
  have h := thm_ax IsPeanoMinusAxiom.addLtAdd
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  inst! h1 v
  exact (Hyp.ofThm h1).mp l

macro "form_eq" : tactic => `(tactic| (simp [Semiformula.bexsLTSucc, Semiformula.bexsLT,
  Semiformula.Operator.operator, Semiformula.Operator.LT.sentence_eq, Semiformula.Operator.LE.sentence_eq,
  Semiformula.Operator.Eq.sentence_eq, Matrix.fun_eq_vec_two] <;> (try congr) <;>
  (try (funext x; fin_cases x)) <;> rfl))

theorem zeroLe_eq : (Rewriting.emb PeanoMinus.Axiom.zeroLe : Proposition ℒₒᵣ) = ∀¹ (“0 = #0” ⋎ “0 < #0”) := by
  form_eq
theorem oneLe_eq : (Rewriting.emb PeanoMinus.Axiom.oneLeOfZeroLt : Proposition ℒₒᵣ) =
    ∀¹ (“0 < #0” 🡒 (“1 = #0” ⋎ “1 < #0”)) := by form_eq
theorem addEqOfLt_eq : (Rewriting.emb PeanoMinus.Axiom.addEqOfLt : Proposition ℒₒᵣ) =
    ∀¹ ∀¹ (“#1 < #0” 🡒 ∃¹ (“#0 < #1 + 1” ⋏ “#2 + #0 = #1”)) := by form_eq
theorem ltTri_eq : (Rewriting.emb PeanoMinus.Axiom.ltTri : Proposition ℒₒᵣ) =
    ∀¹ ∀¹ (“#1 < #0” ⋎ (“#1 = #0” ⋎ “#0 < #1”)) := by form_eq

theorem PA_zero_le_syn (t : SyntacticTerm ℒₒᵣ) : Hyp PAm H (“0 = !!t” ⋎ “0 < !!t”) := by
  have h1 := thm_ax IsPeanoMinusAxiom.zeroLe
  rw [zeroLe_eq] at h1
  inst! h1 t
  exact Hyp.ofThm h1

theorem PA_one_le_syn {t : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “0 < !!t”) : Hyp PAm H (“1 = !!t” ⋎ “1 < !!t”) := by
  have h1 := thm_ax IsPeanoMinusAxiom.oneLeOfZeroLt
  rw [oneLe_eq] at h1
  inst! h1 t
  exact (Hyp.ofThm h1).mp l

theorem PA_lt_tri_syn (t u : SyntacticTerm ℒₒᵣ) : Hyp PAm H (“!!t < !!u” ⋎ (“!!t = !!u” ⋎ “!!u < !!t”)) := by
  have h1 := thm_ax IsPeanoMinusAxiom.ltTri
  rw [ltTri_eq] at h1
  inst! h1 t
  inst! h1 u
  exact Hyp.ofThm h1

theorem PA_add_eq_of_lt_syn {t u : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!t < !!u”) :
    Hyp PAm H (∃¹ (“#0 < !!(Rew.bShift u) + 1” ⋏ “!!(Rew.bShift t) + #0 = !!(Rew.bShift u)”)) := by
  have h1 := thm_ax IsPeanoMinusAxiom.addEqOfLt
  rw [addEqOfLt_eq] at h1
  inst! h1 t
  inst! h1 u
  exact (Hyp.ofThm h1).mp l

end Arith
/-! ### numerals, syntactically -/
section Num

variable {H : Finset (Proposition ℒₒᵣ)}

/-- the numeral term n̄ (Foundation's `numeral`: 0, 1, (…(1+1)+…)+1). -/
def nm (n : ℕ) : SyntacticTerm ℒₒᵣ := Semiterm.Operator.const (Semiterm.Operator.numeral ℒₒᵣ n)

lemma nm_zero : nm 0 = ‘0’ := rfl
lemma nm_one : nm 1 = ‘1’ := rfl
lemma nm_add_two (n : ℕ) : nm (n+2) = ‘!!(nm (n+1)) + 1’ := by
  simp [nm, Semiterm.Operator.numeral_add_two, Semiterm.Operator.const, Semiterm.Operator.operator_comp]
  congr 1
  funext x; fin_cases x <;> rfl

theorem PA_num_succ_syn (n : ℕ) : Hyp PAm H “!!(nm n) + 1 = !!(nm (n+1))” := by
  rcases n with _ | n
  · rw [nm_zero, nm_one]
    exact PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_add_zero_syn _)
  · rw [nm_add_two]; exact PA_eq_refl_syn _

theorem PA_num_add_syn (n m : ℕ) : Hyp PAm H “!!(nm n) + !!(nm m) = !!(nm (n+m))” := by
  induction m with
  | zero => rw [nm_zero]; exact PA_add_zero_syn _
  | succ m ih =>
    have e1 : Hyp PAm H “!!(nm n) + !!(nm (m+1)) = !!(nm n) + (!!(nm m) + 1)” :=
      PA_add_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn (PA_num_succ_syn m))
    have e2 : Hyp PAm H “!!(nm n) + (!!(nm m) + 1) = (!!(nm n) + !!(nm m)) + 1” :=
      PA_eq_symm_syn (PA_add_assoc_syn _ _ _)
    have e3 : Hyp PAm H “(!!(nm n) + !!(nm m)) + 1 = !!(nm (n+m)) + 1” :=
      PA_add_congr_syn ih (PA_eq_refl_syn _)
    have e4 : Hyp PAm H “!!(nm (n+m)) + 1 = !!(nm (n+m+1))” := PA_num_succ_syn _
    exact PA_eq_trans_syn e1 (PA_eq_trans_syn e2 (PA_eq_trans_syn e3 e4))

theorem PA_num_mul_syn (n m : ℕ) : Hyp PAm H “!!(nm n) * !!(nm m) = !!(nm (n*m))” := by
  induction m with
  | zero => rw [nm_zero]; exact PA_mul_zero_syn _
  | succ m ih =>
    have e1 : Hyp PAm H “!!(nm n) * !!(nm (m+1)) = !!(nm n) * (!!(nm m) + 1)” :=
      PA_mul_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn (PA_num_succ_syn m))
    have e2 : Hyp PAm H “!!(nm n) * (!!(nm m) + 1) = !!(nm n) * !!(nm m) + !!(nm n) * 1” :=
      PA_distr_syn _ _ _
    have e3 : Hyp PAm H “!!(nm n) * !!(nm m) + !!(nm n) * 1 = !!(nm (n*m)) + !!(nm n)” :=
      PA_add_congr_syn ih (PA_mul_one_syn _)
    have e4 : Hyp PAm H “!!(nm (n*m)) + !!(nm n) = !!(nm (n*m+n))” := PA_num_add_syn _ _
    rw [show n * (m+1) = n*m + n by ring]
    exact PA_eq_trans_syn e1 (PA_eq_trans_syn e2 (PA_eq_trans_syn e3 e4))

theorem PA_num_lt_succ_syn (n : ℕ) : Hyp PAm H “!!(nm n) < !!(nm (n+1))” := by
  have l : Hyp PAm H “0 + !!(nm n) < 1 + !!(nm n)” := PA_add_lt_add_syn _ PA_zero_lt_one_syn
  have e1 : Hyp PAm H “0 + !!(nm n) = !!(nm n)” :=
    PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_add_zero_syn _)
  have e2 : Hyp PAm H “1 + !!(nm n) = !!(nm (n+1))” :=
    PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_num_succ_syn n)
  exact PA_lt_congr_syn e1 e2 l

theorem PA_num_lt_syn {n m : ℕ} (h : n < m) : Hyp PAm H “!!(nm n) < !!(nm m)” := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact PA_lt_trans_syn (ih h) (PA_num_lt_succ_syn m)
    · exact PA_num_lt_succ_syn n

theorem PA_num_ne_syn {n m : ℕ} (h : n ≠ m) : Hyp PAm H (∼“!!(nm n) = !!(nm m)”) := by
  apply Hyp.notI
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have l : Hyp PAm (insert “!!(nm n) = !!(nm m)” H) “!!(nm m) < !!(nm m)” :=
      PA_lt_congr_syn (Hyp.hyp (by simp)) (PA_eq_refl_syn _) (PA_num_lt_syn h)
    exact Hyp.absurd l (PA_lt_irrefl_syn _)
  · have l : Hyp PAm (insert “!!(nm n) = !!(nm m)” H) “!!(nm m) < !!(nm m)” :=
      PA_lt_congr_syn (PA_eq_refl_syn _) (Hyp.hyp (by simp)) (PA_num_lt_syn h)
    exact Hyp.absurd l (PA_lt_irrefl_syn _)

theorem PA_num_nlt_syn {n m : ℕ} (h : ¬ n < m) : Hyp PAm H (∼“!!(nm n) < !!(nm m)”) := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h | rfl
  · apply Hyp.notI
    have l : Hyp PAm (insert “!!(nm n) < !!(nm m)” H) “!!(nm n) < !!(nm n)” :=
      PA_lt_trans_syn (Hyp.hyp (by simp)) (PA_num_lt_syn h)
    exact Hyp.absurd l (PA_lt_irrefl_syn _)
  · exact PA_lt_irrefl_syn _

@[simp] lemma nm_shift (N : ℕ) : Rew.shift (nm N) = nm N := by
  simp [nm, Semiterm.Operator.const]

theorem Hyp.efq {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {χ : Proposition ℒₒᵣ}
    (h : Hyp T H ⊥) : Hyp T H χ :=
  Hyp.absurd (φ := ⊥) h (by simpa using (Hyp.verum : Hyp T H ⊤))

theorem PA_not_lt_zero_syn (u : SyntacticTerm ℒₒᵣ) : Hyp PAm H (∼“!!u < 0”) := by
  apply Hyp.notI
  refine Hyp.orE (PA_zero_le_syn u) ?_ ?_
  · have l : Hyp PAm (insert “0 = !!u” (insert “!!u < 0” H)) “!!u < !!u” :=
      PA_lt_congr_syn (PA_eq_refl_syn u)
        (Hyp.hyp (φ := “0 = !!u”) (by simp)) (Hyp.hyp (φ := “!!u < 0”) (by simp))
    exact Hyp.absurd l (PA_lt_irrefl_syn _)
  · have l : Hyp PAm (insert “0 < !!u” (insert “!!u < 0” H)) “!!u < !!u” :=
      PA_lt_trans_syn (Hyp.hyp (φ := “!!u < 0”) (by simp)) (Hyp.hyp (φ := “0 < !!u”) (by simp))
    exact Hyp.absurd l (PA_lt_irrefl_syn _)

/-- N < u and u < N+1 is contradictory (the core of discreteness). -/
theorem PA_no_between_syn {u : SyntacticTerm ℒₒᵣ} (N : ℕ) (h1 : Hyp PAm H “!!(nm N) < !!u”)
    (h2 : Hyp PAm H “!!u < !!(nm (N+1))”) : Hyp PAm H ⊥ := by
  refine Hyp.exE (PA_add_eq_of_lt_syn h1) ?_
  simp only [nm_shift, LogicalConnective.HomClass.map_bot]
  -- context: (&0 < shift u + 1 ⋏ N + &0 = shift u), shifted H
  set u' := Rew.shift u
  set G := insert (Rewriting.free (“#0 < !!(Rew.bShift u) + 1” ⋏ “!!(Rew.bShift (nm N)) + #0 = !!(Rew.bShift u)”))
    (H.image Rewriting.shift) with hG
  have hz : Hyp PAm G (Rewriting.free (“#0 < !!(Rew.bShift u) + 1” ⋏ “!!(Rew.bShift (nm N)) + #0 = !!(Rew.bShift u)”)) :=
    Hyp.hyp (by simp [hG])
  simp at hz
  have e : Hyp PAm G “!!(nm N) + &0 = !!u'” := Hyp.andR hz
  have h1' : Hyp PAm G “!!(nm N) < !!u'” := by
    have := Hyp.shift h1; simp at this; exact this.wk (by simp [hG])
  have h2' : Hyp PAm G “!!u' < !!(nm (N+1))” := by
    have := Hyp.shift h2; simp at this; exact this.wk (by simp [hG])
  refine Hyp.orE (PA_zero_le_syn (H := G) &0) ?_ ?_
  · -- z = 0: N = u', contradiction with N < u'
    have e0 : Hyp PAm (insert “0 = &0” G) “!!(nm N) = !!u'” :=
      PA_eq_trans_syn (PA_eq_symm_syn (PA_add_zero_syn _))
        (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) (Hyp.hyp (φ := “0 = &0”) (by simp)))
          (e.wk (by simp)))
    have l : Hyp PAm (insert “0 = &0” G) “!!u' < !!u'” :=
      PA_lt_congr_syn e0 (PA_eq_refl_syn _) (h1'.wk (by simp))
    exact Hyp.absurd l (PA_lt_irrefl_syn _)
  · refine Hyp.orE (PA_one_le_syn (Hyp.hyp (φ := “0 < &0”) (by simp))) ?_ ?_
    · -- z = 1: u' = N+1
      have e1 : Hyp PAm (insert “1 = &0” (insert “0 < &0” G)) “!!(nm (N+1)) = !!u'” :=
        PA_eq_trans_syn (PA_eq_symm_syn (PA_num_succ_syn N))
          (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) (Hyp.hyp (φ := “1 = &0”) (by simp)))
            (e.wk (by intro x; simp; tauto)))
      have l : Hyp PAm (insert “1 = &0” (insert “0 < &0” G)) “!!u' < !!u'” :=
        PA_lt_congr_syn (PA_eq_refl_syn _) e1 (h2'.wk (by intro x; simp; tauto))
      exact Hyp.absurd l (PA_lt_irrefl_syn _)
    · -- 1 < z: N+1 < N+z = u'
      have l1 : Hyp PAm (insert “1 < &0” (insert “0 < &0” G)) “1 + !!(nm N) < &0 + !!(nm N)” :=
        PA_add_lt_add_syn _ (Hyp.hyp (φ := “1 < &0”) (by simp))
      have l2 : Hyp PAm (insert “1 < &0” (insert “0 < &0” G)) “!!(nm (N+1)) < !!u'” :=
        PA_lt_congr_syn (PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_num_succ_syn N))
          (PA_eq_trans_syn (PA_add_comm_syn _ _) (e.wk (by intro x; simp; tauto))) l1
      have l : Hyp PAm (insert “1 < &0” (insert “0 < &0” G)) “!!u' < !!u'” :=
        PA_lt_trans_syn (h2'.wk (by intro x; simp; tauto)) l2
      exact Hyp.absurd l (PA_lt_irrefl_syn _)

/-- discreteness: u < N+1 → u < N ∨ u = N. -/
theorem PA_lt_succ_syn {u : SyntacticTerm ℒₒᵣ} (N : ℕ) (h : Hyp PAm H “!!u < !!(nm (N+1))”) :
    Hyp PAm H (“!!u < !!(nm N)” ⋎ “!!u = !!(nm N)”) := by
  refine Hyp.orE (PA_lt_tri_syn u (nm N)) (Hyp.orIL (Hyp.hyp (φ := “!!u < !!(nm N)”) (by simp))) ?_
  refine Hyp.orE (Hyp.hyp (φ := “!!u = !!(nm N)” ⋎ “!!(nm N) < !!u”) (by simp))
    (Hyp.orIR (Hyp.hyp (φ := “!!u = !!(nm N)”) (by simp))) ?_
  exact Hyp.efq (PA_no_between_syn N (Hyp.hyp (by simp)) (h.wk (by intro x; simp; tauto)))

/-- case split on a numeral bound: u < N gives one case u = i for each i < N. -/
theorem PA_lt_num_cases_syn {u : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} :
    ∀ (N : ℕ) {H : Finset (Proposition ℒₒᵣ)}, Hyp PAm H “!!u < !!(nm N)” →
      (∀ i < N, Hyp PAm (insert “!!u = !!(nm i)” H) χ) → Hyp PAm H χ := by
  intro N
  induction N with
  | zero => intro H h _; exact Hyp.absurd (by simpa [nm_zero] using h) (PA_not_lt_zero_syn (H := H) u)
  | succ N ih =>
    intro H h k
    refine Hyp.orE (PA_lt_succ_syn N h) ?_ (k N (by omega))
    exact ih (Hyp.hyp (by simp)) (fun i hi => (k i (by omega)).wk (by intro x; simp; tauto))

/-- closed-term evaluation: every term with numerals for its bound variables is PA⁻-provably
  equal to the numeral of its value in ℕ. -/
theorem PA_term_eval_syn {n : ℕ} (t : Semiterm ℒₒᵣ Empty n) (v : Fin n → ℕ) :
    Hyp PAm H “!!(Rew.embSubsts (fun i => nm (v i)) t) = !!(nm (t.valb (M := ℕ) v))” := by
  induction t with
  | bvar i => simp; exact PA_eq_refl_syn _
  | fvar x => exact x.elim
  | func f w ih =>
    cases f with
    | zero =>
      have : (Rew.embSubsts (fun i => nm (v i)) (Semiterm.func Language.ORing.Func.zero w) : SyntacticTerm ℒₒᵣ) = nm 0 := by
        simp [Rew.func, nm, Semiterm.Operator.numeral, Semiterm.Operator.const, Semiterm.Operator.operator,
          Semiterm.Operator.Zero.term_eq, Semiterm.Operator.One.term_eq]
        exact ⟨rfl, funext fun x => x.elim0⟩
      rw [this]; exact PA_eq_refl_syn _
    | one =>
      have : (Rew.embSubsts (fun i => nm (v i)) (Semiterm.func Language.ORing.Func.one w) : SyntacticTerm ℒₒᵣ) = nm 1 := by
        simp [Rew.func, nm, Semiterm.Operator.numeral, Semiterm.Operator.const, Semiterm.Operator.operator,
          Semiterm.Operator.Zero.term_eq, Semiterm.Operator.One.term_eq]
        exact ⟨rfl, funext fun x => x.elim0⟩
      rw [this]; exact PA_eq_refl_syn _
    | add =>
      have e : (Rew.embSubsts (fun i => nm (v i)) (Semiterm.func Language.ORing.Func.add w) : SyntacticTerm ℒₒᵣ) =
          ‘!!(Rew.embSubsts (fun i => nm (v i)) (w 0)) + !!(Rew.embSubsts (fun i => nm (v i)) (w 1))’ := by
        simp [Rew.func]; congr 1; funext x; fin_cases x <;> rfl
      have hv : (Semiterm.func Language.ORing.Func.add w).valb (M := ℕ) v = (w 0).valb (M := ℕ) v + (w 1).valb (M := ℕ) v := rfl
      rw [e, hv]
      exact PA_eq_trans_syn (PA_add_congr_syn (ih 0) (ih 1)) (PA_num_add_syn _ _)
    | mul =>
      have e : (Rew.embSubsts (fun i => nm (v i)) (Semiterm.func Language.ORing.Func.mul w) : SyntacticTerm ℒₒᵣ) =
          ‘!!(Rew.embSubsts (fun i => nm (v i)) (w 0)) * !!(Rew.embSubsts (fun i => nm (v i)) (w 1))’ := by
        simp [Rew.func]; congr 1; funext x; fin_cases x <;> rfl
      have hv : (Semiterm.func Language.ORing.Func.mul w).valb (M := ℕ) v = (w 0).valb (M := ℕ) v * (w 1).valb (M := ℕ) v := rfl
      rw [e, hv]
      exact PA_eq_trans_syn (PA_mul_congr_syn (ih 0) (ih 1)) (PA_num_mul_syn _ _)

end Num

/-! ### syntactic Σ₁-completeness (∃-literal fragment: literals, ⋏, ⋎, ∃) -/
section Sigma

variable {H : Finset (Proposition ℒₒᵣ)}

/-- Σ₁ formulas built from literals (=, ≠, <, ≮), ⊤, ⊥ by ⋏, ⋎ and unbounded ∃. -/
inductive SigLit : {n : ℕ} → ArithmeticSemisentence n → Prop
  | verum {n} : SigLit (⊤ : ArithmeticSemisentence n)
  | falsum {n} : SigLit (⊥ : ArithmeticSemisentence n)
  | rel {n} {k} (r : Language.ORing.Rel k) (w : Fin k → Semiterm ℒₒᵣ Empty n) : SigLit (Semiformula.rel r w)
  | nrel {n} {k} (r : Language.ORing.Rel k) (w : Fin k → Semiterm ℒₒᵣ Empty n) : SigLit (Semiformula.nrel r w)
  | and {n} {φ ψ : ArithmeticSemisentence n} : SigLit φ → SigLit ψ → SigLit (φ ⋏ ψ)
  | or {n} {φ ψ : ArithmeticSemisentence n} : SigLit φ → SigLit ψ → SigLit (φ ⋎ ψ)
  | exs {n} {φ : ArithmeticSemisentence (n + 1)} : SigLit φ → SigLit (∃¹ φ)
  | ball {n} (t : Semiterm ℒₒᵣ Empty n) {φ : ArithmeticSemisentence (n + 1)} : SigLit φ →
      SigLit (Semiformula.ballLT t φ)

/-- numeral substitution for the bound variables. -/
abbrev nmSubst {n : ℕ} (v : Fin n → ℕ) : Rew ℒₒᵣ Empty n ℕ 0 := Rew.embSubsts (fun i => nm (v i))

lemma rew_eq_form {n} (ω : Rew ℒₒᵣ Empty n ℕ 0) (w : Fin 2 → Semiterm ℒₒᵣ Empty n) :
    (ω ▹ Semiformula.rel Language.ORing.Rel.eq w : Proposition ℒₒᵣ) = “!!(ω (w 0)) = !!(ω (w 1))” := by
  simp [Semiformula.Operator.operator, Semiformula.Operator.Eq.sentence_eq]
  exact ⟨rfl, funext fun x => by fin_cases x <;> rfl⟩

lemma rew_lt_form {n} (ω : Rew ℒₒᵣ Empty n ℕ 0) (w : Fin 2 → Semiterm ℒₒᵣ Empty n) :
    (ω ▹ Semiformula.rel Language.ORing.Rel.lt w : Proposition ℒₒᵣ) = “!!(ω (w 0)) < !!(ω (w 1))” := by
  simp [Semiformula.Operator.operator, Semiformula.Operator.LT.sentence_eq]
  exact ⟨rfl, funext fun x => by fin_cases x <;> rfl⟩

lemma rew_neq_form {n} (ω : Rew ℒₒᵣ Empty n ℕ 0) (w : Fin 2 → Semiterm ℒₒᵣ Empty n) :
    (ω ▹ Semiformula.nrel Language.ORing.Rel.eq w : Proposition ℒₒᵣ) = ∼“!!(ω (w 0)) = !!(ω (w 1))” := by
  rw [← rew_eq_form]; rfl

lemma rew_nlt_form {n} (ω : Rew ℒₒᵣ Empty n ℕ 0) (w : Fin 2 → Semiterm ℒₒᵣ Empty n) :
    (ω ▹ Semiformula.nrel Language.ORing.Rel.lt w : Proposition ℒₒᵣ) = ∼“!!(ω (w 0)) < !!(ω (w 1))” := by
  rw [← rew_lt_form]; rfl

lemma nmSubst_q_subst {n} (v : Fin n → ℕ) (x : ℕ) (φ : ArithmeticSemisentence (n + 1)) :
    ((nmSubst v).q ▹ φ : Semiformula ℒₒᵣ ℕ 1)/[nm x] = nmSubst (x :> v) ▹ φ := by
  have hc : (Rew.subst ![nm x]).comp (nmSubst v).q = nmSubst (x :> v) := by
    refine Rew.ext _ _ (fun i => ?_) (fun i => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => simp [Rew.comp_app, Rew.q_bvar_succ]
    · exact i.elim
  unfold Rewriting.subst
  rw [← TransitiveRewriting.comp_app, hc]

/-- term evaluation under a provably-numeral assignment τ. -/
theorem PA_term_eval_ctx {n : ℕ} (t : Semiterm ℒₒᵣ Empty n) (v : Fin n → ℕ)
    (τ : Fin n → SyntacticTerm ℒₒᵣ) (hτ : ∀ i, Hyp PAm H “!!(τ i) = !!(nm (v i))”) :
    Hyp PAm H “!!(Rew.embSubsts τ t) = !!(nm (t.valb (M := ℕ) v))” := by
  induction t with
  | bvar i => simpa using hτ i
  | fvar x => exact x.elim
  | func f w ih =>
    cases f with
    | zero =>
      have : (Rew.embSubsts τ (Semiterm.func Language.ORing.Func.zero w) : SyntacticTerm ℒₒᵣ) = nm 0 := by
        simp [Rew.func, nm, Semiterm.Operator.numeral, Semiterm.Operator.const, Semiterm.Operator.operator,
          Semiterm.Operator.Zero.term_eq, Semiterm.Operator.One.term_eq]
        exact ⟨rfl, funext fun x => x.elim0⟩
      rw [this]; exact PA_eq_refl_syn _
    | one =>
      have : (Rew.embSubsts τ (Semiterm.func Language.ORing.Func.one w) : SyntacticTerm ℒₒᵣ) = nm 1 := by
        simp [Rew.func, nm, Semiterm.Operator.numeral, Semiterm.Operator.const, Semiterm.Operator.operator,
          Semiterm.Operator.Zero.term_eq, Semiterm.Operator.One.term_eq]
        exact ⟨rfl, funext fun x => x.elim0⟩
      rw [this]; exact PA_eq_refl_syn _
    | add =>
      have e : (Rew.embSubsts τ (Semiterm.func Language.ORing.Func.add w) : SyntacticTerm ℒₒᵣ) =
          ‘!!(Rew.embSubsts τ (w 0)) + !!(Rew.embSubsts τ (w 1))’ := by
        simp [Rew.func]; congr 1; funext x; fin_cases x <;> rfl
      have hv : (Semiterm.func Language.ORing.Func.add w).valb (M := ℕ) v =
          (w 0).valb (M := ℕ) v + (w 1).valb (M := ℕ) v := rfl
      rw [e, hv]
      exact PA_eq_trans_syn (PA_add_congr_syn (ih 0) (ih 1)) (PA_num_add_syn _ _)
    | mul =>
      have e : (Rew.embSubsts τ (Semiterm.func Language.ORing.Func.mul w) : SyntacticTerm ℒₒᵣ) =
          ‘!!(Rew.embSubsts τ (w 0)) * !!(Rew.embSubsts τ (w 1))’ := by
        simp [Rew.func]; congr 1; funext x; fin_cases x <;> rfl
      have hv : (Semiterm.func Language.ORing.Func.mul w).valb (M := ℕ) v =
          (w 0).valb (M := ℕ) v * (w 1).valb (M := ℕ) v := rfl
      rw [e, hv]
      exact PA_eq_trans_syn (PA_mul_congr_syn (ih 0) (ih 1)) (PA_num_mul_syn _ _)

lemma embSubsts_q_subst {n} (τ : Fin n → SyntacticTerm ℒₒᵣ) (s : SyntacticTerm ℒₒᵣ)
    (φ : ArithmeticSemisentence (n + 1)) :
    ((Rew.embSubsts τ).q ▹ φ : Semiformula ℒₒᵣ ℕ 1)/[s] = Rew.embSubsts (s :> τ) ▹ φ := by
  have hc : (Rew.subst ![s]).comp (Rew.embSubsts τ).q = Rew.embSubsts (s :> τ) := by
    refine Rew.ext _ _ (fun i => ?_) (fun i => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => simp [Rew.comp_app, Rew.q_bvar_succ]
    · exact i.elim
  unfold Rewriting.subst
  rw [← TransitiveRewriting.comp_app, hc]

lemma embSubsts_q_free {n} (τ : Fin n → SyntacticTerm ℒₒᵣ) (φ : ArithmeticSemisentence (n + 1)) :
    Rewriting.free ((Rew.embSubsts τ).q ▹ φ : Semiformula ℒₒᵣ ℕ 1) =
      Rew.embSubsts (&0 :> fun i => Rew.shift (τ i)) ▹ φ := by
  have hc : Rew.free.comp (Rew.embSubsts τ).q = Rew.embSubsts (&0 :> fun i => Rew.shift (τ i)) := by
    refine Rew.ext _ _ (fun i => ?_) (fun i => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => simp [Rew.comp_app, Rew.q_bvar_succ]
    · exact i.elim
  unfold Rewriting.free
  rw [← TransitiveRewriting.comp_app, hc]

lemma embSubsts_bShift {n} (τ : Fin n → SyntacticTerm ℒₒᵣ) (s : SyntacticTerm ℒₒᵣ)
    (t : Semiterm ℒₒᵣ Empty n) : Rew.embSubsts (s :> τ) (Rew.bShift t) = Rew.embSubsts τ t := by
  have hc : (Rew.embSubsts (s :> τ)).comp Rew.bShift = Rew.embSubsts τ := by
    refine Rew.ext _ _ (fun i => ?_) (fun i => ?_)
    · simp [Rew.comp_app]
    · exact i.elim
  rw [← Rew.comp_app, hc]

/-- **syntactic Σ₁-completeness** (literals, ⋏, ⋎, ∃, bounded ∀), with a provably-numeral
  assignment τ for the bound variables. -/
theorem PA_sigma1_complete_ctx : ∀ {n : ℕ} {φ : ArithmeticSemisentence n}, SigLit φ →
    ∀ (v : Fin n → ℕ) (H : Finset (Proposition ℒₒᵣ)) (τ : Fin n → SyntacticTerm ℒₒᵣ),
      (∀ i, Hyp PAm H “!!(τ i) = !!(nm (v i))”) → φ.Evalb (M := ℕ) v → Hyp PAm H (Rew.embSubsts τ ▹ φ) := by
  intro n φ hφ
  induction hφ with
  | verum => intro v H τ _ _; simpa using (Hyp.verum : Hyp PAm H ⊤)
  | falsum => intro v H τ _ h; simp at h
  | rel r w =>
    intro v H τ hτ h
    cases r with
    | eq =>
      have hv : (w 0).valb (M := ℕ) v = (w 1).valb (M := ℕ) v := h
      rw [rew_eq_form]
      have e0 := PA_term_eval_ctx (w 0) v τ hτ
      have e1 := PA_term_eval_ctx (w 1) v τ hτ
      rw [hv] at e0
      exact PA_eq_trans_syn e0 (PA_eq_symm_syn e1)
    | lt =>
      have hv : (w 0).valb (M := ℕ) v < (w 1).valb (M := ℕ) v := h
      rw [rew_lt_form]
      exact PA_lt_congr_syn (PA_eq_symm_syn (PA_term_eval_ctx (w 0) v τ hτ))
        (PA_eq_symm_syn (PA_term_eval_ctx (w 1) v τ hτ)) (PA_num_lt_syn hv)
  | nrel r w =>
    intro v H τ hτ h
    cases r with
    | eq =>
      have hv : (w 0).valb (M := ℕ) v ≠ (w 1).valb (M := ℕ) v := h
      rw [rew_neq_form]
      apply Hyp.notI
      have hτ' : ∀ i, Hyp PAm (insert “!!(Rew.embSubsts τ (w 0)) = !!(Rew.embSubsts τ (w 1))” H)
          “!!(τ i) = !!(nm (v i))” := fun i => (hτ i).wk (by simp)
      have e : Hyp PAm (insert “!!(Rew.embSubsts τ (w 0)) = !!(Rew.embSubsts τ (w 1))” H)
          “!!(nm ((w 0).valb (M := ℕ) v)) = !!(nm ((w 1).valb (M := ℕ) v))” :=
        PA_eq_trans_syn (PA_eq_symm_syn (PA_term_eval_ctx (w 0) v τ hτ'))
          (PA_eq_trans_syn (Hyp.hyp (by simp)) (PA_term_eval_ctx (w 1) v τ hτ'))
      exact Hyp.absurd e (PA_num_ne_syn hv)
    | lt =>
      have hv : ¬ (w 0).valb (M := ℕ) v < (w 1).valb (M := ℕ) v := h
      rw [rew_nlt_form]
      apply Hyp.notI
      have hτ' : ∀ i, Hyp PAm (insert “!!(Rew.embSubsts τ (w 0)) < !!(Rew.embSubsts τ (w 1))” H)
          “!!(τ i) = !!(nm (v i))” := fun i => (hτ i).wk (by simp)
      have e : Hyp PAm (insert “!!(Rew.embSubsts τ (w 0)) < !!(Rew.embSubsts τ (w 1))” H)
          “!!(nm ((w 0).valb (M := ℕ) v)) < !!(nm ((w 1).valb (M := ℕ) v))” :=
        PA_lt_congr_syn (PA_term_eval_ctx (w 0) v τ hτ') (PA_term_eval_ctx (w 1) v τ hτ') (Hyp.hyp (by simp))
      exact Hyp.absurd e (PA_num_nlt_syn hv)
  | and _ _ ih1 ih2 =>
    intro v H τ hτ h
    simp at h
    simpa using Hyp.andI (ih1 v H τ hτ h.1) (ih2 v H τ hτ h.2)
  | or _ _ ih1 ih2 =>
    intro v H τ hτ h
    simp at h
    rcases h with h | h
    · simpa using Hyp.orIL (ψ := Rew.embSubsts τ ▹ _) (ih1 v H τ hτ h)
    · simpa using Hyp.orIR (φ := Rew.embSubsts τ ▹ _) (ih2 v H τ hτ h)
  | @exs n φ _ ih =>
    intro v H τ hτ h
    simp only [Semiformula.eval_ex] at h
    obtain ⟨x, hx⟩ := h
    have := ih (x :> v) H (nm x :> τ) (fun i => by
      cases i using Fin.cases with
      | zero => simpa using PA_eq_refl_syn (H := H) (nm x)
      | succ i => simpa using hτ i) hx
    rw [← embSubsts_q_subst] at this
    simpa using Hyp.exI (nm x) this
  | @ball n t φ _ ih =>
    intro v H τ hτ h
    have h' : ∀ x < t.valb (M := ℕ) v, φ.Evalb (M := ℕ) (x :> v) := by
      simpa [Semiformula.ballLT] using h
    set N := t.valb (M := ℕ) v
    set τ' : Fin (n+1) → SyntacticTerm ℒₒᵣ := &0 :> fun i => Rew.shift (τ i) with hτ'
    have hsh : ∀ i, Hyp PAm (H.image Rewriting.shift) “!!(Rew.shift (τ i)) = !!(nm (v i))” := fun i => by
      simpa using (hτ i).shift
    -- the body after ∀-introduction
    have body : Hyp PAm (H.image Rewriting.shift)
        (“&0 < !!(Rew.embSubsts (fun i => Rew.shift (τ i)) t)” 🡒 Rew.embSubsts τ' ▹ φ) := by
      apply Hyp.impI
      set G := insert “&0 < !!(Rew.embSubsts (fun i => Rew.shift (τ i)) t)” (H.image Rewriting.shift)
      have hb : Hyp PAm G “&0 < !!(nm N)” :=
        PA_lt_congr_syn (PA_eq_refl_syn _)
          (PA_term_eval_ctx t v _ fun i => (hsh i).wk (by simp [G])) (Hyp.hyp (by simp [G]))
      refine PA_lt_num_cases_syn N hb fun i hi => ?_
      refine ih (i :> v) _ τ' (fun j => ?_) (h' i hi)
      cases j using Fin.cases with
      | zero => simpa [hτ'] using Hyp.hyp (T := PAm) (H := insert “&0 = !!(nm i)” G) (φ := “&0 = !!(nm i)”) (by simp)
      | succ j => simpa [hτ'] using (hsh j).wk (by intro x; simp [G]; tauto)
    have e : (Rew.embSubsts τ ▹ Semiformula.ballLT t φ : Proposition ℒₒᵣ) =
        ∀¹ ((Rew.embSubsts τ).q ▹ (Semiformula.Operator.LT.lt.operator ![#0, Rew.bShift t] 🡒 φ)) := by
      simp [Semiformula.ballLT]; rfl
    rw [e]
    apply Hyp.allI
    have e2 : Rewriting.free ((Rew.embSubsts τ).q ▹ (Semiformula.Operator.LT.lt.operator ![#0, Rew.bShift t] 🡒 φ) :
        Semiformula ℒₒᵣ ℕ 1) =
        (“&0 < !!(Rew.embSubsts (fun i => Rew.shift (τ i)) t)” 🡒 Rew.embSubsts τ' ▹ φ) := by
      rw [embSubsts_q_free]
      simp [Semiformula.imp_eq, Semiformula.Operator.operator, Semiformula.Operator.LT.sentence_eq, hτ']
      funext x; fin_cases x <;> simp [embSubsts_bShift]
    rw [e2]; exact body

/-- numeral-substitution form (any context). -/
theorem PA_sigma1_complete_syn {n : ℕ} {φ : ArithmeticSemisentence n} (hφ : SigLit φ)
    (v : Fin n → ℕ) (h : φ.Evalb (M := ℕ) v) : Hyp PAm H (nmSubst v ▹ φ) :=
  PA_sigma1_complete_ctx hφ v H _ (fun _ => PA_eq_refl_syn _) h

/-- sentence form, as a Foundation `PA⁻ ⊢` (via `Proof2.toProof`). -/
theorem PA_sigma1_complete_sentence {σ : ArithmeticSentence} (hσ : SigLit σ)
    (h : σ.Evalb (M := ℕ) ![]) : 𝗣𝗔⁻ ⊢ σ := by
  have := PA_sigma1_complete_syn (H := ∅) hσ ![] h
  have he : nmSubst ![] = (Rew.emb : Rew ℒₒᵣ Empty 0 ℕ 0) :=
    Rew.ext _ _ (fun i => i.elim0) (fun i => i.elim)
  rw [he] at this
  exact Thm.provable (Thm.ofHyp this)

end Sigma

end PCNPStep2
