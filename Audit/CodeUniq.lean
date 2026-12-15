import Audit.Sigma1Syn

/-! # (c): syntactic single-valuedness of Foundation's `code c` graphs, by structural induction on
`Nat.ArithPart₁.Code`, inside 𝗣𝗔⁻ (LK2 derivations only; no soundness, completeness or models;
Foundation's model-level `code_uniq` is not used). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁

namespace PCNPStep2.CU

section Bind
variable {X : Type*} {n : ℕ}

lemma bind_comp_bind {Y : Type*} (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : X → SyntacticTerm ℒₒᵣ)
    (f : Y → Semiterm ℒₒᵣ X n) :
    (Rew.bind w τ).comp (Rew.bind ![] f) = Rew.bind ![] (fun y => Rew.bind w τ (f y)) := by
  refine Rew.ext _ _ (fun i => i.elim0) (fun y => ?_)
  simp [Rew.comp_app]

lemma app_bind_bind {Y : Type*} (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : X → SyntacticTerm ℒₒᵣ)
    (f : Y → Semiterm ℒₒᵣ X n) (φ : Semiformula ℒₒᵣ Y 0) :
    (Rew.bind w τ ▹ (Rew.bind ![] f ▹ φ) : Proposition ℒₒᵣ) =
      Rew.bind ![] (fun y => Rew.bind w τ (f y)) ▹ φ := by
  rw [← TransitiveRewriting.comp_app, bind_comp_bind]

lemma free_q_bind (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : X → SyntacticTerm ℒₒᵣ)
    (φ : Semiformula ℒₒᵣ X (n + 1)) :
    Rewriting.free ((Rew.bind w τ).q ▹ φ : Semiformula ℒₒᵣ ℕ 1) =
      Rew.bind (&0 :> fun i => Rew.shift (w i)) (fun x => Rew.shift (τ x)) ▹ φ := by
  have hc : Rew.free.comp (Rew.bind w τ).q =
      Rew.bind (&0 :> fun i => Rew.shift (w i)) (fun x => Rew.shift (τ x)) := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => simp [Rew.comp_app, Rew.q_bvar_succ]
    · simp [Rew.comp_app]
  unfold Rewriting.free
  rw [← TransitiveRewriting.comp_app, hc]

lemma subst_q_bind (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : X → SyntacticTerm ℒₒᵣ)
    (t : SyntacticTerm ℒₒᵣ) (φ : Semiformula ℒₒᵣ X (n + 1)) :
    ((Rew.bind w τ).q ▹ φ : Semiformula ℒₒᵣ ℕ 1)/[t] = Rew.bind (t :> w) τ ▹ φ := by
  have hc : (Rew.subst ![t]).comp (Rew.bind w τ).q = Rew.bind (t :> w) τ := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => simp [Rew.comp_app, Rew.q_bvar_succ]
    · simp [Rew.comp_app]
  unfold Rewriting.subst
  rw [← TransitiveRewriting.comp_app, hc]

lemma shift_bind (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : X → SyntacticTerm ℒₒᵣ)
    (φ : Semiformula ℒₒᵣ X n) :
    Rewriting.shift (Rew.bind w τ ▹ φ : Proposition ℒₒᵣ) =
      Rew.bind (fun i => Rew.shift (w i)) (fun x => Rew.shift (τ x)) ▹ φ := by
  have hc : Rew.shift.comp (Rew.bind w τ) =
      Rew.bind (fun i => Rew.shift (w i)) (fun x => Rew.shift (τ x)) := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_) <;> simp [Rew.comp_app]
  unfold Rewriting.shift
  rw [← TransitiveRewriting.comp_app, hc]

/-- iterated shift on terms. -/
def shN (j : ℕ) (t : SyntacticTerm ℒₒᵣ) : SyntacticTerm ℒₒᵣ := (Rew.shift)^[j] t

lemma shiftN_bind (j : ℕ) (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : X → SyntacticTerm ℒₒᵣ)
    (φ : Semiformula ℒₒᵣ X n) :
    (Rewriting.shift)^[j] (Rew.bind w τ ▹ φ : Proposition ℒₒᵣ) =
      Rew.bind (fun i => shN j (w i)) (fun x => shN j (τ x)) ▹ φ := by
  induction j generalizing w τ with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, shift_bind, ih]
    simp only [shN, Function.iterate_succ_apply]

end Bind

section Elim
variable {T : ArithmeticTheory}

theorem _root_.PCNPStep2.Hyp.shiftN {H : Finset (Proposition ℒₒᵣ)} {φ : Proposition ℒₒᵣ} (j : ℕ) (h : Hyp T H φ) :
    Hyp T (H.image (Rewriting.shift)^[j]) ((Rewriting.shift)^[j] φ) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := ih.shift
    rw [Finset.image_image] at this
    simpa only [Function.iterate_succ', Function.comp_apply] using this

/-- **n-ary ∃-elimination** for an existential closure under a free-variable substitution. -/
theorem hyp_exsClosure_elim {X : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₒᵣ X n) (τ : X → SyntacticTerm ℒₒᵣ)
    (H : Finset (Proposition ℒₒᵣ)) (χ : Proposition ℒₒᵣ),
    Hyp T H (Rew.bind ![] τ ▹ (∃¹* φ : Semiformula ℒₒᵣ X 0)) →
    (∀ (j : ℕ) (w : Fin n → SyntacticTerm ℒₒᵣ),
      Hyp T (insert (Rew.bind w (fun x => shN j (τ x)) ▹ φ) (H.image (Rewriting.shift)^[j]))
        ((Rewriting.shift)^[j] χ)) →
    Hyp T H χ
  | 0, φ, τ, H, χ, h, K => by
    have k0 := K 0 ![]
    simp only [Function.iterate_zero, Finset.image_id] at k0
    have e : (fun x => shN 0 (τ x)) = τ := rfl
    rw [e] at k0
    exact Hyp.mp (Hyp.impI k0) (by simpa using h)
  | n + 1, φ, τ, H, χ, h, K => by
    refine hyp_exsClosure_elim (∃¹ φ) τ H χ h ?_
    intro j w
    rw [Rewriting.app_exs]
    refine Hyp.exE (φ := (Rew.bind w fun x => shN j (τ x)).q ▹ φ) (Hyp.hyp (Finset.mem_insert_self _ _)) ?_
    rw [free_q_bind]
    have k1 := K (j + 1) (&0 :> fun i => Rew.shift (w i))
    have e1 : (fun x => shN (j + 1) (τ x)) = (fun x => Rew.shift (shN j (τ x))) := by
      funext x; simp only [shN, Function.iterate_succ_apply']
    rw [e1] at k1
    rw [← Function.iterate_succ_apply' (f := Rewriting.shift)]
    refine k1.wk ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image] at hx ⊢
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨(Rewriting.shift)^[j] a, Or.inr ⟨a, ha, rfl⟩, ?_⟩
      exact (Function.iterate_succ_apply' _ _ _).symm

lemma shiftN_eqf (j : ℕ) (t u : SyntacticTerm ℒₒᵣ) :
    (Rewriting.shift)^[j] (“!!t = !!u” : Proposition ℒₒᵣ) = “!!(shN j t) = !!(shN j u)” := by
  induction j generalizing t u with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, show Rewriting.shift (“!!t = !!u” : Proposition ℒₒᵣ) =
      “!!(Rew.shift t) = !!(Rew.shift u)” by simp, ih]
    simp only [shN, Function.iterate_succ_apply]

theorem _root_.PCNPStep2.Hyp.conj {H : Finset (Proposition ℒₒᵣ)} : ∀ {n : ℕ} (ψ : Fin n → Proposition ℒₒᵣ),
    Hyp T H (Matrix.conj ψ) → ∀ i, Hyp T H (ψ i)
  | 0, ψ, _, i => i.elim0
  | n + 1, ψ, h, i => by
    change Hyp T H (ψ 0 ⋏ Matrix.conj (Matrix.vecTail ψ)) at h
    cases i using Fin.cases with
    | zero => exact Hyp.andL h
    | succ i => exact Hyp.conj (Matrix.vecTail ψ) (Hyp.andR h) i

end Elim

section Uniq

abbrev PAm := PCNPStep2.PAm

/-- congruent single-valuedness of the graph `codeAux c` (output variable 0). -/
def UniqC {k : ℕ} (c : Code k) : Prop :=
  ∀ (H : Finset (Proposition ℒₒᵣ)) (τ1 τ2 : Fin (k + 1) → SyntacticTerm ℒₒᵣ),
    (∀ j : Fin k, Hyp PAm H “!!(τ1 j.succ) = !!(τ2 j.succ)”) →
    Hyp PAm H (Rew.bind ![] τ1 ▹ codeAux c) → Hyp PAm H (Rew.bind ![] τ2 ▹ codeAux c) →
    Hyp PAm H “!!(τ1 0) = !!(τ2 0)”

theorem uniq_zero (k) : UniqC (Code.zero k) := by
  intro H τ1 τ2 he h1 h2
  simp [codeAux] at h1 h2
  exact PA_eq_trans_syn h1 (PA_eq_symm_syn h2)

theorem uniq_one (k) : UniqC (Code.one k) := by
  intro H τ1 τ2 he h1 h2
  simp [codeAux] at h1 h2
  exact PA_eq_trans_syn h1 (PA_eq_symm_syn h2)

theorem uniq_add {k} (i j : Fin k) : UniqC (Code.add i j) := by
  intro H τ1 τ2 he h1 h2
  simp [codeAux] at h1 h2
  exact PA_eq_trans_syn h1 (PA_eq_trans_syn (PA_add_congr_syn (he i) (he j)) (PA_eq_symm_syn h2))

theorem uniq_mul {k} (i j : Fin k) : UniqC (Code.mul i j) := by
  intro H τ1 τ2 he h1 h2
  simp [codeAux] at h1 h2
  exact PA_eq_trans_syn h1 (PA_eq_trans_syn (PA_mul_congr_syn (he i) (he j)) (PA_eq_symm_syn h2))

theorem uniq_proj {k} (i : Fin k) : UniqC (Code.proj i) := by
  intro H τ1 τ2 he h1 h2
  simp [codeAux] at h1 h2
  exact PA_eq_trans_syn h1 (PA_eq_trans_syn (he i) (PA_eq_symm_syn h2))

/-- the two-branch (`=`/`<`-test) pattern. -/
theorem two_branch {H : Finset (Proposition ℒₒᵣ)} {a1 a2 : Proposition ℒₒᵣ} {y1 y2 o z : SyntacticTerm ℒₒᵣ}
    (f12 : ∀ H', H ⊆ H' → Hyp PAm H' a1 → Hyp PAm H' a2)
    (f21 : ∀ H', H ⊆ H' → Hyp PAm H' a2 → Hyp PAm H' a1)
    (h1 : Hyp PAm H ((a1 ⋏ “!!y1 = !!o”) ⋎ (∼a1 ⋏ “!!y1 = !!z”)))
    (h2 : Hyp PAm H ((a2 ⋏ “!!y2 = !!o”) ⋎ (∼a2 ⋏ “!!y2 = !!z”))) : Hyp PAm H “!!y1 = !!y2” := by
  set A1 := a1 ⋏ “!!y1 = !!o”; set B1 := ∼a1 ⋏ “!!y1 = !!z”
  set A2 := a2 ⋏ “!!y2 = !!o”; set B2 := ∼a2 ⋏ “!!y2 = !!z”
  refine Hyp.orE h1 ?_ ?_
  · refine Hyp.orE (h2.wk (Finset.subset_insert _ _)) ?_ ?_
    · exact PA_eq_trans_syn (Hyp.andR (Hyp.hyp (φ := A1) (by simp)))
        (PA_eq_symm_syn (Hyp.andR (Hyp.hyp (φ := A2) (by simp))))
    · exact Hyp.absurd (f12 _ (by intro x; simp; tauto) (Hyp.andL (Hyp.hyp (φ := A1) (by simp))))
        (Hyp.andL (Hyp.hyp (φ := B2) (by simp)))
  · refine Hyp.orE (h2.wk (Finset.subset_insert _ _)) ?_ ?_
    · exact Hyp.absurd (f21 _ (by intro x; simp; tauto) (Hyp.andL (Hyp.hyp (φ := A2) (by simp))))
        (Hyp.andL (Hyp.hyp (φ := B1) (by simp)))
    · exact PA_eq_trans_syn (Hyp.andR (Hyp.hyp (φ := B1) (by simp)))
        (PA_eq_symm_syn (Hyp.andR (Hyp.hyp (φ := B2) (by simp))))

theorem uniq_equal {k} (i j : Fin k) : UniqC (Code.equal i j) := by
  intro H τ1 τ2 he h1 h2
  simp [codeAux] at h1 h2
  refine two_branch (fun H' hs a => ?_) (fun H' hs a => ?_) h1 h2
  · exact PA_eq_trans_syn (PA_eq_symm_syn ((he i).wk hs)) (PA_eq_trans_syn a ((he j).wk hs))
  · exact PA_eq_trans_syn ((he i).wk hs) (PA_eq_trans_syn a (PA_eq_symm_syn ((he j).wk hs)))

theorem uniq_lt {k} (i j : Fin k) : UniqC (Code.lt i j) := by
  intro H τ1 τ2 he h1 h2
  simp [codeAux] at h1 h2
  refine two_branch (fun H' hs a => ?_) (fun H' hs a => ?_) h1 h2
  · exact PA_lt_congr_syn ((he i).wk hs) ((he j).wk hs) a
  · exact PA_lt_congr_syn (PA_eq_symm_syn ((he i).wk hs)) (PA_eq_symm_syn ((he j).wk hs)) a

lemma comp_A {n m : ℕ} (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : Fin (m + 1) → SyntacticTerm ℒₒᵣ) (c : Code n) :
    (Rew.bind w τ ▹ (Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (n + 1)) ![] (&0 :> (#·)) ▹ codeAux c) : Proposition ℒₒᵣ) =
      Rew.bind ![] (τ 0 :> w) ▹ codeAux c := by
  rw [app_bind_bind]
  have e : (fun y => Rew.bind w τ ((&0 :> fun x => #x : Fin (n+1) → Semiterm ℒₒᵣ (Fin (m+1)) n) y)) = (τ 0 :> w) :=
    funext fun y => by cases y using Fin.cases <;> simp
  rw [e]

lemma comp_B {n m : ℕ} (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : Fin (m + 1) → SyntacticTerm ℒₒᵣ) (d : Code m)
    (i : Fin n) :
    (Rew.bind w τ ▹ (Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (m + 1)) ![] (#i :> (&·.succ)) ▹ codeAux d) :
      Proposition ℒₒᵣ) = Rew.bind ![] (w i :> fun x => τ x.succ) ▹ codeAux d := by
  rw [app_bind_bind]
  have e : (fun y => Rew.bind w τ ((#i :> fun x => &x.succ : Fin (m+1) → Semiterm ℒₒᵣ (Fin (m+1)) n) y)) =
      (w i :> fun x => τ x.succ) :=
    funext fun y => by cases y using Fin.cases <;> simp
  rw [e]

theorem comp_core {n m : ℕ} (c : Code n) (d : Fin n → Code m) (ihc : UniqC c) (ihd : ∀ i, UniqC (d i))
    (H : Finset (Proposition ℒₒᵣ)) (w1 w2 : Fin n → SyntacticTerm ℒₒᵣ) (τ1 τ2 : Fin (m + 1) → SyntacticTerm ℒₒᵣ)
    (he : ∀ j : Fin m, Hyp PAm H “!!(τ1 j.succ) = !!(τ2 j.succ)”)
    (h1 : Hyp PAm H (Rew.bind w1 τ1 ▹ ((Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (n + 1)) ![] (&0 :> (#·)) ▹ (codeAux c)) ⋏
      Matrix.conj fun i ↦ Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (m + 1)) ![] (#i :> (&·.succ)) ▹ codeAux (d i))))
    (h2 : Hyp PAm H (Rew.bind w2 τ2 ▹ ((Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (n + 1)) ![] (&0 :> (#·)) ▹ (codeAux c)) ⋏
      Matrix.conj fun i ↦ Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (m + 1)) ![] (#i :> (&·.succ)) ▹ codeAux (d i)))) :
    Hyp PAm H “!!(τ1 0) = !!(τ2 0)” := by
  simp only [LogicalConnective.HomClass.map_and, Matrix.hom_conj₂, comp_A, comp_B] at h1 h2
  have hw : ∀ i, Hyp PAm H “!!(w1 i) = !!(w2 i)” := fun i =>
    ihd i H (w1 i :> fun x => τ1 x.succ) (w2 i :> fun x => τ2 x.succ) (fun j => by simpa using he j)
      (Hyp.conj _ (Hyp.andR h1) i) (Hyp.conj _ (Hyp.andR h2) i)
  exact ihc H (τ1 0 :> w1) (τ2 0 :> w2) (fun j => by simpa using hw j) (Hyp.andL h1) (Hyp.andL h2)

lemma shiftN_bind0 {X : Type*} (j : ℕ) (τ : X → SyntacticTerm ℒₒᵣ) (φ : Semiformula ℒₒᵣ X 0) :
    (Rewriting.shift)^[j] (Rew.bind ![] τ ▹ φ : Proposition ℒₒᵣ) =
      Rew.bind ![] (fun x => shN j (τ x)) ▹ φ := by
  rw [shiftN_bind]
  have : (fun i : Fin 0 => shN j ((![] : Fin 0 → SyntacticTerm ℒₒᵣ) i)) = ![] := funext fun i => i.elim0
  rw [this]

theorem _root_.PCNPStep2.Hyp.shEq {H : Finset (Proposition ℒₒᵣ)} {t u : SyntacticTerm ℒₒᵣ} (j : ℕ)
    (h : Hyp PAm H “!!t = !!u”) : Hyp PAm (H.image (Rewriting.shift)^[j]) “!!(shN j t) = !!(shN j u)” := by
  have := h.shiftN j; rwa [shiftN_eqf] at this

theorem uniq_comp {n m : ℕ} (c : Code n) (d : Fin n → Code m) (ihc : UniqC c) (ihd : ∀ i, UniqC (d i)) :
    UniqC (Code.comp c d) := by
  intro H τ1 τ2 he h1 h2
  simp only [codeAux] at h1 h2
  refine hyp_exsClosure_elim _ τ1 H _ h1 (fun j w1 => ?_)
  rw [shiftN_eqf]
  have h2j := ((h2.shiftN j).wk (Finset.subset_insert ((Rew.bind w1 (fun x => shN j (τ1 x)) ▹ ((Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (n + 1)) ![] (&0 :> (#·)) ▹ (codeAux c)) ⋏
      Matrix.conj fun i ↦ Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (m + 1)) ![] (#i :> (&·.succ)) ▹ codeAux (d i))) : Proposition ℒₒᵣ) _))
  rw [shiftN_bind0] at h2j
  refine hyp_exsClosure_elim _ _ _ _ h2j (fun j' w2 => ?_)
  rw [shiftN_eqf]
  refine comp_core c d ihc ihd _ (fun i => shN j' (w1 i)) w2 (fun x => shN j' (shN j (τ1 x)))
    (fun x => shN j' (shN j (τ2 x))) (fun i => ?_) ?_ (Hyp.hyp (Finset.mem_insert_self _ _))
  · refine (((he i).shEq j).wk (Finset.subset_insert _ _)).shEq j' |>.wk (Finset.subset_insert _ _)
  · refine Hyp.hyp (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_insert_self _ _, ?_⟩))
    rw [shiftN_bind]

lemma substq_qq_bind {X : Type*} {n : ℕ} (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : X → SyntacticTerm ℒₒᵣ)
    (t : SyntacticTerm ℒₒᵣ) (φ : Semiformula ℒₒᵣ X (n + 2)) :
    ((Rew.subst ![t]).q ▹ ((Rew.bind w τ).q.q ▹ φ : Semiformula ℒₒᵣ ℕ 2) : Semiformula ℒₒᵣ ℕ 1) =
      (Rew.bind (t :> w) τ).q ▹ φ := by
  have hc : (Rew.subst ![t]).q.comp (Rew.bind w τ).q.q = (Rew.bind (t :> w) τ).q := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i =>
        cases i using Fin.cases with
        | zero => simp [Rew.comp_app, Rew.q_bvar_succ]
        | succ i => simp [Rew.comp_app, Rew.q_bvar_succ]
    · simp [Rew.comp_app]
  rw [← TransitiveRewriting.comp_app, hc]

theorem _root_.PCNPStep2.Hyp.intro_use {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {P χ : Proposition ℒₒᵣ}
    (k : Hyp T (insert P H) P → Hyp T (insert P H) χ) : Hyp T (insert P H) χ :=
  k (Hyp.hyp (Finset.mem_insert_self _ _))

theorem _root_.PCNPStep2.Hyp.conv {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {φ ψ : Proposition ℒₒᵣ}
    (e : φ = ψ) (h : Hyp T H φ) : Hyp T H ψ := e ▸ h

lemma shift_bind0 {X : Type*} (τ : X → SyntacticTerm ℒₒᵣ) (φ : Semiformula ℒₒᵣ X 0) :
    Rewriting.shift (Rew.bind ![] τ ▹ φ : Proposition ℒₒᵣ) = Rew.bind ![] (fun x => Rew.shift (τ x)) ▹ φ := by
  rw [shift_bind]
  have : (fun i : Fin 0 => Rew.shift ((![] : Fin 0 → SyntacticTerm ℒₒᵣ) i)) = ![] := funext fun i => i.elim0
  rw [this]

/-- the closed numeral `0` as it appears in `codeAux (rfind c)`. -/
abbrev zt : SyntacticTerm ℒₒᵣ := ‘0’

lemma neg_part {X : Type*} (w : Fin 2 → SyntacticTerm ℒₒᵣ) (τ : X → SyntacticTerm ℒₒᵣ) :
    (Rew.bind w τ ▹ (∼“#0 = 0” : Semiformula ℒₒᵣ X 2) : Proposition ℒₒᵣ) = ∼“!!(w 0) = !!zt” := by
  simp


lemma rfind_A {k} (c : Code (k + 1)) (τ : Fin (k + 1) → SyntacticTerm ℒₒᵣ) :
    (Rew.bind ![] τ ▹ (Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (k + 1 + 1)) ![] (‘0’ :> &0 :> (&·.succ)) ▹ codeAux c) :
      Proposition ℒₒᵣ) = Rew.bind ![] (zt :> τ 0 :> fun x => τ x.succ) ▹ codeAux c := by
  rw [app_bind_bind]
  have e : (fun y => Rew.bind ![] τ ((‘0’ :> &0 :> (&·.succ) : Fin (k+1+1) → Semiterm ℒₒᵣ (Fin (k+1)) 0) y)) =
      (zt :> τ 0 :> fun x => τ x.succ) := by
    funext y
    cases y using Fin.cases with
    | zero => simp [zt]
    | succ y => cases y using Fin.cases <;> simp
  rw [e]

lemma subst_q_bind' {X : Type*} {n : ℕ} (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : X → SyntacticTerm ℒₒᵣ)
    (t : SyntacticTerm ℒₒᵣ) (φ : Semiformula ℒₒᵣ X (n + 1)) :
    (Rew.subst ![t] ▹ ((Rew.bind w τ).q ▹ φ : Semiformula ℒₒᵣ ℕ 1) : Proposition ℒₒᵣ) =
      Rew.bind (t :> w) τ ▹ φ := by
  have := subst_q_bind w τ t φ; unfold Rewriting.subst at this; exact this

lemma rfind_B {k} (c : Code (k + 1)) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (τ : Fin (k + 1) → SyntacticTerm ℒₒᵣ) :
    (Rew.bind w τ ▹ (Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (k + 1 + 1)) ![] (#0 :> #1 :> (&·.succ)) ▹ codeAux c) :
      Proposition ℒₒᵣ) = Rew.bind ![] (w 0 :> w 1 :> fun x => τ x.succ) ▹ codeAux c := by
  rw [app_bind_bind]
  have e : (fun y => Rew.bind w τ ((#0 :> #1 :> (&·.succ) : Fin (k+1+1) → Semiterm ℒₒᵣ (Fin (k+1)) 2) y)) =
      (w 0 :> w 1 :> fun x => τ x.succ) := by
    funext y
    cases y using Fin.cases with
    | zero => simp
    | succ y => cases y using Fin.cases <;> simp
  rw [e]

/-- one branch of the `rfind` minimality argument: if side `a` has a zero at `y` and side `b`'s
minimality clause covers `y < u`, the IH yields `0 = w` against `w ≠ 0`. -/
theorem rfind_branch {k} (c : Code (k + 1)) (ih : UniqC c) (H : Finset (Proposition ℒₒᵣ))
    (y u : SyntacticTerm ℒₒᵣ) (σa σb : Fin k → SyntacticTerm ℒₒᵣ)
    (heq : ∀ j, Hyp PAm H “!!(σa j) = !!(σb j)”)
    (hA : Hyp PAm H (Rew.bind ![] (zt :> y :> σa) ▹ codeAux c))
    (hB : Hyp PAm H (Rew.bind ![] (u :> σb) ▹ codeAux (Code.rfind c)))
    (hlt : Hyp PAm H “!!y < !!u”) (χ : Proposition ℒₒᵣ) : Hyp PAm H χ := by
  simp only [codeAux, LogicalConnective.HomClass.map_and, Rewriting.smul_ball, ball, Rewriting.app_all,
    Rewriting.app_exs, LogicalConnective.HomClass.map_imply] at hB
  have h2 := Hyp.allE (Hyp.andR hB) y
  simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply, Rewriting.app_exs,
    LogicalConnective.HomClass.map_and, subst_q_bind', substq_qq_bind] at h2
  have elt : (Rew.bind ![y] (u :> σb) ▹ (“#0 < &0” : Semiformula ℒₒᵣ (Fin (k + 1)) 1) : Proposition ℒₒᵣ) =
      “!!y < !!u” := by simp
  rw [elt] at h2
  have h3 := h2.mp hlt
  refine Hyp.exE h3 ?_
  simp only [LogicalConnective.HomClass.map_and, free_q_bind, neg_part] at ⊢
  rw [rfind_B]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ]
  refine Hyp.intro_use (fun hPh => ?_)
  have hne := Hyp.andL hPh
  have hc := Hyp.andR hPh
  have hA' := hA.shift
  rw [shift_bind0] at hA'
  have hzA : (fun x => Rew.shift ((zt :> y :> σa : Fin (k + 1 + 1) → SyntacticTerm ℒₒᵣ) x)) =
      (zt :> Rew.shift y :> fun x => Rew.shift (σa x)) := by
    funext x; cases x using Fin.cases with
    | zero => simp [zt]
    | succ x => cases x using Fin.cases <;> simp
  rw [hzA] at hA'
  have hih := ih _ (zt :> Rew.shift y :> fun x => Rew.shift (σa x)) (&0 :> Rew.shift y :> fun x => Rew.shift (σb x))
    (fun j => by
      cases j using Fin.cases with
      | zero => simpa using PA_eq_refl_syn _
      | succ j =>
        have := (heq j).shift
        simp at this
        simpa using this.wk (Finset.subset_insert _ _)) (hA'.wk (Finset.subset_insert _ _)) hc
  simp only [Matrix.cons_val_zero] at hih
  have hne' := Hyp.conv (ψ := ∼“&0 = !!zt”) (by simp) hne
  exact Hyp.absurd (PA_eq_symm_syn hih) hne'

lemma rfind_zero_part {k} (c : Code (k + 1)) (τ : Fin (k + 1) → SyntacticTerm ℒₒᵣ) (H : Finset (Proposition ℒₒᵣ))
    (h : Hyp PAm H (Rew.bind ![] τ ▹ codeAux (Code.rfind c))) :
    Hyp PAm H (Rew.bind ![] (zt :> τ 0 :> fun x => τ x.succ) ▹ codeAux c) := by
  simp only [codeAux, LogicalConnective.HomClass.map_and] at h
  exact Hyp.conv (rfind_A c τ) (Hyp.andL h)

lemma cons_tail {k} (τ : Fin (k + 1) → SyntacticTerm ℒₒᵣ) : (τ 0 :> fun x => τ x.succ) = τ := by
  funext x; cases x using Fin.cases <;> simp

theorem uniq_rfind {k} (c : Code (k + 1)) (ih : UniqC c) : UniqC (Code.rfind c) := by
  intro H τ1 τ2 he h1 h2
  have hA1 := rfind_zero_part c τ1 H h1
  have hA2 := rfind_zero_part c τ2 H h2
  rw [← cons_tail τ1] at h1
  rw [← cons_tail τ2] at h2
  refine Hyp.orE (PA_lt_tri_syn (τ1 0) (τ2 0)) ?_ ?_
  · exact rfind_branch c ih _ (τ1 0) (τ2 0) (fun x => τ1 x.succ) (fun x => τ2 x.succ)
      (fun j => (he j).wk (Finset.subset_insert _ _)) (hA1.wk (Finset.subset_insert _ _))
      (h2.wk (Finset.subset_insert _ _)) (Hyp.hyp (Finset.mem_insert_self _ _)) _
  · refine Hyp.orE (Hyp.hyp (Finset.mem_insert_self _ _)) (Hyp.hyp (Finset.mem_insert_self _ _)) ?_
    exact rfind_branch c ih _ (τ2 0) (τ1 0) (fun x => τ2 x.succ) (fun x => τ1 x.succ)
      (fun j => PA_eq_symm_syn ((he j).wk (by intro x; simp; tauto))) (hA2.wk (by intro x; simp; tauto))
      (h1.wk (by intro x; simp; tauto)) (Hyp.hyp (Finset.mem_insert_self _ _)) _

/-- **Syntactic single-valuedness of every `codeAux c`** (structural induction on `Code`). -/
theorem uniq_codeAux : ∀ {k : ℕ} (c : Code k), UniqC c := by
  intro k c
  induction c with
  | zero k => exact uniq_zero k
  | one k => exact uniq_one k
  | add i j => exact uniq_add i j
  | mul i j => exact uniq_mul i j
  | proj i => exact uniq_proj i
  | equal i j => exact uniq_equal i j
  | lt i j => exact uniq_lt i j
  | comp c d ihc ihd => exact uniq_comp c d ihc ihd
  | rfind c ih => exact uniq_rfind c ih

end Uniq

section Code
variable {k : ℕ}

lemma embSubsts_code (c : Code k) (τ : Fin (k + 1) → SyntacticTerm ℒₒᵣ) :
    (Rew.embSubsts τ ▹ Arithmetic.code c : Proposition ℒₒᵣ) = Rew.bind ![] τ ▹ codeAux c := by
  unfold Arithmetic.code
  rw [← TransitiveRewriting.comp_app]
  have hc : (Rew.embSubsts τ).comp (Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (k + 1)) ![] (#0 :> (#·.succ))) =
      Rew.bind ![] τ := by
    refine Rew.ext _ _ (fun i => i.elim0) (fun j => ?_)
    cases j using Fin.cases <;> simp [Rew.comp_app]
  rw [hc]

/-- **(c) syntactic single-valuedness of `code c`** in 𝗣𝗔⁻, for congruent inputs, any context. -/
theorem code_uniq_syn (c : Code k) {H : Finset (Proposition ℒₒᵣ)} (y1 y2 : SyntacticTerm ℒₒᵣ)
    (x1 x2 : Fin k → SyntacticTerm ℒₒᵣ) (he : ∀ j, Hyp PAm H “!!(x1 j) = !!(x2 j)”)
    (h1 : Hyp PAm H (Rew.embSubsts (y1 :> x1) ▹ Arithmetic.code c))
    (h2 : Hyp PAm H (Rew.embSubsts (y2 :> x2) ▹ Arithmetic.code c)) : Hyp PAm H “!!y1 = !!y2” := by
  rw [embSubsts_code] at h1 h2
  simpa using uniq_codeAux c H (y1 :> x1) (y2 :> x2) (fun j => by simpa using he j) h1 h2

/-- universal-closure introduction from a uniform family of derivations. -/
theorem thm_allClosure {T : ArithmeticTheory} : ∀ {m : ℕ} (φ : ArithmeticSemisentence m),
    (∀ (τ : Fin m → SyntacticTerm ℒₒᵣ) (H : Finset (Proposition ℒₒᵣ)), Hyp T H (Rew.embSubsts τ ▹ φ)) →
    Thm T (Rewriting.emb (∀¹* φ : ArithmeticSentence))
  | 0, φ, h => by
    have := h ![] ∅
    have hc : (Rew.embSubsts (![] : Fin 0 → SyntacticTerm ℒₒᵣ)) = (Rew.emb : Rew ℒₒᵣ Empty 0 ℕ 0) :=
      Rew.ext _ _ (fun i => i.elim0) (fun i => i.elim)
    rw [hc] at this
    exact Hyp.thm_iff.mp this
  | m + 1, φ, h => by
    refine thm_allClosure (∀¹ φ) (fun τ H => ?_)
    rw [Rewriting.app_all]
    refine Hyp.allI ?_
    rw [PCNPStep2.embSubsts_q_free]
    exact h _ _

/-- the single-valuedness matrix of `code c` (bound layout `#0 = y₂, #1 = y₁, #(j+2) = x_j`). -/
def codeUniqMat (c : Code k) : ArithmeticSemisentence (k + 2) :=
  (Rew.subst (#1 :> fun j => #(j.addNat 2)) ▹ Arithmetic.code c) 🡒
    (Rew.subst (#0 :> fun j => #(j.addNat 2)) ▹ Arithmetic.code c) 🡒 “#1 = #0”

/-- `∀ x⃗ ∀ y₁ ∀ y₂ (code c(y₁, x⃗) → code c(y₂, x⃗) → y₁ = y₂)`. -/
def codeUniqSent (c : Code k) : ArithmeticSentence := ∀¹* codeUniqMat c

lemma embSubsts_substs_code (c : Code k) {m : ℕ} (τ : Fin m → SyntacticTerm ℒₒᵣ)
    (v : Fin (k + 1) → Semiterm ℒₒᵣ Empty m) :
    (Rew.embSubsts τ ▹ (Rew.subst v ▹ Arithmetic.code c) : Proposition ℒₒᵣ) =
      Rew.embSubsts (fun i => Rew.embSubsts τ (v i)) ▹ Arithmetic.code c := by
  rw [← TransitiveRewriting.comp_app]
  have hc : (Rew.embSubsts τ).comp (Rew.subst v) = Rew.embSubsts (fun i => Rew.embSubsts τ (v i)) :=
    Rew.ext _ _ (fun i => by simp [Rew.comp_app]) (fun i : Empty => i.elim)
  rw [hc]

theorem codeUniqSent_provable (c : Code k) : 𝗣𝗔⁻ ⊢ codeUniqSent c := by
  refine Thm.provable (thm_allClosure _ (fun τ H => ?_))
  simp only [codeUniqMat, LogicalConnective.HomClass.map_imply, embSubsts_substs_code]
  refine Hyp.impI (Hyp.impI ?_)
  have e : (Rew.embSubsts τ ▹ (“#1 = #0” : ArithmeticSemisentence (k + 2)) : Proposition ℒₒᵣ) =
      “!!(τ 1) = !!(τ 0)” := by simp
  rw [e]
  refine code_uniq_syn c _ _ (fun j => τ (j.addNat 2)) (fun j => τ (j.addNat 2)) (fun j => PA_eq_refl_syn _) ?_ ?_
  · refine Hyp.hyp ?_
    simp only [Finset.mem_insert]; right; left
    congr 2; congr 1; funext i; cases i using Fin.cases <;> simp
  · refine Hyp.hyp ?_
    simp only [Finset.mem_insert]; left
    congr 2; congr 1; funext i; cases i using Fin.cases <;> simp

/-- theory weakening for LK2 derivations (structural recursion; purely syntactic). -/
def _root_.FFL.FirstOrder.LK2.Derivation.mono {L : Language} [L.DecidableEq] {T U : Theory L} (hTU : T ⊆ U) :
    {Γ : Finset (Proposition L)} → LK2.Derivation T Γ → LK2.Derivation U Γ
  | _, .closed Γ φ h1 h2 => .closed Γ φ h1 h2
  | _, .axm φ h h' => .axm φ (hTU h) h'
  | _, .verum h => .verum h
  | _, .and h d1 d2 => .and h (d1.mono hTU) (d2.mono hTU)
  | _, .or h d => .or h (d.mono hTU)
  | _, .all h d => .all h (d.mono hTU)
  | _, .exs h t d => .exs h t (d.mono hTU)
  | _, .wk d h => .wk (d.mono hTU) h
  | _, .shift d => .shift (d.mono hTU)
  | _, .cut d1 d2 => .cut (d1.mono hTU) (d2.mono hTU)

theorem _root_.PCNPStep2.Hyp.mono {L : Language} [L.DecidableEq] {T U : Theory L} (hTU : T ⊆ U)
    {H : Finset (Proposition L)} {φ : Proposition L} (h : Hyp T H φ) : Hyp U H φ :=
  let ⟨d⟩ := h; ⟨d.mono hTU⟩

lemma PAm_subset_PA : (𝗣𝗔⁻ : ArithmeticTheory) ⊆ 𝗣𝗔 := Set.subset_union_left

theorem codeUniqSent_PA (c : Code k) : 𝗣𝗔 ⊢ codeUniqSent c :=
  Thm.provable (Hyp.thm_iff.mp (Hyp.mono PAm_subset_PA (Hyp.thm_iff.mpr (Thm.of_provable (codeUniqSent_provable c)))))

end Code

end PCNPStep2.CU
