import Audit.PAEuclid

/-! # Leibniz substitution for arbitrary formulas, β-code existence — purely syntactic LK2. -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.CU

section Leib
variable {T : ArithmeticTheory}

theorem liftT1 (hT : PAm ⊆ T) {H : Finset (Proposition ℒₒᵣ)} {a b : Proposition ℒₒᵣ}
    (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp PAm G a → Hyp PAm G b) (h : Hyp T H a) : Hyp T H b :=
  (Hyp.mono hT (Hyp.impI (f _ (Hyp.hyp (Finset.mem_insert_self _ _))))).mp h

theorem liftT2 (hT : PAm ⊆ T) {H : Finset (Proposition ℒₒᵣ)} {a b c : Proposition ℒₒᵣ}
    (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp PAm G a → Hyp PAm G b → Hyp PAm G c)
    (ha : Hyp T H a) (hb : Hyp T H b) : Hyp T H c :=
  ((Hyp.mono hT (Hyp.impI (Hyp.impI (f _ (Hyp.hyp (by simp)) (Hyp.hyp (Finset.mem_insert_self _ _)))))).mp ha).mp hb

/-- term-level Leibniz. -/
theorem term_leib (hT : PAm ⊆ T) {m : ℕ} (s : Semiterm ℒₒᵣ ℕ m) {H : Finset (Proposition ℒₒᵣ)}
    (w1 w2 : Fin m → SyntacticTerm ℒₒᵣ) (τ : ℕ → SyntacticTerm ℒₒᵣ)
    (he : ∀ i, Hyp T H “!!(w1 i) = !!(w2 i)”) : Hyp T H “!!(Rew.bind w1 τ s) = !!(Rew.bind w2 τ s)” := by
  induction s with
  | bvar i => simpa using he i
  | fvar x => simpa using Hyp.mono hT (PA_eq_refl_syn (H := H) (τ x))
  | func f v ih =>
    cases f with
    | zero =>
      have : ⇑(Rew.bind w1 τ) ∘ v = ⇑(Rew.bind w2 τ) ∘ v := funext fun i => i.elim0
      simp only [Rew.func]; rw [this]; exact Hyp.mono hT (PA_eq_refl_syn _)
    | one =>
      have : ⇑(Rew.bind w1 τ) ∘ v = ⇑(Rew.bind w2 τ) ∘ v := funext fun i => i.elim0
      simp only [Rew.func]; rw [this]; exact Hyp.mono hT (PA_eq_refl_syn _)
    | add =>
      have e := liftT2 hT (fun _ a b => PA_add_congr_syn a b) (ih 0) (ih 1)
      refine Hyp.conv ?_ e
      simp [Rew.func]
      have hv : ∀ w : Fin m → SyntacticTerm ℒₒᵣ, ⇑(Rew.bind w τ) ∘ v = ![Rew.bind w τ (v 0), Rew.bind w τ (v 1)] :=
        fun w => funext fun i => by fin_cases i <;> rfl
      rw [hv w1, hv w2]; exact ⟨rfl, rfl⟩
    | mul =>
      have e := liftT2 hT (fun _ a b => PA_mul_congr_syn a b) (ih 0) (ih 1)
      refine Hyp.conv ?_ e
      simp [Rew.func]
      have hv : ∀ w : Fin m → SyntacticTerm ℒₒᵣ, ⇑(Rew.bind w τ) ∘ v = ![Rew.bind w τ (v 0), Rew.bind w τ (v 1)] :=
        fun w => funext fun i => by fin_cases i <;> rfl
      rw [hv w1, hv w2]; exact ⟨rfl, rfl⟩

lemma bind_rel2 {n : ℕ} (r : Language.ORing.Rel 2) (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : ℕ → SyntacticTerm ℒₒᵣ)
    (v : Fin 2 → Semiterm ℒₒᵣ ℕ n) :
    (Rew.bind w τ ▹ (Semiformula.rel r v) : Proposition ℒₒᵣ) = Semiformula.rel r ![Rew.bind w τ (v 0), Rew.bind w τ (v 1)] := by
  have hv : ⇑(Rew.bind w τ) ∘ v = ![Rew.bind w τ (v 0), Rew.bind w τ (v 1)] := funext fun i => by fin_cases i <;> rfl
  show Semiformula.rel r (⇑(Rew.bind w τ) ∘ v) = _
  rw [hv]

lemma bind_nrel2 {n : ℕ} (r : Language.ORing.Rel 2) (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : ℕ → SyntacticTerm ℒₒᵣ)
    (v : Fin 2 → Semiterm ℒₒᵣ ℕ n) :
    (Rew.bind w τ ▹ (Semiformula.nrel r v) : Proposition ℒₒᵣ) = Semiformula.nrel r ![Rew.bind w τ (v 0), Rew.bind w τ (v 1)] := by
  have hv : ⇑(Rew.bind w τ) ∘ v = ![Rew.bind w τ (v 0), Rew.bind w τ (v 1)] := funext fun i => by fin_cases i <;> rfl
  show Semiformula.nrel r (⇑(Rew.bind w τ) ∘ v) = _
  rw [hv]

/-- **Leibniz substitution** for an arbitrary formula (any theory containing 𝗣𝗔⁻), by induction on the formula:
pointwise provably equal instantiations of the bound variables give interderivable instances. -/
theorem hyp_leib (hT : PAm ⊆ T) {m : ℕ} (φ : Semiformula ℒₒᵣ ℕ m) : ∀ {H : Finset (Proposition ℒₒᵣ)}
    (w1 w2 : Fin m → SyntacticTerm ℒₒᵣ) (τ : ℕ → SyntacticTerm ℒₒᵣ), (∀ i, Hyp T H “!!(w1 i) = !!(w2 i)”) →
    Hyp T H (Rew.bind w1 τ ▹ φ) → Hyp T H (Rew.bind w2 τ ▹ φ) := by
  induction φ with
  | verum => intro H w1 w2 τ _ _; exact Hyp.verum
  | falsum => intro H w1 w2 τ _ h; exact h
  | @rel n k r v =>
    intro H w1 w2 τ he h
    cases r with
    | eq =>
      have t0 := term_leib hT (v 0) w1 w2 τ he
      have t1 := term_leib hT (v 1) w1 w2 τ he
      rw [bind_rel2] at h ⊢
      exact liftT2 hT (fun _ a b => PA_eq_trans_syn (PA_eq_symm_syn (Hyp.andL a)) (PA_eq_trans_syn b (Hyp.andR a)))
        (Hyp.andI t0 t1) h
    | lt =>
      have t0 := term_leib hT (v 0) w1 w2 τ he
      have t1 := term_leib hT (v 1) w1 w2 τ he
      rw [bind_rel2] at h ⊢
      exact liftT2 hT (fun _ a b => PA_lt_congr_syn (Hyp.andL a) (Hyp.andR a) b) (Hyp.andI t0 t1) h
  | @nrel n k r v =>
    intro H w1 w2 τ he h
    cases r with
    | eq =>
      have t0 := term_leib hT (v 0) w1 w2 τ he
      have t1 := term_leib hT (v 1) w1 w2 τ he
      rw [bind_nrel2] at h ⊢
      refine Hyp.conv (φ := ∼“!!(Rew.bind w2 τ (v 0)) = !!(Rew.bind w2 τ (v 1))”) rfl (Hyp.notI ?_)
      refine Hyp.intro_use (fun x => ?_)
      have y := liftT2 hT (fun _ a b => PA_eq_trans_syn (Hyp.andL a) (PA_eq_trans_syn b (PA_eq_symm_syn (Hyp.andR a))))
        (Hyp.andI (t0.wk (Finset.subset_insert _ _)) (t1.wk (Finset.subset_insert _ _))) x
      exact Hyp.absurd y (h.wk (Finset.subset_insert _ _))
    | lt =>
      have t0 := term_leib hT (v 0) w1 w2 τ he
      have t1 := term_leib hT (v 1) w1 w2 τ he
      rw [bind_nrel2] at h ⊢
      refine Hyp.conv (φ := ∼“!!(Rew.bind w2 τ (v 0)) < !!(Rew.bind w2 τ (v 1))”) rfl (Hyp.notI ?_)
      refine Hyp.intro_use (fun x => ?_)
      have y := liftT2 hT (fun _ a b => PA_lt_congr_syn (PA_eq_symm_syn (Hyp.andL a)) (PA_eq_symm_syn (Hyp.andR a)) b)
        (Hyp.andI (t0.wk (Finset.subset_insert _ _)) (t1.wk (Finset.subset_insert _ _))) x
      exact Hyp.absurd y (h.wk (Finset.subset_insert _ _))
  | and φ ψ ih1 ih2 =>
    intro H w1 w2 τ he h
    change Hyp T H ((Rew.bind w1 τ ▹ φ) ⋏ (Rew.bind w1 τ ▹ ψ)) at h
    change Hyp T H ((Rew.bind w2 τ ▹ φ) ⋏ (Rew.bind w2 τ ▹ ψ))
    exact Hyp.andI (ih1 w1 w2 τ he (Hyp.andL h)) (ih2 w1 w2 τ he (Hyp.andR h))
  | or φ ψ ih1 ih2 =>
    intro H w1 w2 τ he h
    change Hyp T H ((Rew.bind w1 τ ▹ φ) ⋎ (Rew.bind w1 τ ▹ ψ)) at h
    change Hyp T H ((Rew.bind w2 τ ▹ φ) ⋎ (Rew.bind w2 τ ▹ ψ))
    refine Hyp.orE h ?_ ?_
    · exact Hyp.orIL (ih1 w1 w2 τ (fun i => (he i).wk (Finset.subset_insert _ _)) (Hyp.hyp (Finset.mem_insert_self _ _)))
    · exact Hyp.orIR (ih2 w1 w2 τ (fun i => (he i).wk (Finset.subset_insert _ _)) (Hyp.hyp (Finset.mem_insert_self _ _)))
  | all ψ ih =>
    intro H w1 w2 τ he h
    have hs := Hyp.shift h
    rw [shift_bind] at hs
    change Hyp T _ (∀¹ ((Rew.bind (fun i => Rew.shift (w1 i)) (fun x => Rew.shift (τ x))).q ▹ ψ)) at hs
    have h0 := Hyp.allE hs &0
    rw [subst_q_bind] at h0
    change Hyp T H (∀¹ ((Rew.bind w2 τ).q ▹ ψ))
    refine Hyp.allI ?_
    rw [free_q_bind]
    refine ih _ _ _ (fun i => ?_) h0
    cases i using Fin.cases with
    | zero => exact Hyp.mono hT (PA_eq_refl_syn _)
    | succ i => simpa using Hyp.shift (he i)
  | exs ψ ih =>
    intro H w1 w2 τ he h
    change Hyp T H (∃¹ ((Rew.bind w1 τ).q ▹ ψ)) at h
    refine Hyp.exE h ?_
    refine Hyp.intro_use (fun x => ?_)
    have x' := Hyp.conv (free_q_bind _ _ _) x
    rw [shift_bind]
    change Hyp T _ (∃¹ ((Rew.bind (fun i => Rew.shift (w2 i)) (fun x => Rew.shift (τ x))).q ▹ ψ))
    refine Hyp.exI &0 ?_
    rw [subst_q_bind]
    refine ih _ _ _ (fun i => ?_) x'
    cases i using Fin.cases with
    | zero => exact Hyp.mono hT (PA_eq_refl_syn _)
    | succ i => simpa using (Hyp.shift (he i)).wk (Finset.subset_insert _ _)

/-- Leibniz for `Rew.subst` instances. -/
theorem hyp_leib_subst (hT : PAm ⊆ T) {m : ℕ} (θ : Semiformula ℒₒᵣ ℕ m) {H : Finset (Proposition ℒₒᵣ)}
    (w1 w2 : Fin m → SyntacticTerm ℒₒᵣ) (he : ∀ i, Hyp T H “!!(w1 i) = !!(w2 i)”)
    (h : Hyp T H (Rew.subst w1 ▹ θ)) : Hyp T H (Rew.subst w2 ▹ θ) :=
  hyp_leib hT θ w1 w2 (fun x => &x) he h

/-- two-variable form used for `θ(i, y)`: `i = i'` ⊢ `θ(i,y) → θ(i',y)`. -/
theorem hyp_leib2 (hT : PAm ⊆ T) (θ : Semiformula ℒₒᵣ ℕ 2) {H : Finset (Proposition ℒₒᵣ)} {i i' : SyntacticTerm ℒₒᵣ}
    (y : SyntacticTerm ℒₒᵣ) (e : Hyp T H “!!i = !!i'”) (h : Hyp T H (Rew.subst ![i, y] ▹ θ)) :
    Hyp T H (Rew.subst ![i', y] ▹ θ) :=
  hyp_leib_subst hT θ _ _ (fun j => by
    fin_cases j
    · simpa using e
    · exact Hyp.mono hT (PA_eq_refl_syn y)) h

end Leib

end PCNPStep2.CU
