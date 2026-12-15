import Audit.CodeUniq

/-! # (a)-prefix: syntactic access to 𝗣𝗔's induction scheme (LK2 only). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.CU

variable {T : ArithmeticTheory}

lemma subst_q_subst {m : ℕ} (w : Fin m → SyntacticTerm ℒₒᵣ) (t : SyntacticTerm ℒₒᵣ)
    (ψ : Semiproposition ℒₒᵣ (m + 1)) :
    ((Rew.subst w).q ▹ ψ : Semiproposition ℒₒᵣ 1)/[t] = Rew.subst (t :> w) ▹ ψ := by
  have hc : (Rew.subst ![t]).comp (Rew.subst w).q = Rew.subst (t :> w) := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => simp [Rew.comp_app, Rew.q_bvar_succ]
    · simp [Rew.comp_app]
  unfold Rewriting.subst
  rw [← TransitiveRewriting.comp_app, hc]

/-- instantiate a universal closure. -/
theorem hyp_allClosure_inst {H : Finset (Proposition ℒₒᵣ)} : ∀ {m : ℕ} (ψ : Semiproposition ℒₒᵣ m)
    (v : Fin m → SyntacticTerm ℒₒᵣ), Hyp T H (∀¹* ψ) → Hyp T H (Rew.subst v ▹ ψ)
  | 0, ψ, v, h => by
    have : (Rew.subst v : Rew ℒₒᵣ ℕ 0 ℕ 0) = Rew.id :=
      Rew.ext _ _ (fun i => i.elim0) (fun x => by simp)
    rw [this]; simpa using h
  | m + 1, ψ, v, h => by
    have h1 := hyp_allClosure_inst (∀¹ ψ) (fun i => v i.succ) h
    rw [Rewriting.app_all] at h1
    have h2 := Hyp.allE h1 (v 0)
    rw [subst_q_subst] at h2
    have : (v 0 :> fun i => v i.succ) = v := by funext i; cases i using Fin.cases <;> simp
    rwa [this] at h2

/-- **syntactic induction axiom access**: every instance `succInd φ` (&-variables as eigenvariables)
is LK2-derivable from 𝗣𝗔. -/
theorem PA_succInd_syn (φ : Semiformula ℒₒᵣ ℕ 1) {H : Finset (Proposition ℒₒᵣ)} :
    Hyp 𝗣𝗔 H (succInd φ) := by
  have hax : Thm 𝗣𝗔 ((succInd φ).univCl : Proposition ℒₒᵣ) :=
    Thm.axm (Or.inr ⟨φ, trivial, rfl⟩)
  rw [Semiformula.coe_univCl_eq_univCl', Semiformula.univCl'] at hax
  have := hyp_allClosure_inst (H := H) _ (fun x => &x) (Hyp.ofThm hax)
  have e := Semiformula.subst_comp_fixitr (succInd φ)
  unfold Rewriting.subst at e
  rwa [e] at this

/-- the induction rule (from the axiom instance; base, step, conclusion as LK2 formulas). -/
theorem PA_ind_syn (φ : Semiformula ℒₒᵣ ℕ 1) {H : Finset (Proposition ℒₒᵣ)}
    (h0 : Hyp 𝗣𝗔 H (φ/[‘0’])) (hs : Hyp 𝗣𝗔 H (∀¹ (φ 🡒 φ/[‘(#0 + 1)’]))) : Hyp 𝗣𝗔 H (∀¹ φ) := by
  have := PA_succInd_syn φ (H := H)
  simp [succInd] at this
  exact (this.mp h0).mp hs

theorem up {H : Finset (Proposition ℒₒᵣ)} {φ : Proposition ℒₒᵣ} (h : Hyp PAm H φ) : Hyp 𝗣𝗔 H φ :=
  Hyp.mono PAm_subset_PA h

variable {H : Finset (Proposition ℒₒᵣ)}

/-- lift a one-premise 𝗣𝗔⁻ rule to 𝗣𝗔 contexts. -/
theorem up1 {a b : Proposition ℒₒᵣ} (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp PAm G a → Hyp PAm G b)
    (h : Hyp 𝗣𝗔 H a) : Hyp 𝗣𝗔 H b :=
  (up (Hyp.impI (f _ (Hyp.hyp (Finset.mem_insert_self _ _))))).mp h

/-- lift a two-premise 𝗣𝗔⁻ rule to 𝗣𝗔 contexts. -/
theorem up2 {a b c : Proposition ℒₒᵣ}
    (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp PAm G a → Hyp PAm G b → Hyp PAm G c)
    (ha : Hyp 𝗣𝗔 H a) (hb : Hyp 𝗣𝗔 H b) : Hyp 𝗣𝗔 H c :=
  ((up (Hyp.impI (Hyp.impI (f _ (Hyp.hyp (by simp)) (Hyp.hyp (Finset.mem_insert_self _ _)))))).mp ha).mp hb

theorem PA_trans {t u v : SyntacticTerm ℒₒᵣ} (e1 : Hyp 𝗣𝗔 H “!!t = !!u”) (e2 : Hyp 𝗣𝗔 H “!!u = !!v”) :
    Hyp 𝗣𝗔 H “!!t = !!v” := up2 (fun _ a b => PA_eq_trans_syn a b) e1 e2
theorem PA_symm {t u : SyntacticTerm ℒₒᵣ} (e : Hyp 𝗣𝗔 H “!!t = !!u”) : Hyp 𝗣𝗔 H “!!u = !!t” :=
  up1 (fun _ a => PA_eq_symm_syn a) e
theorem PA_addc {t u t' u' : SyntacticTerm ℒₒᵣ} (e1 : Hyp 𝗣𝗔 H “!!t = !!t'”) (e2 : Hyp 𝗣𝗔 H “!!u = !!u'”) :
    Hyp 𝗣𝗔 H “!!t + !!u = !!t' + !!u'” := up2 (fun _ a b => PA_add_congr_syn a b) e1 e2
theorem PA_mulc {t u t' u' : SyntacticTerm ℒₒᵣ} (e1 : Hyp 𝗣𝗔 H “!!t = !!t'”) (e2 : Hyp 𝗣𝗔 H “!!u = !!u'”) :
    Hyp 𝗣𝗔 H “!!t * !!u = !!t' * !!u'” := up2 (fun _ a b => PA_mul_congr_syn a b) e1 e2
theorem PA_ltc {t u t' u' : SyntacticTerm ℒₒᵣ} (e1 : Hyp 𝗣𝗔 H “!!t = !!t'”) (e2 : Hyp 𝗣𝗔 H “!!u = !!u'”)
    (l : Hyp 𝗣𝗔 H “!!t < !!u”) : Hyp 𝗣𝗔 H “!!t' < !!u'” :=
  up2 (fun _ a b => PA_lt_congr_syn (Hyp.andL a) (Hyp.andR a) b) (Hyp.andI e1 e2) l


theorem PA_lt_irrefl_eq {t u : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!t = !!u”) (l : Hyp PAm H “!!t < !!u”)
    {χ : Proposition ℒₒᵣ} : Hyp PAm H χ :=
  Hyp.absurd (PA_lt_congr_syn e (PA_eq_refl_syn u) l) (PA_lt_irrefl_syn u)

/-- discreteness in 𝗣𝗔⁻: `t < u → t + 1 = u ∨ t + 1 < u`. -/
theorem PA_succ_le_syn {t u : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!t < !!u”) :
    Hyp PAm H (“!!t + 1 = !!u” ⋎ “!!t + 1 < !!u”) := by
  have hz := PA_add_eq_of_lt_syn l
  refine Hyp.exE hz ?_
  simp
  refine Hyp.intro_use (fun hAB => ?_)
  have hB := Hyp.andR hAB
  have l' := l.shift
  simp at l'
  refine Hyp.orE (PA_zero_le_syn &0) ?_ ?_
  · have e : Hyp PAm _ “!!(Rew.shift t) = !!(Rew.shift u)” :=
      PA_eq_trans_syn (PA_eq_symm_syn (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _)
        (PA_eq_symm_syn (Hyp.hyp (Finset.mem_insert_self _ _)))) (PA_add_zero_syn _))) (hB.wk (Finset.subset_insert _ _))
    exact PA_lt_irrefl_eq e (l'.wk (by intro x; simp; tauto))
  · refine Hyp.orE (PA_one_le_syn (Hyp.hyp (Finset.mem_insert_self _ _))) ?_ ?_
    · refine Hyp.orIL ?_
      exact PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) (Hyp.hyp (Finset.mem_insert_self _ _)))
        (hB.wk (by intro x; simp; tauto))
    · refine Hyp.orIR ?_
      exact PA_lt_congr_syn (PA_add_comm_syn _ _)
        (PA_eq_trans_syn (PA_add_comm_syn _ _) (hB.wk (by intro x; simp; tauto)))
        (PA_add_lt_add_syn (Rew.shift t) (Hyp.hyp (Finset.mem_insert_self _ _)))

theorem PA_succ_le {t u : SyntacticTerm ℒₒᵣ} (l : Hyp 𝗣𝗔 H “!!t < !!u”) :
    Hyp 𝗣𝗔 H (“!!t + 1 = !!u” ⋎ “!!t + 1 < !!u”) := up1 (fun _ a => PA_succ_le_syn a) l

@[simp] lemma free_b2 : (Rew.free (#2 : SyntacticSemiterm ℒₒᵣ 3) : SyntacticSemiterm ℒₒᵣ 2) = &0 :=
  Rew.free_bvar_last (n := 2)
@[simp] lemma free_b1 : (Rew.free (#1 : SyntacticSemiterm ℒₒᵣ 3) : SyntacticSemiterm ℒₒᵣ 2) = #1 :=
  Rew.free_bvar_castSucc (n := 2) 1

@[simp] lemma free_b1' : (Rew.free (#1 : SyntacticSemiterm ℒₒᵣ 2) : SyntacticSemiterm ℒₒᵣ 1) = &0 :=
  Rew.free_bvar_last (n := 1)

/-- the division-existence formula in `a` (= `#0`), divisor the &-variable `&0`. -/
def divφ : Semiformula ℒₒᵣ ℕ 1 := ∃¹ ∃¹ (“#2 = #1 * &0 + #0” ⋏ “#0 < &0”)

/-- **Euclidean division in 𝗣𝗔, by syntactic induction on `a`**: `0 < d ⊢ ∀ a ∃ q r (a = q·d + r ∧ r < d)`. -/
theorem PA_div_syn : Hyp 𝗣𝗔 {“0 < &0”} (∀¹ divφ) := by
  refine PA_ind_syn _ ?_ ?_
  · simp [divφ]
    refine Hyp.exI ‘0’ ?_
    simp
    refine Hyp.exI ‘0’ ?_
    simp
    refine Hyp.andI ?_ (Hyp.hyp (by simp))
    exact up (PA_eq_symm_syn (PA_eq_trans_syn (PA_add_zero_syn _)
      (PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_mul_zero_syn _))))
  · refine Hyp.allI ?_
    simp [divφ]
    refine Hyp.impI ?_
    refine Hyp.exE (Hyp.hyp (Finset.mem_insert_self _ _)) ?_
    simp
    refine Hyp.exE (Hyp.hyp (Finset.mem_insert_self _ _)) ?_
    simp
    refine Hyp.intro_use (fun hAL => ?_)
    have hA := Hyp.andL hAL
    have hL := Hyp.andR hAL
    refine Hyp.orE (PA_succ_le hL) ?_ ?_
    · -- r + 1 = d : quotient + 1, remainder 0
      refine Hyp.exI ‘&1 + 1’ ?_
      simp
      refine Hyp.exI ‘0’ ?_
      simp
      refine Hyp.intro_use (fun E => ?_)
      refine Hyp.andI ?_ (Hyp.hyp (by simp))
      have hA' := hA.wk (Finset.subset_insert “&0 + 1 = &3” _)
      refine PA_trans (PA_trans (PA_addc hA' (up (PA_eq_refl_syn _))) (up (PA_add_assoc_syn _ _ _)))
        (PA_trans (PA_addc (up (PA_eq_refl_syn _)) E) (PA_symm ?_))
      exact PA_trans (up (PA_add_zero_syn _)) (PA_trans (up (PA_mul_comm_syn _ _))
        (PA_trans (up (PA_distr_syn _ _ _)) (PA_addc (up (PA_mul_comm_syn _ _)) (up (PA_mul_one_syn _)))))
    · refine Hyp.exI &1 ?_
      simp
      refine Hyp.exI ‘&0 + 1’ ?_
      simp
      refine Hyp.andI ?_ (Hyp.hyp (Finset.mem_insert_self _ _))
      have hA' := hA.wk (Finset.subset_insert “&0 + 1 < &3” _)
      exact PA_trans (PA_addc hA' (up (PA_eq_refl_syn _))) (up (PA_add_assoc_syn _ _ _))

end PCNPStep2.CU
namespace PCNPStep2.CU

/-- Euclidean division as an arithmetic sentence. -/
def divSent : ArithmeticSentence := “∀ d, 0 < d → ∀ a, ∃ q, ∃ r, a = q * d + r ∧ r < d”

theorem PA_divSent : 𝗣𝗔 ⊢ divSent := by
  refine Thm.provable (Hyp.thm_iff.mp ?_)
  simp only [divSent]
  simp
  refine Hyp.allI ?_
  have h : Hyp 𝗣𝗔 ∅ (“0 < &0” 🡒 ∀¹ divφ) := Hyp.impI (by rw [Finset.insert_empty]; exact PA_div_syn)
  simp [divφ] at h ⊢
  exact h

end PCNPStep2.CU
