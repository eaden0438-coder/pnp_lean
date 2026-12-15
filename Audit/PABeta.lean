import Audit.PinnedUniqPA

/-! # β-core arithmetic inside 𝗣𝗔⁻ / 𝗣𝗔, purely syntactic (LK2; no soundness, completeness, models). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.CU

section Ord
variable {H : Finset (Proposition ℒₒᵣ)}

theorem PA_mul_lt_mul_syn {t u v : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!t < !!u”) (p : Hyp PAm H “0 < !!v”) :
    Hyp PAm H “!!t * !!v < !!u * !!v” := by
  have h := thm_ax IsPeanoMinusAxiom.mulLtMul
  simp at h
  have h1 := h
  inst! h1 t
  inst! h1 u
  inst! h1 v
  exact (Hyp.ofThm h1).mp (Hyp.andI l p)

/-- `t ≤ u` as `t = u ∨ t < u`. -/
abbrev le (t u : SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ := “!!t = !!u” ⋎ “!!t < !!u”

/-- additive cancellation. -/
theorem PA_add_cancel_syn {t u v : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!t + !!v = !!u + !!v”) :
    Hyp PAm H “!!t = !!u” := by
  refine Hyp.orE (PA_lt_tri_syn t u) ?_ (Hyp.orE (Hyp.hyp (Finset.mem_insert_self _ _)) (Hyp.hyp (Finset.mem_insert_self _ _)) ?_)
  · exact PA_lt_irrefl_eq (e.wk (Finset.subset_insert _ _)) (PA_add_lt_add_syn v (Hyp.hyp (Finset.mem_insert_self _ _)))
  · exact PA_lt_irrefl_eq (PA_eq_symm_syn (e.wk (by intro x; simp; tauto)))
      (PA_add_lt_add_syn v (Hyp.hyp (Finset.mem_insert_self _ _)))

/-- left additive cancellation. -/
theorem PA_add_cancel_left_syn {t u v : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!v + !!t = !!v + !!u”) :
    Hyp PAm H “!!t = !!u” :=
  PA_add_cancel_syn (PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_eq_trans_syn e (PA_add_comm_syn _ _)))

theorem PA_zero_add_syn (t : SyntacticTerm ℒₒᵣ) : Hyp PAm H “0 + !!t = !!t” :=
  PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_add_zero_syn _)

/-- `0 < r → t < t + r`. -/
theorem PA_lt_add_pos_syn {t r : SyntacticTerm ℒₒᵣ} (p : Hyp PAm H “0 < !!r”) : Hyp PAm H “!!t < !!t + !!r” :=
  PA_lt_congr_syn (PA_zero_add_syn t) (PA_add_comm_syn _ _) (PA_add_lt_add_syn t p)

/-- `t ≤ t + r`. -/
theorem PA_le_add_syn (t r : SyntacticTerm ℒₒᵣ) : Hyp PAm H (le t ‘!!t + !!r’) := by
  refine Hyp.orE (PA_zero_le_syn r) ?_ ?_
  · refine Hyp.orIL ?_
    exact PA_eq_symm_syn (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn t)
      (PA_eq_symm_syn (Hyp.hyp (Finset.mem_insert_self _ _)))) (PA_add_zero_syn t))
  · exact Hyp.orIR (PA_lt_add_pos_syn (Hyp.hyp (Finset.mem_insert_self _ _)))

/-- `a < b ≤ c` gives `a < c`. -/
theorem PA_lt_of_lt_of_le_syn {a b c : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!a < !!b”) (h : Hyp PAm H (le b c)) :
    Hyp PAm H “!!a < !!c” := by
  refine Hyp.orE h ?_ ?_
  · exact PA_lt_congr_syn (PA_eq_refl_syn a) (Hyp.hyp (Finset.mem_insert_self _ _)) (l.wk (Finset.subset_insert _ _))
  · exact PA_lt_trans_syn (l.wk (Finset.subset_insert _ _)) (Hyp.hyp (Finset.mem_insert_self _ _))

theorem PA_le_trans_syn {a b c : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (le a b)) (h2 : Hyp PAm H (le b c)) :
    Hyp PAm H (le a c) := by
  refine Hyp.orE h1 ?_ ?_
  · refine Hyp.orE (h2.wk (Finset.subset_insert _ _)) ?_ ?_
    · exact Hyp.orIL (PA_eq_trans_syn (Hyp.hyp (by simp)) (Hyp.hyp (Finset.mem_insert_self _ _)))
    · exact Hyp.orIR (PA_lt_congr_syn (PA_eq_symm_syn (Hyp.hyp (by simp))) (PA_eq_refl_syn c)
        (Hyp.hyp (Finset.mem_insert_self _ _)))
  · exact Hyp.orIR (PA_lt_of_lt_of_le_syn (Hyp.hyp (Finset.mem_insert_self _ _)) (h2.wk (Finset.subset_insert _ _)))

/-- `t ≤ u → t·d ≤ u·d`. -/
theorem PA_mul_le_mul_syn {t u : SyntacticTerm ℒₒᵣ} (d : SyntacticTerm ℒₒᵣ) (h : Hyp PAm H (le t u)) :
    Hyp PAm H (le ‘!!t * !!d’ ‘!!u * !!d’) := by
  refine Hyp.orE h ?_ ?_
  · exact Hyp.orIL (PA_mul_congr_syn (Hyp.hyp (Finset.mem_insert_self _ _)) (PA_eq_refl_syn d))
  · refine Hyp.orE (PA_zero_le_syn d) ?_ ?_
    · refine Hyp.intro_use (fun e0 => Hyp.orIL ?_)
      have e := PA_eq_symm_syn e0
      exact PA_eq_trans_syn (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn t) e) (PA_mul_zero_syn t))
        (PA_eq_symm_syn (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn u) e) (PA_mul_zero_syn u)))
    · exact Hyp.orIR (PA_mul_lt_mul_syn (Hyp.hyp (by simp)) (Hyp.hyp (Finset.mem_insert_self _ _)))

/-- `t < u → t + 1 ≤ u`. -/
theorem PA_succ_le_le_syn {t u : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!t < !!u”) : Hyp PAm H (le ‘!!t + 1’ u) :=
  PA_succ_le_syn l

/-- `(q+1)·d = q·d + d`. -/
theorem PA_succ_mul_syn (q d : SyntacticTerm ℒₒᵣ) : Hyp PAm H “(!!q + 1) * !!d = !!q * !!d + !!d” :=
  PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_distr_syn _ _ _)
    (PA_add_congr_syn (PA_mul_comm_syn _ _) (PA_mul_one_syn _)))

/-- one direction of remainder uniqueness: `q₁ < q₂`, `r₁ < d` and `q₁d + r₁ = q₂d + r₂` is absurd. -/
theorem PA_divmod_lt_absurd {q1 q2 r1 r2 d : SyntacticTerm ℒₒᵣ} (lq : Hyp PAm H “!!q1 < !!q2”)
    (lr : Hyp PAm H “!!r1 < !!d”) (e : Hyp PAm H “!!q1 * !!d + !!r1 = !!q2 * !!d + !!r2”)
    {χ : Proposition ℒₒᵣ} : Hyp PAm H χ := by
  -- q1·d + r1 < q1·d + d = (q1+1)·d ≤ q2·d ≤ q2·d + r2
  have a1 : Hyp PAm H “!!q1 * !!d + !!r1 < (!!q1 + 1) * !!d” :=
    PA_lt_congr_syn (PA_add_comm_syn _ _) (PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_eq_symm_syn (PA_succ_mul_syn q1 d)))
      (PA_add_lt_add_syn _ lr)
  have a2 : Hyp PAm H (le ‘(!!q1 + 1) * !!d’ ‘!!q2 * !!d’) := PA_mul_le_mul_syn d (PA_succ_le_le_syn lq)
  have a3 := PA_lt_of_lt_of_le_syn (PA_lt_of_lt_of_le_syn a1 a2) (PA_le_add_syn ‘!!q2 * !!d’ r2)
  exact Hyp.absurd (PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn e) a3) (PA_lt_irrefl_syn _)

/-- **remainder uniqueness** (𝗣𝗔⁻): `r₁, r₂ < d`, `q₁d + r₁ = q₂d + r₂` ⊢ `q₁ = q₂ ∧ r₁ = r₂`. -/
theorem PA_divmod_unique_syn {q1 q2 r1 r2 d : SyntacticTerm ℒₒᵣ}
    (lr1 : Hyp PAm H “!!r1 < !!d”) (lr2 : Hyp PAm H “!!r2 < !!d”)
    (e : Hyp PAm H “!!q1 * !!d + !!r1 = !!q2 * !!d + !!r2”) :
    Hyp PAm H (“!!q1 = !!q2” ⋏ “!!r1 = !!r2”) := by
  have hq : Hyp PAm H “!!q1 = !!q2” := by
    refine Hyp.orE (PA_lt_tri_syn q1 q2) ?_ (Hyp.orE (Hyp.hyp (Finset.mem_insert_self _ _)) (Hyp.hyp (Finset.mem_insert_self _ _)) ?_)
    · exact PA_divmod_lt_absurd (Hyp.hyp (Finset.mem_insert_self _ _)) (lr1.wk (Finset.subset_insert _ _))
        (e.wk (Finset.subset_insert _ _))
    · exact PA_divmod_lt_absurd (Hyp.hyp (Finset.mem_insert_self _ _)) (lr2.wk (by intro x; simp; tauto))
        (PA_eq_symm_syn (e.wk (by intro x; simp; tauto)))
  refine Hyp.andI hq (PA_add_cancel_left_syn (v := ‘!!q1 * !!d’) ?_)
  exact PA_eq_trans_syn e (PA_add_congr_syn (PA_mul_congr_syn (PA_eq_symm_syn hq) (PA_eq_refl_syn d)) (PA_eq_refl_syn r2))

/-- `x < n + 1 → x ≤ n`. -/
theorem PA_lt_succ_le_syn {x n : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!x < !!n + 1”) : Hyp PAm H (le x n) := by
  refine Hyp.orE (PA_lt_tri_syn x n) (Hyp.orIR (Hyp.hyp (Finset.mem_insert_self _ _)))
    (Hyp.orE (Hyp.hyp (Finset.mem_insert_self _ _)) (Hyp.orIL (Hyp.hyp (Finset.mem_insert_self _ _))) ?_)
  have hnx : Hyp PAm (insert “!!n < !!x” (insert (“!!x = !!n” ⋎ “!!n < !!x”) H)) “!!n < !!x” :=
    Hyp.hyp (Finset.mem_insert_self _ _)
  have a := PA_lt_of_lt_of_le_syn (l.wk (by intro y; simp; tauto)) (PA_succ_le_le_syn hnx)
  exact Hyp.absurd a (PA_lt_irrefl_syn _)

/-- `a < b`, `b < n + 1` ⊢ `a < n`. -/
theorem PA_lt_lt_succ_syn {a b n : SyntacticTerm ℒₒᵣ} (l1 : Hyp PAm H “!!a < !!b”) (l2 : Hyp PAm H “!!b < !!n + 1”) :
    Hyp PAm H “!!a < !!n” := PA_lt_of_lt_of_le_syn l1 (PA_lt_succ_le_syn l2)

end Ord

section LNP

theorem _root_.PCNPStep2.Hyp.wkAs {T : ArithmeticTheory} {G H : Finset (Proposition ℒₒᵣ)} {p φ : Proposition ℒₒᵣ}
    (_ : Hyp T G p) (h : Hyp T H φ) (sub : H ⊆ G) : Hyp T G φ := h.wk sub

/-- `φ` read at the bound variable `#0` of a two-variable context (`#1` = the candidate minimum). -/
abbrev atX (φ : Semiformula ℒₒᵣ ℕ 1) : Semiformula ℒₒᵣ ℕ 2 := Rew.subst ![#0] ▹ φ

/-- `∀ x < z, ¬φ x` with `z = #0`. -/
abbrev belowNot (φ : Semiformula ℒₒᵣ ℕ 1) : Semiformula ℒₒᵣ ℕ 1 := ∀¹ (“#0 < #1” 🡒 ∼atX φ)

/-- the least-number conclusion `∃ z (φ z ∧ ∀ x < z, ¬φ x)`. -/
abbrev leastSent (φ : Semiformula ℒₒᵣ ℕ 1) : Proposition ℒₒᵣ := ∃¹ (φ ⋏ belowNot φ)

@[simp] lemma substq_atX {k : ℕ} (s : Semiterm ℒₒᵣ ℕ k) (φ : Semiformula ℒₒᵣ ℕ 1) :
    ((Rew.subst ![s]).q ▹ atX φ : Semiformula ℒₒᵣ ℕ (k + 1)) = Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ (k + 1))] ▹ φ := by
  have hc : (Rew.subst ![s]).q.comp (Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ 2)]) = Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ (k + 1))] := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => exact i.elim0
    · simp [Rew.comp_app]
  unfold atX; rw [← TransitiveRewriting.comp_app, hc]

@[simp] lemma subst_b0_id (φ : Semiformula ℒₒᵣ ℕ 1) : (Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ 1)] ▹ φ) = φ := by
  have hc : Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ 1)] = Rew.id := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases with
      | zero => simp
      | succ i => exact i.elim0
    · simp
  rw [hc]; simp

@[simp] lemma free_atX (φ : Semiformula ℒₒᵣ ℕ 1) : (Rew.free ▹ atX φ : Semiformula ℒₒᵣ ℕ 1) = Rew.shift ▹ φ := by
  have hc : Rew.free.comp (Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ 2)]) = (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1) := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => exact i.elim0
    · simp [Rew.comp_app]
  unfold atX; rw [← TransitiveRewriting.comp_app, hc]

@[simp] lemma shift_atX (φ : Semiformula ℒₒᵣ ℕ 1) : (Rew.shift ▹ atX φ : Semiformula ℒₒᵣ ℕ 2) = atX (Rew.shift ▹ φ) := by
  have hc : (Rew.shift : Rew ℒₒᵣ ℕ 2 ℕ 2).comp (Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ 2)]) =
      (Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ 2)]).comp Rew.shift := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => exact i.elim0
    · simp [Rew.comp_app]
  unfold atX; rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, hc]

@[simp] lemma shift_bShift_comm (n : SyntacticTerm ℒₒᵣ) : Rew.shift (Rew.bShift n) = Rew.bShift (Rew.shift n) := by
  have hc : (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1).comp Rew.bShift = Rew.bShift.comp Rew.shift := by
    refine Rew.ext _ _ (fun i => i.elim0) (fun x => ?_)
    simp [Rew.comp_app]
  rw [← Rew.comp_app Rew.shift Rew.bShift, hc, Rew.comp_app]

lemma subst_shift_bShift (n s : SyntacticTerm ℒₒᵣ) : (Rew.subst ![s]) (Rew.shift (Rew.bShift n)) = Rew.shift n := by
  have hc : (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1).comp Rew.bShift = Rew.bShift.comp Rew.shift := by
    refine Rew.ext _ _ (fun i => i.elim0) (fun x => ?_)
    simp [Rew.comp_app]
  rw [← Rew.comp_app Rew.shift Rew.bShift, hc, Rew.comp_app]; simp

lemma subst0_shsh (φ : Semiformula ℒₒᵣ ℕ 1) :
    ((Rew.shift ▹ Rew.shift ▹ φ : Semiformula ℒₒᵣ ℕ 1)/[&0] : Proposition ℒₒᵣ) = Rew.free ▹ (Rew.shift ▹ φ) := by
  show (Rew.subst ![&0] ▹ (Rew.shift ▹ Rew.shift ▹ φ : Semiformula ℒₒᵣ ℕ 1) : Proposition ℒₒᵣ) = _
  have hc : ((Rew.subst ![(&0 : SyntacticTerm ℒₒᵣ)]).comp (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1)).comp Rew.shift =
      (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0).comp Rew.shift := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ i => exact i.elim0
    · simp [Rew.comp_app]
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, hc]

theorem lnp_step_core (φ : Semiformula ℒₒᵣ ℕ 1) {Γ : Finset (Proposition ℒₒᵣ)} {x n : SyntacticTerm ℒₒᵣ}
    (hN : Hyp 𝗣𝗔 Γ (∀¹ (∼φ ⋎ (∃¹ ∼(“#0 < #1” 🡒 ∼atX φ)))))
    (hIH : Hyp 𝗣𝗔 Γ (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∼φ)))
    (hx : Hyp 𝗣𝗔 Γ “!!x < !!n + 1”) : Hyp 𝗣𝗔 Γ (∼φ/[x]) := by
  have h1 := Hyp.allE hN x
  simp at h1
  refine Hyp.orE h1 (Hyp.hyp (Finset.mem_insert_self _ _)) ?_
  refine Hyp.exE (Hyp.hyp (Finset.mem_insert_self _ _)) ?_
  simp
  refine Hyp.intro_use (fun hp => ?_)
  have hab := Hyp.conv (ψ := “&0 < !!(Rew.shift x)” ⋏ Rewriting.free φ) (by simp [Semiformula.imp_eq]) hp
  have hIH' := hp.wkAs (Hyp.shift hIH) (by intro y hy; simp at hy ⊢; tauto)
  have hx' := hp.wkAs (Hyp.shift hx) (by intro y hy; simp at hy ⊢; tauto)
  simp at hIH' hx'
  have h2 := Hyp.allE hIH' &0
  simp at h2
  have hlt := up2 (fun _ a b => PA_lt_lt_succ_syn a b) (Hyp.andL hab) hx'
  exact Hyp.absurd (Hyp.andR hab) (h2.mp hlt)


theorem PA_LNP_syn (φ : Semiformula ℒₒᵣ ℕ 1) {H : Finset (Proposition ℒₒᵣ)} (t : SyntacticTerm ℒₒᵣ)
    (h : Hyp 𝗣𝗔 H (φ/[t])) : Hyp 𝗣𝗔 H (leastSent φ) := by
  refine Hyp.cases (leastSent φ) (Hyp.hyp (Finset.mem_insert_self _ _)) ?_
  have hN : Hyp 𝗣𝗔 (insert (∼leastSent φ) H) (∼leastSent φ) := Hyp.hyp (Finset.mem_insert_self _ _)
  have hall : Hyp 𝗣𝗔 (insert (∼leastSent φ) H) (∀¹ belowNot φ) := by
    refine PA_ind_syn _ ?_ ?_
    · simp
      refine Hyp.allI ?_
      simp
      refine Hyp.impI ?_
      exact Hyp.absurd (Hyp.hyp (Finset.mem_insert_self _ _)) (up (PA_not_lt_zero_syn _))
    · refine Hyp.allI ?_
      simp
      refine Hyp.impI (Hyp.allI ?_)
      simp
      refine Hyp.impI ?_
      refine Hyp.conv (congrArg (∼·) (subst0_shsh φ)) (lnp_step_core (Rew.shift ▹ Rew.shift ▹ φ) (x := &0) (n := &1)
        (Hyp.hyp (by simp)) (Hyp.conv (φ := ∀¹ (“#0 < &1” 🡒 ∼(Rew.shift ▹ Rew.shift ▹ φ))) (by simp) (Hyp.hyp (by simp))) (Hyp.conv (by simp) (Hyp.hyp (Finset.mem_insert_self _ _))))
  have h1 := Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift t) + 1” 🡒 ∼φ)) (by simp) (Hyp.allE hall ‘!!t + 1’)
  have h2 := Hyp.conv (ψ := “!!t < !!t + 1” 🡒 ∼φ/[t]) (by simp) (Hyp.allE h1 t)
  exact Hyp.absurd (h.wk (Finset.subset_insert _ _)) (h2.mp (up (PA_lt_add_pos_syn PA_zero_lt_one_syn)))

end LNP

section Dvd
variable {H : Finset (Proposition ℒₒᵣ)}

/-- `d ∣ a` as `∃ q, a = q * d`, at any binder depth. -/
def dvdS {n : ℕ} (d a : Semiterm ℒₒᵣ ℕ n) : Semiformula ℒₒᵣ ℕ n := ∃¹ “!!(Rew.bShift a) = #0 * !!(Rew.bShift d)”

@[simp] lemma rew_dvdS {n m : ℕ} (ω : Rew ℒₒᵣ ℕ n ℕ m) (d a : Semiterm ℒₒᵣ ℕ n) :
    ω ▹ dvdS d a = dvdS (ω d) (ω a) := by
  simp [dvdS, Rew.q_comp_bShift_app]

/-- `d ∣ a` for free terms. -/
abbrev dvdF (d a : SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ := dvdS d a

lemma free_dvd_body (d a : SyntacticTerm ℒₒᵣ) :
    Rewriting.free (“!!(Rew.bShift a) = #0 * !!(Rew.bShift d)” : Semiproposition ℒₒᵣ 1) =
      “!!(Rew.shift a) = &0 * !!(Rew.shift d)” := by simp

@[simp] lemma shift_dvdF (d a : SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (dvdF d a) = dvdF (Rew.shift d) (Rew.shift a) := by
  show Rew.shift ▹ dvdS d a = _
  rw [rew_dvdS]

theorem PA_dvd_intro {d a : SyntacticTerm ℒₒᵣ} (q : SyntacticTerm ℒₒᵣ) (e : Hyp PAm H “!!a = !!q * !!d”) :
    Hyp PAm H (dvdF d a) := Hyp.exI q (Hyp.conv (by simp [dvdS]) e)

theorem PA_dvd_elim {d a : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (h : Hyp PAm H (dvdF d a))
    (k : Hyp PAm (insert “!!(Rew.shift a) = &0 * !!(Rew.shift d)” (H.image Rewriting.shift))
          “!!(Rew.shift a) = &0 * !!(Rew.shift d)” →
        (∀ {ψ}, Hyp PAm H ψ → Hyp PAm (insert “!!(Rew.shift a) = &0 * !!(Rew.shift d)” (H.image Rewriting.shift))
          (Rewriting.shift ψ)) →
        Hyp PAm (insert “!!(Rew.shift a) = &0 * !!(Rew.shift d)” (H.image Rewriting.shift)) (Rewriting.shift χ)) :
    Hyp PAm H χ :=
  Hyp.exE (φ := “!!(Rew.bShift a) = #0 * !!(Rew.bShift d)”) h (by
    rw [free_dvd_body]
    exact k (Hyp.hyp (Finset.mem_insert_self _ _)) (fun h' => (Hyp.shift h').wk (Finset.subset_insert _ _)))

theorem PA_dvd_refl_syn (d : SyntacticTerm ℒₒᵣ) : Hyp PAm H (dvdF d d) :=
  PA_dvd_intro ‘1’ (PA_eq_symm_syn (PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_mul_one_syn _)))

theorem PA_dvd_mul_left_syn {d a : SyntacticTerm ℒₒᵣ} (c : SyntacticTerm ℒₒᵣ) (h : Hyp PAm H (dvdF d a)) :
    Hyp PAm H (dvdF d ‘!!c * !!a’) := by
  refine PA_dvd_elim h (fun e _ => ?_)
  simp only [shift_dvdF]
  refine PA_dvd_intro ‘!!(Rew.shift c) * &0’ ?_
  exact Hyp.conv (by simp) (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn (Rew.shift c)) e)
    (PA_eq_symm_syn (PA_mul_assoc_syn _ _ _)))

theorem PA_dvd_trans_syn {d e f : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (dvdF d e)) (h2 : Hyp PAm H (dvdF e f)) :
    Hyp PAm H (dvdF d f) := by
  refine PA_dvd_elim h2 (fun e2 sh => ?_)
  refine PA_dvd_elim (Hyp.conv (shift_dvdF _ _) (sh h1)) (fun e1 sh' => ?_)
  have e2' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift f)) = &1 * !!(Rew.shift (Rew.shift e))”) (by simp) (sh' e2)
  simp only [shift_dvdF]
  refine PA_dvd_intro ‘&1 * &0’ ?_
  exact Hyp.conv (by simp) (PA_eq_trans_syn e2' (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn &1) e1)
    (PA_eq_symm_syn (PA_mul_assoc_syn _ _ _))))

theorem PA_dvd_of_zero_syn {d b : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!b = 0”) : Hyp PAm H (dvdF d b) :=
  PA_dvd_intro ‘0’ (PA_eq_trans_syn e (PA_eq_symm_syn (PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_mul_zero_syn _))))

/-- `a + b = a → b = 0`. -/
theorem PA_add_eq_self_syn {a b : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!a + !!b = !!a”) : Hyp PAm H “!!b = 0” :=
  PA_add_cancel_left_syn (PA_eq_trans_syn e (PA_eq_symm_syn (PA_add_zero_syn a)))

/-- equational core of cancellation: `a = q₁d`, `a + b = q₂d` ⊢ `d ∣ b`. -/
theorem PA_dvd_cancel_core {a b d q1 q2 : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!a = !!q1 * !!d”)
    (e2 : Hyp PAm H “!!a + !!b = !!q2 * !!d”) : Hyp PAm H (dvdF d b) := by
  refine Hyp.orE (PA_zero_le_syn d) ?_ ?_
  · refine Hyp.intro_use (fun hd => ?_)
    have d0 := PA_eq_symm_syn hd
    have a0 : Hyp PAm _ “!!a = 0” := PA_eq_trans_syn (e1.wk (Finset.subset_insert _ _))
      (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn q1) d0) (PA_mul_zero_syn q1))
    have ab0 : Hyp PAm _ “!!a + !!b = 0” := PA_eq_trans_syn (e2.wk (Finset.subset_insert _ _))
      (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn q2) d0) (PA_mul_zero_syn q2))
    refine PA_dvd_of_zero_syn (PA_add_eq_self_syn (a := ‘0’) ?_)
    exact PA_eq_trans_syn (PA_add_congr_syn (PA_eq_symm_syn a0) (PA_eq_refl_syn b)) ab0
  · refine Hyp.intro_use (fun hd => ?_)
    have e1' := e1.wk (Finset.subset_insert “0 < !!d” _)
    have e2' := e2.wk (Finset.subset_insert “0 < !!d” _)
    refine Hyp.orE (PA_lt_tri_syn q1 q2) ?_ (Hyp.orE (Hyp.hyp (Finset.mem_insert_self _ _)) ?_ ?_)
    · refine Hyp.intro_use (fun hl => ?_)
      refine Hyp.exE (PA_add_eq_of_lt_syn hl) ?_
      simp only [shift_dvdF]
      refine Hyp.intro_use (fun hz => ?_)
      have hz' := Hyp.andR (Hyp.conv (ψ := “&0 < !!(Rew.shift q2) + 1” ⋏ “!!(Rew.shift q1) + &0 = !!(Rew.shift q2)”)
        (by simp) hz)
      have e1s := Hyp.conv (ψ := “!!(Rew.shift a) = !!(Rew.shift q1) * !!(Rew.shift d)”) (by simp)
        (hz.wkAs (Hyp.shift e1) (by intro y hy; simp at hy ⊢; tauto))
      have e2s := Hyp.conv (ψ := “!!(Rew.shift a) + !!(Rew.shift b) = !!(Rew.shift q2) * !!(Rew.shift d)”) (by simp)
        (hz.wkAs (Hyp.shift e2) (by intro y hy; simp at hy ⊢; tauto))
      refine PA_dvd_intro ‘&0’ (PA_add_cancel_left_syn (v := Rew.shift a) ?_)
      -- a + b = q2 d = (q1 + z) d = q1 d + z d = a + z d
      refine PA_eq_trans_syn e2s (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_symm_syn hz') (PA_eq_refl_syn _)) ?_)
      refine PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_distr_syn _ _ _) ?_)
      exact PA_add_congr_syn (PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_symm_syn e1s)) (PA_mul_comm_syn _ _)
    · refine Hyp.intro_use (fun hq => ?_)
      refine PA_dvd_of_zero_syn (PA_add_eq_self_syn (a := a) ?_)
      exact PA_eq_trans_syn (e2'.wk (by intro x; simp; tauto)) (PA_eq_symm_syn (PA_eq_trans_syn (e1'.wk (by intro x; simp; tauto))
        (PA_mul_congr_syn hq (PA_eq_refl_syn d))))
    · refine Hyp.intro_use (fun hl => ?_)
      have l1 := PA_mul_lt_mul_syn hl (hd.wk (by intro x; simp; tauto))
      have l2 : Hyp PAm _ “!!a + !!b < !!a” := PA_lt_congr_syn (PA_eq_symm_syn (e2'.wk (by intro x; simp; tauto)))
        (PA_eq_symm_syn (e1'.wk (by intro x; simp; tauto))) l1
      exact Hyp.absurd (PA_lt_of_lt_of_le_syn l2 (PA_le_add_syn a b)) (PA_lt_irrefl_syn _)

theorem PA_dvd_cancel_syn {d a b : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (dvdF d a)) (h2 : Hyp PAm H (dvdF d ‘!!a + !!b’)) :
    Hyp PAm H (dvdF d b) := by
  refine PA_dvd_elim h2 (fun e2 sh => ?_)
  refine PA_dvd_elim (Hyp.conv (shift_dvdF _ _) (sh h1)) (fun e1 sh' => ?_)
  have e2' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift a)) + !!(Rew.shift (Rew.shift b)) = &1 * !!(Rew.shift (Rew.shift d))”)
    (by simp) (sh' e2)
  simp only [shift_dvdF]
  exact PA_dvd_cancel_core e1 e2'

theorem PA_le_congr_syn {a b a' b' : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!a = !!a'”) (e2 : Hyp PAm H “!!b = !!b'”)
    (h : Hyp PAm H (le a b)) : Hyp PAm H (le a' b') := by
  refine Hyp.orE h ?_ ?_
  · refine Hyp.intro_use (fun x => Hyp.orIL ?_)
    exact PA_eq_trans_syn (PA_eq_symm_syn (e1.wk (Finset.subset_insert _ _))) (PA_eq_trans_syn x (e2.wk (Finset.subset_insert _ _)))
  · refine Hyp.intro_use (fun x => Hyp.orIR ?_)
    exact PA_lt_congr_syn (e1.wk (Finset.subset_insert _ _)) (e2.wk (Finset.subset_insert _ _)) x

theorem PA_one_mul_syn (t : SyntacticTerm ℒₒᵣ) : Hyp PAm H “1 * !!t = !!t” :=
  PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_mul_one_syn _)

theorem PA_zero_mul_syn (t : SyntacticTerm ℒₒᵣ) : Hyp PAm H “0 * !!t = 0” :=
  PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_mul_zero_syn _)

/-- `1 = q·d ⊢ d = 1`. -/
theorem PA_eq_one_of_mul_syn {q d : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “1 = !!q * !!d”) : Hyp PAm H “!!d = 1” := by
  refine Hyp.orE (PA_zero_le_syn d) ?_ ?_
  · refine Hyp.intro_use (fun hd => ?_)
    have e0 : Hyp PAm _ “1 = 0” := PA_eq_trans_syn (e.wk (Finset.subset_insert _ _))
      (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn q) (PA_eq_symm_syn hd)) (PA_mul_zero_syn q))
    exact Hyp.absurd (PA_lt_congr_syn (PA_eq_refl_syn _) e0 PA_zero_lt_one_syn) (PA_lt_irrefl_syn _)
  · refine Hyp.intro_use (fun hd => ?_)
    refine Hyp.orE (PA_one_le_syn hd) (Hyp.intro_use (fun x => PA_eq_symm_syn x)) ?_
    refine Hyp.intro_use (fun h1d => ?_)
    have e' := e.wk (show H ⊆ insert “1 < !!d” (insert “0 < !!d” H) by intro x; simp; tauto)
    refine Hyp.orE (PA_zero_le_syn q) ?_ ?_
    · refine Hyp.intro_use (fun hq => ?_)
      have e0 : Hyp PAm _ “1 = 0” := PA_eq_trans_syn (e'.wk (Finset.subset_insert _ _))
        (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_symm_syn hq) (PA_eq_refl_syn d)) (PA_zero_mul_syn d))
      exact Hyp.absurd (PA_lt_congr_syn (PA_eq_refl_syn _) e0 PA_zero_lt_one_syn) (PA_lt_irrefl_syn _)
    · refine Hyp.intro_use (fun hq => ?_)
      have l1 : Hyp PAm _ (le ‘1’ q) := PA_one_le_syn hq
      have l2 := PA_le_congr_syn (PA_one_mul_syn d) (PA_eq_symm_syn (e'.wk (Finset.subset_insert _ _))) (PA_mul_le_mul_syn d l1)
      exact Hyp.absurd (PA_lt_of_lt_of_le_syn (h1d.wk (Finset.subset_insert _ _)) l2) (PA_lt_irrefl_syn _)

theorem PA_dvd_one_syn {d : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (dvdF d ‘1’)) : Hyp PAm H “!!d = 1” := by
  refine PA_dvd_elim h (fun e _ => ?_)
  exact Hyp.conv (by simp) (PA_eq_one_of_mul_syn (q := &0) (d := Rew.shift d) (Hyp.conv (by simp) e))

theorem PA_dvd_congr_syn {d a a' : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!a = !!a'”) (h : Hyp PAm H (dvdF d a)) :
    Hyp PAm H (dvdF d a') := by
  refine PA_dvd_elim h (fun e1 sh => ?_)
  simp only [shift_dvdF]
  refine PA_dvd_intro ‘&0’ (PA_eq_trans_syn (PA_eq_symm_syn (Hyp.conv (by simp) (sh e))) e1)

/-- `(P+k)(Pm+1) = P((P+k)m+1) + k`. -/
theorem PA_moduli_ident_syn (P k m : SyntacticTerm ℒₒᵣ) :
    Hyp PAm H “(!!P + !!k) * (!!P * !!m + 1) = !!P * ((!!P + !!k) * !!m + 1) + !!k” := by
  have hX : Hyp PAm H “(!!P + !!k) * (!!P * !!m) = !!P * ((!!P + !!k) * !!m)” :=
    PA_eq_trans_syn (PA_eq_symm_syn (PA_mul_assoc_syn _ _ _))
      (PA_eq_trans_syn (PA_mul_congr_syn (PA_mul_comm_syn _ _) (PA_eq_refl_syn m)) (PA_mul_assoc_syn _ _ _))
  refine PA_eq_trans_syn (PA_distr_syn _ _ _) ?_
  refine PA_eq_trans_syn (PA_add_congr_syn hX (PA_mul_one_syn _)) ?_
  refine PA_eq_trans_syn (PA_eq_symm_syn (PA_add_assoc_syn _ _ _)) ?_
  refine PA_add_congr_syn ?_ (PA_eq_refl_syn k)
  exact PA_eq_symm_syn (PA_eq_trans_syn (PA_distr_syn _ _ _) (PA_add_congr_syn (PA_eq_refl_syn _) (PA_mul_one_syn _)))

/-- **pairwise coprimality of β-moduli** (divisor form, 𝗣𝗔⁻): if `k ∣ m`, every common divisor of
`P·m+1` and `(P+k)·m+1` is `1`. With `P = i+1`, `P+k = j+1` this is the moduli `1+(i+1)m`, `1+(j+1)m`. -/
theorem PA_moduli_coprime_syn {x m P k : SyntacticTerm ℒₒᵣ} (hk : Hyp PAm H (dvdF k m))
    (hA : Hyp PAm H (dvdF x ‘!!P * !!m + 1’)) (hB : Hyp PAm H (dvdF x ‘(!!P + !!k) * !!m + 1’)) :
    Hyp PAm H “!!x = 1” := by
  have hQA := PA_dvd_mul_left_syn ‘!!P + !!k’ hA
  have hPB := PA_dvd_mul_left_syn P hB
  have hQA' := PA_dvd_congr_syn (PA_moduli_ident_syn P k m) hQA
  have hxk := PA_dvd_cancel_syn hPB hQA'
  have hxm := PA_dvd_trans_syn hxk hk
  have hxPm := PA_dvd_mul_left_syn P hxm
  exact PA_dvd_one_syn (PA_dvd_cancel_syn hxPm hA)

theorem PA_zero_lt_succ_syn (n : SyntacticTerm ℒₒᵣ) : Hyp PAm H “0 < !!n + 1” := by
  have l : Hyp PAm H “!!n < !!n + 1” := PA_lt_add_pos_syn PA_zero_lt_one_syn
  refine Hyp.orE (PA_zero_le_syn n) ?_ ?_
  · refine Hyp.intro_use (fun e => ?_)
    exact PA_lt_congr_syn (PA_eq_symm_syn e) (PA_eq_refl_syn _) (l.wk (Finset.subset_insert _ _))
  · refine Hyp.intro_use (fun h => ?_)
    exact PA_lt_trans_syn h (l.wk (Finset.subset_insert _ _))

theorem PA_pos_mul_succ_syn {m : SyntacticTerm ℒₒᵣ} (n : SyntacticTerm ℒₒᵣ) (h : Hyp PAm H “0 < !!m”) :
    Hyp PAm H “0 < (!!n + 1) * !!m” :=
  PA_lt_congr_syn (PA_zero_mul_syn _) (PA_mul_comm_syn _ _) (PA_mul_lt_mul_syn h (PA_zero_lt_succ_syn n))

/-- step core of the common-multiple induction. -/
theorem PA_cm_step_core {n m k : SyntacticTerm ℒₒᵣ}
    (ih : Hyp PAm H (∀¹ (“#0 < !!(Rew.bShift n) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 (Rew.bShift m)))))
    (hk : Hyp PAm H “!!k < (!!n + 1) + 1”) : Hyp PAm H (“!!k = 0” ⋎ dvdF k ‘(!!n + 1) * !!m’) := by
  refine Hyp.orE (PA_lt_succ_le_syn hk) ?_ ?_
  · refine Hyp.intro_use (fun e => Hyp.orIR ?_)
    exact PA_dvd_intro m (PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_mul_congr_syn (PA_eq_refl_syn m) (PA_eq_symm_syn e)))
  · refine Hyp.intro_use (fun l => ?_)
    have i1 := Hyp.conv (ψ := “!!k < !!n + 1” 🡒 (“!!k = 0” ⋎ dvdF k m)) (by simp)
      (Hyp.allE (l.wkAs ih (Finset.subset_insert _ _)) k)
    refine Hyp.orE (i1.mp l) (Hyp.orIL (Hyp.hyp (Finset.mem_insert_self _ _))) ?_
    refine Hyp.intro_use (fun d => Hyp.orIR ?_)
    exact PA_dvd_mul_left_syn _ d

theorem PA_lt_one_or_syn {k : SyntacticTerm ℒₒᵣ} (χ : Proposition ℒₒᵣ) (hk : Hyp PAm H “!!k < 0 + 1”) :
    Hyp PAm H (“!!k = 0” ⋎ χ) := by
  refine Hyp.orE (PA_lt_succ_le_syn hk) (Hyp.orIL (Hyp.hyp (Finset.mem_insert_self _ _))) ?_
  exact Hyp.absurd (Hyp.hyp (Finset.mem_insert_self _ _)) (PA_not_lt_zero_syn _)

end Dvd

section CM

/-- `∃ m > 0, ∀ k < n + 1, k = 0 ∨ k ∣ m` with `n = #0`. -/
def cmφ : Semiformula ℒₒᵣ ℕ 1 := ∃¹ (“0 < #0” ⋏ (∀¹ (“#0 < #2 + 1” 🡒 (“#0 = 0” ⋎ dvdS (#0) (#1)))))

theorem PA_common_multiple_syn {H : Finset (Proposition ℒₒᵣ)} : Hyp 𝗣𝗔 H (∀¹ cmφ) := by
  refine PA_ind_syn _ ?_ ?_
  · simp [cmφ]
    refine Hyp.exI ‘1’ ?_
    simp
    refine Hyp.andI (up PA_zero_lt_one_syn) (Hyp.allI ?_)
    simp
    refine Hyp.impI ?_
    exact up1 (fun _ a => PA_lt_one_or_syn _ a) (Hyp.hyp (Finset.mem_insert_self _ _))
  · refine Hyp.allI ?_
    simp [cmφ]
    refine Hyp.impI ?_
    refine Hyp.exE (Hyp.hyp (Finset.mem_insert_self _ _)) ?_
    simp
    refine Hyp.intro_use (fun hm => ?_)
    refine Hyp.exI ‘(&1 + 1) * &0’ ?_
    simp
    refine Hyp.andI (up1 (fun _ a => PA_pos_mul_succ_syn &1 a) (Hyp.andL hm)) (Hyp.allI ?_)
    simp
    refine Hyp.impI ?_
    refine Hyp.intro_use (fun hk => ?_)
    have ih := hk.wkAs (Hyp.shift (Hyp.andR hm)) (by intro y hy; simp at hy ⊢; tauto)
    have ih' := Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift &2) + 1” 🡒 (“#0 = 0” ⋎ dvdS (#0) (Rew.bShift &1)))) (by simp) ih
    exact Hyp.conv (by simp) (up2 (fun _ a b => PA_cm_step_core (n := &2) (m := &1) (k := &0) a b) ih' (Hyp.conv (by simp) hk))

end CM

end PCNPStep2.CU
