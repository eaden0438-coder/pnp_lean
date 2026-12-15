import Audit.PARec

/-! # the recursion equations of `cPrec` in 𝗣𝗔 (syntactic LK2):
decoding `G(Z) = 1` back into step facts, agreement of codes by induction on `i`, and
`cPrec(0,w) = f(w)`, `cPrec(y+1,w) = g(y, cPrec(y,w), w)`. -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)

namespace PCNPStep2.CU
open PCNPStep2.Pin

section PairSurj
variable {H : Finset (Proposition ℒₒᵣ)}

theorem pairS_intro1 {Z U1 U2 : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!U1 < !!U2”) (e : Hyp PAm H “!!Z = !!U2 * !!U2 + !!U1”) :
    Hyp PAm H (pairS Z U1 U2) := Hyp.orIL (Hyp.andI l e)

theorem pairS_intro2 {Z U1 U2 : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H (∼“!!U1 < !!U2”)) (e : Hyp PAm H “!!Z = (!!U1 * !!U1 + !!U1) + !!U2”) :
    Hyp PAm H (pairS Z U1 U2) := Hyp.orIR (Hyp.andI l e)

theorem pairS_ex {Z U1 U2 : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (pairS Z U1 U2)) :
    Hyp PAm H (∃¹ ∃¹ pairS (Rew.bShift (Rew.bShift Z)) #1 #0) :=
  Hyp.exI U1 (Hyp.exI U2 (Hyp.conv (by simp [pairS, rewAux_app]) h))

/-- `pair(a, b) + 1` is again a pair. -/
theorem pairS_succ {Z a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (pairS Z a b)) :
    Hyp PAm H (∃¹ ∃¹ pairS (Rew.bShift (Rew.bShift ‘!!Z + 1’)) #1 #0) := by
  refine Hyp.orE h ?_ ?_
  · refine Hyp.intro_use (fun c => ?_)
    have e1 : Hyp PAm _ “!!Z + 1 = !!b * !!b + (!!a + 1)” :=
      PA_eq_trans_syn (PA_add_congr_syn c.andR (PA_eq_refl_syn _)) (PA_add_assoc_syn _ _ _)
    refine Hyp.orE (PA_succ_le_syn c.andL) ?_ ?_
    · refine Hyp.intro_use (fun e => pairS_ex (U1 := b) (U2 := ‘0’) (pairS_intro2 (PA_not_lt_zero_syn _) ?_))
      exact PA_eq_trans_syn (Hyp.wkAs' e1 e) (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) e) (PA_eq_symm_syn (PA_add_zero_syn _)))
    · exact Hyp.intro_use (fun l => pairS_ex (pairS_intro1 l (Hyp.wkAs' e1 l)))
  · refine Hyp.intro_use (fun c => ?_)
    have e1 : Hyp PAm _ “!!Z + 1 = (!!a * !!a + !!a) + (!!b + 1)” :=
      PA_eq_trans_syn (PA_add_congr_syn c.andR (PA_eq_refl_syn _)) (PA_add_assoc_syn _ _ _)
    refine Hyp.orE (PA_le_of_not_lt_syn c.andL) ?_ ?_
    · -- b = a
      refine Hyp.intro_use (fun e => pairS_ex (U1 := ‘0’) (U2 := ‘!!a + 1’) (pairS_intro1 (PA_zero_lt_succ_syn _) ?_))
      have e2 : Hyp PAm _ “!!b + 1 = !!a + 1” := PA_add_congr_syn e (PA_eq_refl_syn _)
      exact PA_eq_trans_syn (Hyp.wkAs' e1 e) (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) e2)
        (PA_eq_trans_syn (PA_eq_symm_syn (PA_sq_succ_syn a)) (PA_eq_symm_syn (PA_add_zero_syn _))))
    · -- a < b is false, b < a
      refine Hyp.intro_use (fun l => pairS_ex (U1 := a) (U2 := ‘!!b + 1’) (pairS_intro2 ?_ (Hyp.wkAs' e1 l)))
      refine Hyp.notI (Hyp.intro_use (fun l2 => ?_))
      have hab := PA_lt_succ_le_syn l2
      exact Hyp.absurd (PA_lt_of_le_of_lt_syn hab (Hyp.wkAs' l l2)) (PA_lt_irrefl_syn _)

/-- **every number is a pair** (𝗣𝗔 induction). -/
theorem PA_pairS_surj (Z : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (∃¹ ∃¹ pairS (Rew.bShift (Rew.bShift Z)) #1 #0) := by
  have hall : Hyp 𝗣𝗔 H (∀¹ (∃¹ ∃¹ pairS #2 #1 #0)) := by
    refine PA_ind_syn _ ?_ ?_
    · refine Hyp.conv (φ := ∃¹ ∃¹ pairS (Rew.bShift (Rew.bShift ‘0’)) #1 #0) (by simp [pairS]) ?_
      refine up (pairS_ex (U1 := ‘0’) (U2 := ‘0’) (pairS_intro2 (PA_lt_irrefl_syn _) ?_))
      exact PA_eq_symm_syn (PA_eq_trans_syn (PA_add_zero_syn _) (PA_eq_trans_syn (PA_add_zero_syn _) (PA_zero_mul_syn _)))
    · refine Hyp.allI (Hyp.conv (φ := (∃¹ ∃¹ pairS (Rew.bShift (Rew.bShift &0)) #1 #0) 🡒 ∃¹ ∃¹ pairS (Rew.bShift (Rew.bShift ‘&0 + 1’)) #1 #0)
        (by simp [pairS]) ?_)
      refine Hyp.impI (Hyp.intro_use (fun h => ?_))
      refine Hyp.exK h (fun {H1} s1 a => ?_)
      have a' := Hyp.conv (ψ := ∃¹ pairS (Rew.bShift (Rew.shift &0)) (Rew.bShift &0) #0) (by simp [pairS]) a
      refine Hyp.exK a' (fun {H2} s2 b => ?_)
      have b' := Hyp.conv (ψ := pairS (Rew.shift (Rew.shift &0)) &1 &0) (by simp [pairS]) b
      exact Hyp.conv (by unfold Rewriting.shift; simp [pairS]) (up1 (fun _ x => pairS_succ x) b')
  exact Hyp.conv (by simp [pairS]) (Hyp.allE hall Z)

end PairSurj

section RfindE
variable {k : ℕ} {H : Finset (Proposition ℒₒᵣ)}

/-- `rfind` elimination below the returned value: every `i < y` has a nonzero value. -/
theorem ev_rfind_below {T : ArithmeticTheory} {c : Code (k + 1)} {y i : SyntacticTerm ℒₒᵣ} {v : Fin k → SyntacticTerm ℒₒᵣ}
    (h : Hyp T H (EvF (Code.rfind c) y v)) (l : Hyp T H “!!i < !!y”) :
    Hyp T H (∃¹ (∼“#0 = 0” ⋏ evB c (i :> v))) := by
  unfold EvF at h; simp only [codeAux, LogicalConnective.HomClass.map_and] at h
  have h2 := h.andR
  simp only [Rewriting.smul_ball, ball, Rewriting.app_all] at h2
  have h3 := Hyp.allE h2 i
  refine (Hyp.conv ?_ h3).mp l
  simp [evB, evS, rew_bind0]
  refine congrArg (fun τ => (Rewriting.app (Rew.bind ![] τ)) (codeAux c)) (funext fun x => ?_)
  refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

end RfindE

section Decode
variable {n : ℕ} {H : Finset (Proposition ℒₒᵣ)}

/-- the first factor of `G`. -/
abbrev cGA (cf : Code n) : Code (n + 2) := cEq (cBeta (Code.proj 0) (Code.zero _)) (cf.comp fun j => Code.proj j.succ.succ)
/-- the second factor of `G`. -/
abbrev cGB (cg : Code (n + 2)) : Code (n + 2) := cEq (cBad cg).rfind (Code.proj 1)

lemma cG_eq (cf : Code n) (cg : Code (n + 2)) : cG cf cg = cMul (cGA cf) (cGB cg) := rfl

/-- `cNot G = 0` forces both factors of `G` to be nonzero. -/
theorem G_factors_nz {cf : Code n} {cg : Code (n + 2)} {V : Fin (n + 2) → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hz : Hyp PAm H (EvF (cNot (cG cf cg)) ‘0’ V)) (hA : Hyp PAm H (EvF (cGA cf) a V)) (hB : Hyp PAm H (EvF (cGB cg) b V)) :
    Hyp PAm H (∼“!!a = 0” ⋏ ∼“!!b = 0”) := by
  have g : Hyp PAm H (EvF (cG cf cg) ‘!!a * !!b’ V) := by rw [cG_eq]; exact ev_cMul hA hB (PA_eq_refl_syn _)
  refine Hyp.cases “!!a * !!b = 0” ?_ ?_
  · refine Hyp.intro_use (fun e => ?_)
    have h1 := ev_cEq_t (Hyp.wkAs' g e) (ev_zero V) e
    have u := ev_uniq (cNot (cG cf cg)) (fun j => PA_eq_refl_syn _) (Hyp.wkAs' hz e) h1
    exact Hyp.absurd (PA_eq_symm_syn u) PA_ne_one_zero
  · refine Hyp.intro_use (fun nz => Hyp.andI ?_ ?_)
    · exact Hyp.notI (Hyp.intro_use (fun ea => Hyp.absurd
        (PA_eq_trans_syn (PA_mul_congr_syn ea (PA_eq_refl_syn b)) (PA_zero_mul_syn b)) (Hyp.wkAs' nz ea)))
    · exact Hyp.notI (Hyp.intro_use (fun eb => Hyp.absurd
        (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn a) eb) (PA_mul_zero_syn a)) (Hyp.wkAs' nz eb)))

/-- first factor nonzero ⇒ `β(Z, 0) = f(w)`. -/
theorem GA_eq {cf : Code n} {Z y z m s0 fv a : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hp : Hyp PAm H (pairS Z z m)) (hr0 : Hyp PAm H (remS z (βmod m ‘0’) s0)) (hfv : Hyp PAm H (EvF cf fv w))
    (hA : Hyp PAm H (EvF (cGA cf) a (Z :> y :> w))) (ha : Hyp PAm H (∼“!!a = 0”)) : Hyp PAm H “!!s0 = !!fv” := by
  refine Hyp.cases “!!s0 = !!fv” (Hyp.hyp (Finset.mem_insert_self _ _)) (Hyp.intro_use (fun ne => ?_))
  have u := unp_of_pairS (by simpa using ev_proj (H := insert (∼“!!s0 = !!fv”) H) (Z :> y :> w) 0) (Hyp.wkAs' hp ne)
  have b0 := ev_cBeta_rem u.andL u.andR (ev_zero _) (Hyp.wkAs' hr0 ne)
  have cfc := ev_comp cf (fun j => Code.proj j.succ.succ) w
    (fun j => by simpa using ev_proj (H := insert (∼“!!s0 = !!fv”) H) (Z :> y :> w) j.succ.succ) (Hyp.wkAs' hfv ne)
  have a0 := ev_cEq_f b0 cfc ne
  exact Hyp.absurd (ev_uniq (cGA cf) (fun j => PA_eq_refl_syn _) (Hyp.wkAs' hA ne) a0) (Hyp.wkAs' ha ne)

/-- second factor nonzero ⇒ `rfind bad = y`. -/
theorem GB_eq {cg : Code (n + 2)} {V : Fin (n + 2) → SyntacticTerm ℒₒᵣ} {r b : SyntacticTerm ℒₒᵣ}
    (hB : Hyp PAm H (EvF (cGB cg) b V)) (hb : Hyp PAm H (∼“!!b = 0”)) (hr : Hyp PAm H (EvF (cBad cg).rfind r V)) :
    Hyp PAm H “!!r = !!(V 1)” := by
  refine Hyp.cases “!!r = !!(V 1)” (Hyp.hyp (Finset.mem_insert_self _ _)) (Hyp.intro_use (fun ne => ?_))
  have b0 := ev_cEq_f (Hyp.wkAs' hr ne) (ev_proj V 1) ne
  exact Hyp.absurd (ev_uniq (cGB cg) (fun j => PA_eq_refl_syn _) (Hyp.wkAs' hB ne) b0) (Hyp.wkAs' hb ne)

/-- a nonzero mismatch test below `y` ⇒ the step equation holds there. -/
theorem bad_step_eq {cg : Code (n + 2)} {i Z y z m s0 s1 t x : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (l : Hyp PAm H “!!i < !!y”) (hp : Hyp PAm H (pairS Z z m))
    (hx : Hyp PAm H (EvF (cBad cg) x (i :> Z :> y :> w))) (hxn : Hyp PAm H (∼“!!x = 0”))
    (r0 : Hyp PAm H (remS z (βmod m i) s0)) (r1 : Hyp PAm H (remS z (βmod m ‘!!i + 1’) s1))
    (ht : Hyp PAm H (EvF cg t (i :> s0 :> w))) : Hyp PAm H “!!s1 = !!t” := by
  refine Hyp.cases “!!s1 = !!t” (Hyp.hyp (Finset.mem_insert_self _ _)) (Hyp.intro_use (fun ne => ?_))
  have hb0 : Hyp PAm (insert (∼“!!s1 = !!t”) H) (EvF (cBad cg) ‘0’ (i :> Z :> y :> w)) := by
    unfold cBad
    have p0 : Hyp PAm (insert (∼“!!s1 = !!t”) H) (EvF (Code.proj 0) i (i :> Z :> y :> w)) := by simpa using ev_proj (i :> Z :> y :> w) 0
    have p2 : Hyp PAm (insert (∼“!!s1 = !!t”) H) (EvF (Code.proj 2) y (i :> Z :> y :> w)) := by simpa using ev_proj (i :> Z :> y :> w) 2
    have u := unp_of_pairS (by simpa using ev_proj (H := insert (∼“!!s1 = !!t”) H) (i :> Z :> y :> w) 1) (Hyp.wkAs' hp ne)
    have b1 := ev_cBeta_rem u.andL u.andR (ev_cAdd p0 (ev_one _) (PA_eq_refl_syn _)) (Hyp.wkAs' r1 ne)
    have b0 := ev_cBeta_rem u.andL u.andR p0 (Hyp.wkAs' r0 ne)
    have cc := ev_comp cg (Matrix.vecCons (Code.proj 0) (Matrix.vecCons (cBeta (Code.proj 1) (Code.proj 0))
        (fun j => Code.proj j.succ.succ.succ))) (i :> s0 :> w) (fun j => by
          cases j using Fin.cases with
          | zero => simpa using p0
          | succ j =>
            cases j using Fin.cases with
            | zero => simpa using b0
            | succ j => simpa using ev_proj (H := insert (∼“!!s1 = !!t”) H) (i :> Z :> y :> w) j.succ.succ.succ) (Hyp.wkAs' ht ne)
    exact ev_cMul (ev_cLt_t p0 p2 (Hyp.wkAs' l ne)) (ev_cEq_f b1 cc ne) (PA_eq_symm_syn (PA_mul_zero_syn ‘1’))
  exact Hyp.absurd (ev_uniq (cBad cg) (fun j => PA_eq_refl_syn _) (Hyp.wkAs' hx ne) hb0) (Hyp.wkAs' hxn ne)

theorem tot_cGA {cf : Code n} (hf : TotP cf) : TotP (cGA cf) :=
  tot_cEq (tot_cBeta (tot_proj 0) (tot_zero _)) (tot_comp _ _ hf (fun j => tot_proj _))

theorem tot_cGB {cg : Code (n + 2)} (hg : TotP cg) : TotP (cGB cg) := tot_cEq (tot_cBadR hg) (tot_proj 1)

/-- the base fact `∃ s, rem(z, βmod m 0) = s ∧ f(w) = s`. -/
def baseS (cf : Code n) (z m : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ :=
  ∃¹ (remS (Rew.bShift z) (βmod (Rew.bShift m) ‘0’) #0 ⋏ EvK cf #0 (fun j => Rew.bShift (w j)))

lemma shift_baseS (cf : Code n) (z m : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (baseS cf z m w) = baseS cf (Rew.shift z) (Rew.shift m) (fun j => Rew.shift (w j)) := by
  unfold Rewriting.shift baseS; simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem baseS_intro {T : ArithmeticTheory} {cf : Code n} {z m s : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hr : Hyp T H (remS z (βmod m ‘0’) s)) (hf : Hyp T H (EvF cf s w)) : Hyp T H (baseS cf z m w) := by
  unfold baseS
  refine Hyp.exI s (Hyp.conv ?_ (Hyp.andI hr hf))
  simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rfl

/-- decoding the base fact from `cNot G (Z, y, w) = 0`, with factor values `a`, `b` given. -/
theorem decode_base_core {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) {Z y z m a b : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hz : Hyp 𝗣𝗔 H (EvF (cNot (cG cf cg)) ‘0’ (Z :> y :> w))) (hp : Hyp 𝗣𝗔 H (pairS Z z m))
    (hA : Hyp 𝗣𝗔 H (EvF (cGA cf) a (Z :> y :> w))) (hB : Hyp 𝗣𝗔 H (EvF (cGB cg) b (Z :> y :> w))) :
    Hyp 𝗣𝗔 H (baseS cf z m w) := by
  have nz := up3 (fun _ x y' u => G_factors_nz x y' u) hz hA hB
  refine Hyp.exK (PA_rem_exists (z := z) (B := βmod m ‘0’) (up (PA_βmod_pos_syn m _))) (fun {H1} s1 r => ?_)
  have r' := Hyp.conv (ψ := remS (Rew.shift z) (βmod (Rew.shift m) ‘0’) &0) (by simp [βmod]) r
  rw [shift_baseS]
  refine totK hf (v := fun j => Rew.shift (w j)) (fun {H2} s2 hfv => ?_)
  have r2 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift z)) (βmod (Rew.shift (Rew.shift m)) ‘0’) &1) (by unfold Rewriting.shift; simp [βmod]) (s2 r')
  have t : ∀ {φ}, Hyp 𝗣𝗔 H φ → Hyp 𝗣𝗔 H2 (Rewriting.shift (Rewriting.shift φ)) := fun h => s2 (s1 h)
  have hp2 := Hyp.conv (ψ := pairS (Rew.shift (Rew.shift Z)) (Rew.shift (Rew.shift z)) (Rew.shift (Rew.shift m))) (by unfold Rewriting.shift; simp) (t hp)
  have hA2 := Hyp.conv (ψ := EvF (cGA cf) (Rew.shift (Rew.shift a)) (Rew.shift (Rew.shift Z) :> Rew.shift (Rew.shift y) :> fun j => Rew.shift (Rew.shift (w j))))
    (by rw [shift_EvF, shift_EvF]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (t hA)
  have na2 := Hyp.conv (ψ := ∼“!!(Rew.shift (Rew.shift a)) = 0”) (by unfold Rewriting.shift; simp) (t nz.andL)
  have e := up3 (fun _ u v q => GA_eq u.andL u.andR v q.andL q.andR) (Hyp.andI hp2 r2) hfv (Hyp.andI hA2 na2)
  rw [shift_baseS]
  exact baseS_intro r2 (up2 (fun _ u v => ev_congr cf (PA_eq_symm_syn u) (fun j => PA_eq_refl_syn _) v) e hfv)


lemma shift_stepS {cg : Code (n + 2)} {z m t : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ} :
    Rewriting.shift (stepS cg z m t w) = stepS cg (Rew.shift z) (Rew.shift m) (Rew.shift t) (fun j => Rew.shift (w j)) := by
  unfold Rewriting.shift; simp [stepS]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

/-- decoding one step fact below the least mismatch index `y`. -/
theorem decode_step_core {cg : Code (n + 2)} (hg : TotP cg) {Z y z m i : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hp : Hyp 𝗣𝗔 H (pairS Z z m)) (hr : Hyp 𝗣𝗔 H (EvF (cBad cg).rfind y (Z :> y :> w))) (l : Hyp 𝗣𝗔 H “!!i < !!y”) :
    Hyp 𝗣𝗔 H (stepS cg z m i w) := by
  refine Hyp.exK (ev_rfind_below hr l) (fun {H1} s1 hx => ?_)
  have hx' := Hyp.conv (ψ := ∼“&0 = 0” ⋏ EvK (cBad cg) &0 (Rew.shift i :> Rew.shift Z :> Rew.shift y :> fun j => Rew.shift (w j)))
    (by rw [LogicalConnective.HomClass.map_and, evB_free, ← EvK_zero]; simp; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp) hx
  rw [shift_stepS]
  refine Hyp.exK (PA_rem_exists (z := Rew.shift z) (B := βmod (Rew.shift m) (Rew.shift i)) (up (PA_βmod_pos_syn _ _))) (fun {H2} s2 r0 => ?_)
  have r0a := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (z))) (βmod (Rew.shift (Rew.shift (m))) (Rew.shift (Rew.shift (i)))) &0) (by simp [βmod]) r0
  rw [shift_stepS]
  refine Hyp.exK (PA_rem_exists (z := Rew.shift (Rew.shift (z))) (B := βmod (Rew.shift (Rew.shift (m))) ‘!!(Rew.shift (Rew.shift (i))) + 1’) (up (PA_βmod_pos_syn _ _))) (fun {H3} s3 r1 => ?_)
  have r1a := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (Rew.shift (z)))) (βmod (Rew.shift (Rew.shift (Rew.shift (m)))) ‘!!(Rew.shift (Rew.shift (Rew.shift (i)))) + 1’) &0) (by simp [βmod]) r1
  have r0b := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (Rew.shift (z)))) (βmod (Rew.shift (Rew.shift (Rew.shift (m)))) (Rew.shift (Rew.shift (Rew.shift (i))))) &1) (by unfold Rewriting.shift; simp [βmod]) (s3 r0a)
  rw [shift_stepS]
  refine totK hg (v := Rew.shift (Rew.shift (Rew.shift (i))) :> &1 :> fun j => Rew.shift (Rew.shift (Rew.shift (w j)))) (fun {H4} s4 ht => ?_)
  have ht' := Hyp.conv (ψ := EvF cg &0 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i)))) :> &2 :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))) (by refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) ht
  have r0c := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z))))) (βmod (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i)))))) &2) (by unfold Rewriting.shift; simp [βmod]) (s4 r0b)
  have r1c := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z))))) (βmod (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m))))) ‘!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (i))))) + 1’) &1) (by unfold Rewriting.shift; simp [βmod]) (s4 r1a)
  have hp4 := Hyp.conv (ψ := pairS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Z))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m)))))) (by unfold Rewriting.shift; simp) (s4 (s3 (s2 (s1 hp))))
  have l4 := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (i))))) < !!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))))”) (by unfold Rewriting.shift; simp) (s4 (s3 (s2 (s1 l))))
  have hx4 := Hyp.conv (ψ := ∼“&3 = 0” ⋏ EvK (cBad cg) &3 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i)))) :> Rew.shift (Rew.shift (Rew.shift (Rew.shift (Z)))) :> Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))) :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j))))))
    (by unfold Rewriting.shift; simp; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp) (s4 (s3 (s2 hx')))
  have e := up3 (fun _ a b c => bad_step_eq a.andL a.andR b.andR b.andL c.andL c.andR.andL c.andR.andR)
    (Hyp.andI l4 hp4) hx4 (Hyp.andI r0c (Hyp.andI r1c ht'))
  rw [shift_stepS]
  exact stepS_intro r0c (up2 (fun _ a b => PA_rem_congr a b) e r1c) ht'


lemma shift_recS {cg : Code (n + 2)} {z m y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ} :
    Rewriting.shift (recS cg z m y w) = recS cg (Rew.shift z) (Rew.shift m) (Rew.shift y) (fun j => Rew.shift (w j)) := by
  unfold Rewriting.shift; simp

/-- **decoding `G(Z) = 1`**: the least `Z` with `cNot G = 0` and `Z = pair(z, m)` yield the base fact and
all step facts below `y`. -/
theorem PA_G_decode {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) (hg : TotP cg) {Z y z m : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hz : Hyp 𝗣𝗔 H (EvF (cNot (cG cf cg)) ‘0’ (Z :> y :> w))) (hp : Hyp 𝗣𝗔 H (pairS Z z m)) :
    Hyp 𝗣𝗔 H (baseS cf z m w ⋏ recS cg z m y w) := by
  refine totK (tot_cGA hf) (v := Z :> y :> w) (fun {H1} s1 hA => ?_)
  have hA1 := Hyp.conv (ψ := EvK (cGA cf) &0 (Rew.shift (Z) :> Rew.shift (y) :> fun j => Rew.shift (w j))) (by rw [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) hA
  rw [LogicalConnective.HomClass.map_and, shift_baseS, shift_recS]
  refine totK (tot_cGB hg) (v := Rew.shift (Z) :> Rew.shift (y) :> fun j => Rew.shift (w j)) (fun {H2} s2 hB => ?_)
  have hB2 := Hyp.conv (ψ := EvK (cGB cg) &0 (Rew.shift (Rew.shift (Z)) :> Rew.shift (Rew.shift (y)) :> fun j => Rew.shift (Rew.shift (w j)))) (by rw [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) hB
  have hA2 := Hyp.conv (ψ := EvK (cGA cf) &1 (Rew.shift (Rew.shift (Z)) :> Rew.shift (Rew.shift (y)) :> fun j => Rew.shift (Rew.shift (w j)))) (by unfold Rewriting.shift; simp; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (s2 hA1)
  have hz2 := Hyp.conv (ψ := EvK (cNot (cG cf cg)) ‘0’ (Rew.shift (Rew.shift (Z)) :> Rew.shift (Rew.shift (y)) :> fun j => Rew.shift (Rew.shift (w j)))) (by unfold Rewriting.shift; simp [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (s2 (s1 hz))
  have hp2 := Hyp.conv (ψ := pairS (Rew.shift (Rew.shift (Z))) (Rew.shift (Rew.shift (z))) (Rew.shift (Rew.shift (m)))) (by unfold Rewriting.shift; simp) (s2 (s1 hp))
  have nz := up3 (fun _ a b c => G_factors_nz a b c) hz2 hA2 hB2
  have base := decode_base_core hf hz2 hp2 hA2 hB2
  rw [LogicalConnective.HomClass.map_and, shift_baseS, shift_recS]
  refine totK (tot_cBadR hg) (v := Rew.shift (Rew.shift (Z)) :> Rew.shift (Rew.shift (y)) :> fun j => Rew.shift (Rew.shift (w j))) (fun {H3} s3 hr => ?_)
  have hr3 := Hyp.conv (ψ := EvK (cBad cg).rfind &0 (Rew.shift (Rew.shift (Rew.shift (Z))) :> Rew.shift (Rew.shift (Rew.shift (y))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by rw [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) hr
  have hB3 := Hyp.conv (ψ := EvK (cGB cg) &1 (Rew.shift (Rew.shift (Rew.shift (Z))) :> Rew.shift (Rew.shift (Rew.shift (y))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by unfold Rewriting.shift; simp; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (s3 hB2)
  have nb3 := Hyp.conv (ψ := ∼“&1 = 0”) (by unfold Rewriting.shift; simp) (s3 nz.andR)
  have ry := up3 (fun _ a b c => GB_eq a b c) hB3 nb3 hr3
  have hry : Hyp 𝗣𝗔 H3 (EvF (cBad cg).rfind (Rew.shift (Rew.shift (Rew.shift (y)))) (Rew.shift (Rew.shift (Rew.shift (Z))) :> Rew.shift (Rew.shift (Rew.shift (y))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) :=
    up2 (fun _ a b => ev_congr _ (by simpa using a) (fun j => PA_eq_refl_syn _) b) ry hr3
  have hp3 := Hyp.conv (ψ := pairS (Rew.shift (Rew.shift (Rew.shift (Z)))) (Rew.shift (Rew.shift (Rew.shift (z)))) (Rew.shift (Rew.shift (Rew.shift (m))))) (by unfold Rewriting.shift; simp) (s3 hp2)
  have base3 := Hyp.conv (ψ := baseS cf (Rew.shift (Rew.shift (Rew.shift (z)))) (Rew.shift (Rew.shift (Rew.shift (m)))) (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by rw [shift_baseS]) (s3 base)
  rw [LogicalConnective.HomClass.map_and, shift_baseS, shift_recS]
  refine Hyp.andI base3 (recS_intro (Hyp.impI (Hyp.intro_use (fun l => ?_))))
  have sh : ∀ {φ}, Hyp 𝗣𝗔 H3 φ → Hyp 𝗣𝗔 (insert “&0 < !!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))))” (H3.image Rewriting.shift)) (Rewriting.shift φ) :=
    fun h => Hyp.wkAs' (Hyp.shift h) l
  have hp4 := Hyp.conv (ψ := pairS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Z))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m)))))) (by unfold Rewriting.shift; simp) (sh hp3)
  have hr4 := Hyp.conv (ψ := EvF (cBad cg).rfind (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Z)))) :> Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))) :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))) (by rw [shift_EvF]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (sh hry)
  exact decode_step_core hg hp4 hr4 l

end Decode



section Agree
variable {n : ℕ} {H : Finset (Proposition ℒₒᵣ)}

/-- the two candidates agree at index `i`: `∃ u, rem(z, βmod m i) = u ∧ rem(z', βmod m' i) = u`. -/
def agS {l : ℕ} (z m z' m' i : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  ∃¹ (remS (Rew.bShift z) (βmod (Rew.bShift m) (Rew.bShift i)) #0 ⋏ remS (Rew.bShift z') (βmod (Rew.bShift m') (Rew.bShift i)) #0)

@[simp] lemma rew_agS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (z m z' m' i : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ agS z m z' m' i = agS (ω z) (ω m) (ω z') (ω m') (ω i) := by
  unfold agS; simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem agS_intro {T : ArithmeticTheory} {z m z' m' i u : SyntacticTerm ℒₒᵣ}
    (h1 : Hyp T H (remS z (βmod m i) u)) (h2 : Hyp T H (remS z' (βmod m' i) u)) : Hyp T H (agS z m z' m' i) := by
  unfold agS
  refine Hyp.exI u (Hyp.conv ?_ (Hyp.andI h1 h2))
  simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem stepS_elim {T : ArithmeticTheory} {cg : Code (n + 2)} {z m t : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    {χ : Proposition ℒₒᵣ} (h : Hyp T H (stepS cg z m t w))
    (k : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift (Rewriting.shift ψ))) →
      Hyp T H' (remS (Rew.shift (Rew.shift (z))) (βmod (Rew.shift (Rew.shift (m))) (Rew.shift (Rew.shift (t)))) &1) →
      Hyp T H' (remS (Rew.shift (Rew.shift (z))) (βmod (Rew.shift (Rew.shift (m))) ‘!!(Rew.shift (Rew.shift (t))) + 1’) &0) →
      Hyp T H' (EvF cg &0 (Rew.shift (Rew.shift (t)) :> &1 :> fun j => Rew.shift (Rew.shift (w j)))) → Hyp T H' (Rewriting.shift (Rewriting.shift χ))) :
    Hyp T H χ := by
  unfold stepS at h
  refine Hyp.exK h (fun {H1} s1 h1 => ?_)
  have h1' := Hyp.conv (ψ := ∃¹ (remS (Rew.bShift (Rew.shift z)) (βmod (Rew.bShift (Rew.shift m)) (Rew.bShift (Rew.shift t))) &0 ⋏
      (remS (Rew.bShift (Rew.shift z)) (βmod (Rew.bShift (Rew.shift m)) ‘!!(Rew.bShift (Rew.shift t)) + 1’) #0 ⋏
        EvK cg #0 (Rew.bShift (Rew.shift t) :> &0 :> fun j => Rew.bShift (Rew.shift (w j))))))
    (by simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) h1
  refine Hyp.exK h1' (fun {H2} s2 h2 => ?_)
  have h2' := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (z))) (βmod (Rew.shift (Rew.shift (m))) (Rew.shift (Rew.shift (t)))) &1 ⋏
      (remS (Rew.shift (Rew.shift (z))) (βmod (Rew.shift (Rew.shift (m))) ‘!!(Rew.shift (Rew.shift (t))) + 1’) &0 ⋏ EvK cg &0 (Rew.shift (Rew.shift (t)) :> &1 :> fun j => Rew.shift (Rew.shift (w j)))))
    (by simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) h2
  exact k (fun h => s2 (s1 h)) h2'.andL h2'.andR.andL h2'.andR.andR


/-- agreement propagates one step along two step-fact chains. -/
theorem agree_step {cg : Code (n + 2)} {z m z' m' i : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp PAm H (stepS cg z m i w)) (hs' : Hyp PAm H (stepS cg z' m' i w)) (ha : Hyp PAm H (agS z m z' m' i)) :
    Hyp PAm H (agS z m z' m' ‘!!i + 1’) := by
  refine Hyp.exK ha (fun {H1} s1 hu => ?_)
  have hu1 := Hyp.conv (ψ := remS (Rew.shift (z)) (βmod (Rew.shift (m)) (Rew.shift (i))) &0 ⋏ remS (Rew.shift (z')) (βmod (Rew.shift (m')) (Rew.shift (i))) &0) (by simp [βmod]) hu
  have hs1 := Hyp.conv (ψ := stepS cg (Rew.shift (z)) (Rew.shift (m)) (Rew.shift (i)) (fun j => Rew.shift (w j))) (by rw [shift_stepS]) (s1 hs)
  refine stepS_elim hs1 (fun {H2} s2 ra rb hb => ?_)
  have hs3 := Hyp.conv (ψ := stepS cg (Rew.shift (Rew.shift (Rew.shift (z')))) (Rew.shift (Rew.shift (Rew.shift (m')))) (Rew.shift (Rew.shift (Rew.shift (i)))) (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by rw [shift_stepS, shift_stepS, shift_stepS]) (s2 (s1 hs'))
  have hu3 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (Rew.shift (z)))) (βmod (Rew.shift (Rew.shift (Rew.shift (m)))) (Rew.shift (Rew.shift (Rew.shift (i))))) &2 ⋏ remS (Rew.shift (Rew.shift (Rew.shift (z')))) (βmod (Rew.shift (Rew.shift (Rew.shift (m')))) (Rew.shift (Rew.shift (Rew.shift (i))))) &2) (by unfold Rewriting.shift; simp [βmod]) (s2 hu1)
  refine stepS_elim hs3 (fun {H3} s3 ra' rb' hb' => ?_)
  have hu5 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z)))))) (βmod (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m)))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i))))))) &4 ⋏ remS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z')))))) (βmod (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m')))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i))))))) &4) (by unfold Rewriting.shift; simp [βmod]) (s3 hu3)
  have ra5 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z)))))) (βmod (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m)))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i))))))) &3) (by unfold Rewriting.shift; simp [βmod]) (s3 ra)
  have rb5 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z)))))) (βmod (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m)))))) ‘!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i)))))) + 1’) &2) (by unfold Rewriting.shift; simp [βmod]) (s3 rb)
  have hb5 := Hyp.conv (ψ := EvK cg &2 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i))))) :> &3 :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j))))))) (by unfold Rewriting.shift; simp [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (s3 hb)
  have e1 := PA_rem_unique ra5 hu5.andL
  have e2 := PA_rem_unique ra' hu5.andR
  have e3 := PA_eq_trans_syn e1 (PA_eq_symm_syn e2)
  have e4 := ev_uniq cg (v1 := Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i))))) :> &3 :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))) (v2 := Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i))))) :> &1 :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))) (fun j => by
      refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) j
      · simpa using PA_eq_refl_syn _
      · simpa using e3
      · simpa using PA_eq_refl_syn _) hb5 hb'
  refine Hyp.conv (φ := agS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z)))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m)))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (z')))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (m')))))) ‘!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (i)))))) + 1’) (by unfold Rewriting.shift; simp) ?_
  exact agS_intro rb5 (PA_rem_congr (PA_eq_symm_syn e4) rb')


theorem agree_base {cf : Code n} {z m z' m' : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hb : Hyp 𝗣𝗔 H (baseS cf z m w)) (hb' : Hyp 𝗣𝗔 H (baseS cf z' m' w)) : Hyp 𝗣𝗔 H (agS z m z' m' ‘0’) := by
  unfold baseS at hb
  refine Hyp.exK hb (fun {H1} s1 h1 => ?_)
  have h1' := Hyp.conv (ψ := remS (Rew.shift (z)) (βmod (Rew.shift (m)) ‘0’) &0 ⋏ EvK cf &0 (fun j => Rew.shift (w j))) (by simp [βmod]) h1
  have hb1 := Hyp.conv (ψ := baseS cf (Rew.shift (z')) (Rew.shift (m')) (fun j => Rew.shift (w j))) (by rw [shift_baseS]) (s1 hb')
  unfold baseS at hb1
  refine Hyp.exK hb1 (fun {H2} s2 h2 => ?_)
  have h2' := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (z'))) (βmod (Rew.shift (Rew.shift (m'))) ‘0’) &0 ⋏ EvK cf &0 (fun j => Rew.shift (Rew.shift (w j)))) (by simp [βmod]) h2
  have h12 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift (z))) (βmod (Rew.shift (Rew.shift (m))) ‘0’) &1 ⋏ EvK cf &1 (fun j => Rew.shift (Rew.shift (w j)))) (by unfold Rewriting.shift; simp [βmod]) (s2 h1')
  have e := up2 (fun _ a b => ev_uniq cf (fun j => PA_eq_refl_syn _) a b) h12.andR h2'.andR
  refine Hyp.conv (φ := agS (Rew.shift (Rew.shift (z))) (Rew.shift (Rew.shift (m))) (Rew.shift (Rew.shift (z'))) (Rew.shift (Rew.shift (m'))) ‘0’) (by unfold Rewriting.shift; simp) ?_
  exact agS_intro h12.andL (up2 (fun _ a b => PA_rem_congr (PA_eq_symm_syn a) b) e h2'.andL)

/-- **agreement by PA induction on `i`**: two base+step chains up to `y` give the same values at every `i ≤ y`. -/
theorem PA_agree {cf : Code n} {cg : Code (n + 2)} {z m z' m' y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hb : Hyp 𝗣𝗔 H (baseS cf z m w)) (hb' : Hyp 𝗣𝗔 H (baseS cf z' m' w))
    (hr : Hyp 𝗣𝗔 H (recS cg z m y w)) (hr' : Hyp 𝗣𝗔 H (recS cg z' m' y w)) :
    Hyp 𝗣𝗔 H (∀¹ (“#0 < !!(Rew.bShift y) + 1” 🡒 agS (Rew.bShift z) (Rew.bShift m) (Rew.bShift z') (Rew.bShift m') #0)) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := “0 < !!y + 1” 🡒 agS z m z' m' ‘0’) (by simp) ?_
    exact Hyp.impI ((agree_base hb hb').wk (Finset.subset_insert _ _))
  · refine Hyp.allI (Hyp.conv (φ := (“&0 < !!(Rew.shift y) + 1” 🡒 agS (Rew.shift (z)) (Rew.shift (m)) (Rew.shift (z')) (Rew.shift (m')) &0) 🡒
        (“&0 + 1 < !!(Rew.shift y) + 1” 🡒 agS (Rew.shift (z)) (Rew.shift (m)) (Rew.shift (z')) (Rew.shift (m')) ‘&0 + 1’)) ?_ ?_)
    · simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
    · refine Hyp.impI (Hyp.intro_use (fun ih => Hyp.impI (Hyp.intro_use (fun l => ?_))))
      have sh : ∀ {φ}, Hyp 𝗣𝗔 H φ → Hyp 𝗣𝗔 _ (Rewriting.shift φ) := fun h => Hyp.wkAs' (Hyp.wkAs' (Hyp.shift h) ih) l
      have li := up1 (fun _ a => PA_lt_of_succ_le_syn (PA_lt_succ_le_syn a)) l
      have li1 := up1 (fun _ a => PA_lt_succ_of_lt_syn a) li
      have ag := (Hyp.wkAs' ih l).mp li1
      have hr1 := Hyp.conv (ψ := recS cg (Rew.shift (z)) (Rew.shift (m)) (Rew.shift (y)) (fun j => Rew.shift (w j))) (by rw [shift_recS]) (sh hr)
      have hr1' := Hyp.conv (ψ := recS cg (Rew.shift (z')) (Rew.shift (m')) (Rew.shift (y)) (fun j => Rew.shift (w j))) (by rw [shift_recS]) (sh hr')
      have st := (recS_allE (t := &0) hr1).mp li
      have st' := (recS_allE (t := &0) hr1').mp li
      exact up3 (fun _ a b c => agree_step a b c) st st' ag

end Agree


section Char
variable {n : ℕ} {H : Finset (Proposition ℒₒᵣ)}

/-- the value of `cPrec` is read off a decoded candidate. -/
theorem cPrec_val {cf : Code n} {cg : Code (n + 2)} {Z z m y r a : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hR : Hyp PAm H (EvF (cNot (cG cf cg)).rfind Z (y :> w))) (hp : Hyp PAm H (pairS Z z m))
    (hr : Hyp PAm H (remS z (βmod m y) r)) (ha : Hyp PAm H (EvF (cPrec cf cg) a (y :> w))) :
    Hyp PAm H (remS z (βmod m y) a) := by
  have u := unp_of_pairS hR hp
  have hi : Hyp PAm H (EvF (Code.proj 0) y (y :> w)) := by simpa using ev_proj (H := H) (y :> w) 0
  have hb : Hyp PAm H (EvF (cPrec cf cg) r (y :> w)) := by unfold cPrec; exact ev_cBeta_rem u.andL u.andR hi hr
  exact PA_rem_congr (PA_eq_symm_syn (ev_uniq _ (fun j => PA_eq_refl_syn _) ha hb)) hr

/-- **characterisation of `cPrec`**: `a = cPrec(y, w)` yields a candidate `(z, m)` with the base fact,
all step facts below `y`, and `rem(z, βmod m y) = a`. -/
theorem PA_cPrec_char {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) (hg : TotP cg) {a y : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (EvF (cPrec cf cg) a (y :> w)))
    (k : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp 𝗣𝗔 H ψ → Hyp 𝗣𝗔 H' (Rewriting.shift (Rewriting.shift (Rewriting.shift ψ)))) →
      Hyp 𝗣𝗔 H' (baseS cf &1 &0 (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) → Hyp 𝗣𝗔 H' (recS cg &1 &0 (Rew.shift (Rew.shift (Rew.shift (y)))) (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) →
      Hyp 𝗣𝗔 H' (remS &1 (βmod &0 (Rew.shift (Rew.shift (Rew.shift (y))))) (Rew.shift (Rew.shift (Rew.shift (a))))) → Hyp 𝗣𝗔 H' (Rewriting.shift (Rewriting.shift (Rewriting.shift χ)))) :
    Hyp 𝗣𝗔 H χ := by
  have hR : TotP (cNot (cG cf cg)).rfind := tot_rfind (tot_cNot (tot_cG hf hg)) (recCodeP_of_tot hf hg)
  refine totK hR (v := y :> w) (fun {H1} s1 hR1 => ?_)
  have hR1' := Hyp.conv (ψ := EvK (cNot (cG cf cg)).rfind &0 (Rew.shift (y) :> fun j => Rew.shift (w j))) (by rw [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) hR1
  have hz1 := ev_rfind_zero hR1'
  refine Hyp.exK (PA_pairS_surj (H := H1) &0) (fun {H2} s2 h2 => ?_)
  have h2' := Hyp.conv (ψ := ∃¹ pairS &1 &0 #0) (by simp [pairS]) h2
  refine Hyp.exK h2' (fun {H3} s3 hp => ?_)
  have hp' := Hyp.conv (ψ := pairS &2 &1 &0) (by simp [pairS]) hp
  have hz3 := Hyp.conv (ψ := EvK (cNot (cG cf cg)) ‘0’ (&2 :> Rew.shift (Rew.shift (Rew.shift (y))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by unfold Rewriting.shift; simp [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (s3 (s2 hz1))
  have hR3 := Hyp.conv (ψ := EvK (cNot (cG cf cg)).rfind &2 (Rew.shift (Rew.shift (Rew.shift (y))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by unfold Rewriting.shift; simp [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) (s3 (s2 hR1'))
  have ha3 := Hyp.conv (ψ := EvK (cPrec cf cg) (Rew.shift (Rew.shift (Rew.shift (a)))) (Rew.shift (Rew.shift (Rew.shift (y))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by unfold Rewriting.shift; simp [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) (s3 (s2 (s1 ha)))
  have dec := PA_G_decode hf hg hz3 hp'
  have hra : Hyp 𝗣𝗔 H3 (remS &1 (βmod &0 (Rew.shift (Rew.shift (Rew.shift (y))))) (Rew.shift (Rew.shift (Rew.shift (a))))) := by
    refine Hyp.exK (PA_rem_exists (z := &1) (B := βmod &0 (Rew.shift (Rew.shift (Rew.shift (y))))) (up (PA_βmod_pos_syn _ _))) (fun {H4} s4 r => ?_)
    have r' := Hyp.conv (ψ := remS &2 (βmod &1 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))))) &0) (by simp [βmod]) r
    have hR4 := Hyp.conv (ψ := EvK (cNot (cG cf cg)).rfind &3 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))) :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))) (by unfold Rewriting.shift; simp; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) (s4 hR3)
    have hp4 := Hyp.conv (ψ := pairS &3 &2 &1) (by unfold Rewriting.shift; simp [pairS]) (s4 hp')
    have ha4 := Hyp.conv (ψ := EvK (cPrec cf cg) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (a))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))) :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))) (by unfold Rewriting.shift; simp; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) (s4 ha3)
    refine Hyp.conv (φ := remS &2 (βmod &1 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (a)))))) (by unfold Rewriting.shift; simp [βmod]) ?_
    exact up3 (fun _ a b c => cPrec_val a.andL a.andR b c) (Hyp.andI hR4 hp4) r' ha4
  exact k (fun h => s3 (s2 (s1 h))) dec.andL dec.andR hra


theorem recS_weak {cg : Code (n + 2)} {z m y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp 𝗣𝗔 H (recS cg z m ‘!!y + 1’ w)) : Hyp 𝗣𝗔 H (recS cg z m y w) := by
  refine recS_intro (Hyp.impI (Hyp.intro_use (fun l => ?_)))
  have h1 := Hyp.conv (ψ := recS cg (Rew.shift z) (Rew.shift m) ‘!!(Rew.shift y) + 1’ (fun j => Rew.shift (w j)))
    (by rw [shift_recS]; simp) (Hyp.wkAs' (Hyp.shift h) l)
  exact (recS_allE (t := &0) h1).mp (up1 (fun _ a => PA_lt_succ_of_lt_syn a) l)

/-- **`cPrec(0, w) = f(w)`** in PA. -/
theorem ev_cPrec_zero {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) (hg : TotP cg) {a : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (EvF (cPrec cf cg) a (‘0’ :> w))) : Hyp 𝗣𝗔 H (EvF cf a w) := by
  refine PA_cPrec_char hf hg ha (fun {H3} s3 base _ hra => ?_)
  have hra' := Hyp.conv (ψ := remS &1 (βmod &0 ‘0’) (Rew.shift (Rew.shift (Rew.shift (a))))) (by simp) hra
  unfold baseS at base
  refine Hyp.exK base (fun {H4} s4 h4 => ?_)
  have h4' := Hyp.conv (ψ := remS &2 (βmod &1 ‘0’) &0 ⋏ EvK cf &0 (fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))) (by simp [βmod]) h4
  have hra4 := Hyp.conv (ψ := remS &2 (βmod &1 ‘0’) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (a)))))) (by unfold Rewriting.shift; simp [βmod]) (s4 hra')
  have e := up2 (fun _ u v => PA_rem_unique u v) hra4 h4'.andL
  refine Hyp.conv (φ := EvK cf (Rew.shift (Rew.shift (Rew.shift (Rew.shift (a))))) (fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))) (by unfold Rewriting.shift; simp [← EvK_zero]) ?_
  exact up2 (fun _ u v => ev_congr cf (PA_eq_symm_syn u) (fun j => PA_eq_refl_syn _) v) e h4'.andR

/-- **the recurrence `cPrec(y+1, w) = g(y, cPrec(y, w), w)`** in PA. -/
theorem ev_cPrec_succ {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) (hg : TotP cg) {a b y : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (EvF (cPrec cf cg) a (y :> w)))
    (hb : Hyp 𝗣𝗔 H (EvF (cPrec cf cg) b (‘!!y + 1’ :> w))) : Hyp 𝗣𝗔 H (EvF cg b (y :> a :> w)) := by
  refine PA_cPrec_char hf hg ha (fun {H3} s3 base1 rec1 rem1 => ?_)
  have hb3 := Hyp.conv (ψ := EvK (cPrec cf cg) (Rew.shift (Rew.shift (Rew.shift (b)))) (‘!!(Rew.shift (Rew.shift (Rew.shift (y)))) + 1’ :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by unfold Rewriting.shift; simp [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) (s3 hb)
  refine PA_cPrec_char hf hg hb3 (fun {H6} s6 base2 rec2 rem2 => ?_)
  have base1' := Hyp.conv (ψ := baseS cf &4 &3 (fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))))) (by simp only [shift_baseS]; simp) (s6 base1)
  have rec1' := Hyp.conv (ψ := recS cg &4 &3 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))) (fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))))) (by simp only [shift_recS]; simp) (s6 rec1)
  have rem1' := Hyp.conv (ψ := remS &4 (βmod &3 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (a)))))))) (by unfold Rewriting.shift; simp [βmod]) (s6 rem1)
  have rec2' := Hyp.conv (ψ := recS cg &1 &0 ‘!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))) + 1’ (fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))))) (by simp) rec2
  have rem2' := Hyp.conv (ψ := remS &1 (βmod &0 ‘!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))) + 1’) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (b)))))))) (by simp [βmod]) rem2
  have ly : Hyp 𝗣𝗔 H6 “!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))) < !!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))) + 1” :=
    Hyp.conv (by simp) (up (PA_lt_add_pos_syn (t := Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))) (r := ‘1’) (Hyp.conv (by simp) PA_zero_lt_one_syn)))
  have ag := (Hyp.conv (ψ := “!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))) < !!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))) + 1” 🡒 agS &4 &3 &1 &0 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))))))) (by simp)
    (Hyp.allE (PA_agree base1' base2 rec1' (recS_weak rec2')) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))).mp ly
  have st := (recS_allE (t := Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))) rec2').mp ly
  refine Hyp.exK ag (fun {H7} s7 hu => ?_)
  have hu' := Hyp.conv (ψ := remS &5 (βmod &4 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))) &0 ⋏ remS &2 (βmod &1 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))) &0) (by simp [βmod]) hu
  have st7 := Hyp.conv (ψ := stepS cg &2 &1 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))))))) (fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j))))))))) (by rw [shift_stepS]; simp) (s7 st)
  refine stepS_elim st7 (fun {H9} s9 ra rb hg9 => ?_)
  have ra' := Hyp.conv (ψ := remS &4 (βmod &3 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))))) &1) (by simp) ra
  have rb' := Hyp.conv (ψ := remS &4 (βmod &3 ‘!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))))))))) + 1’) &0) (by simp) rb
  have hg9' := Hyp.conv (ψ := EvK cg &0 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))) :> &1 :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j))))))))))) (by simp [← EvK_zero]) hg9
  have hu9 := Hyp.conv (ψ := remS &7 (βmod &6 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))))) &2 ⋏ remS &4 (βmod &3 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))))) &2) (by unfold Rewriting.shift; simp [βmod]) (s9 hu')
  have r1 := Hyp.conv (ψ := remS &7 (βmod &6 (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (a))))))))))) (by unfold Rewriting.shift; simp [βmod]) (s9 (s7 rem1'))
  have r2 := Hyp.conv (ψ := remS &4 (βmod &3 ‘!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y)))))))))) + 1’) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (b))))))))))) (by unfold Rewriting.shift; simp [βmod]) (s9 (s7 rem2'))
  have e1 := up2 (fun _ u v => PA_rem_unique u v) r1 hu9.andL
  have e2 := up2 (fun _ u v => PA_rem_unique u v) ra' hu9.andR
  have e3 := up2 (fun _ u v => PA_rem_unique u v) r2 rb'
  refine Hyp.conv (φ := EvK cg (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (b)))))))))) (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))) :> Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (a))))))))) :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j))))))))))) (by unfold Rewriting.shift; simp [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) ?_
  have e21 := up2 (fun _ u v => PA_eq_trans_syn u (PA_eq_symm_syn v)) e2 e1
  exact up3 (fun _ u v q => ev_congr cg (v := Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (y))))))))) :> &1 :> fun j => Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (Rew.shift (w j)))))))))) (PA_eq_symm_syn u) (fun j => by
      refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) j
      · simpa using PA_eq_refl_syn _
      · simpa using v
      · simpa using PA_eq_refl_syn _) q) e3 e21 hg9'

end Char

end PCNPStep2.CU
