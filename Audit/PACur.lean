import Audit.PARec2

/-! (part 2): the zero of `cCur` (`hL`), purely syntactic (LK2 `Hyp` derivations, no semantics). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)

namespace PCNPStep2.CU
open PCNPStep2.Pin

section CurAux
variable {H : Finset (Proposition ℒₒᵣ)}

theorem pair_snd_le {Z U1 U2 : SyntacticTerm ℒₒᵣ} (hp : Hyp PAm H (pairS Z U1 U2)) : Hyp PAm H (le U2 Z) := by
  unfold pairS at hp
  refine Hyp.orE hp (Hyp.intro_use (fun h => ?_)) (Hyp.intro_use (fun h => ?_))
  · have p : Hyp PAm _ “0 < !!U2” := PA_lt_of_le_of_lt_syn (PA_zero_le_syn U1) h.andL
    have h2 := PA_mul_le_mul_syn U2 (PA_one_le_syn p)
    have h3 := PA_le_congr_syn (PA_one_mul_syn U2) (PA_eq_refl_syn _) h2
    have h4 := PA_le_add_syn (H := insert ((“!!U1 < !!U2”) ⋏ (“!!Z = ((!!U2 * !!U2) + !!U1)”)) H) ‘!!U2 * !!U2’ U1
    exact PA_le_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn h.andR) (PA_le_trans_syn h3 h4)
  · have h4 := PA_le_add_syn (H := insert (∼(“!!U1 < !!U2”) ⋏ (“!!Z = (((!!U1 * !!U1) + !!U1) + !!U2)”)) H) U2 ‘!!U1 * !!U1 + !!U1’
    exact PA_le_congr_syn (PA_eq_refl_syn _) (PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_eq_symm_syn h.andR)) h4

theorem le_add_right {a b : SyntacticTerm ℒₒᵣ} (v : SyntacticTerm ℒₒᵣ) (h : Hyp PAm H (le a b)) :
    Hyp PAm H (le ‘!!a + !!v’ ‘!!b + !!v’) := by
  refine Hyp.orE h (Hyp.intro_use (fun e => ?_)) (Hyp.intro_use (fun l => ?_))
  · exact Hyp.orIL (PA_add_congr_syn e (PA_eq_refl_syn _))
  · exact Hyp.orIR (PA_add_lt_add_syn v l)

end CurAux


section CurStep
variable {H : Finset (Proposition ℒₒᵣ)}

abbrev cSt : Code 3 := cStep (Code.proj 1)

theorem tot_cStepTail : TotP (cUnpair2 (cSub (Code.proj 1 : Code 3) (Code.one 3))) :=
  tot_cUnpair2 (tot_cSub (tot_proj 1) (tot_one 3))

/-- `stepf 0 = 0`. -/
theorem step_zero {i d : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (hd : Hyp 𝗣𝗔 H (EvF cSt d (i :> ‘0’ :> w))) : Hyp 𝗣𝗔 H “!!d = 0” := by
  refine totK tot_cStepTail (v := i :> ‘0’ :> w) (fun {H1} s1 hc => ?_)
  have hc' := Hyp.conv (ψ := EvK (cUnpair2 (cSub (Code.proj 1 : Code 3) (Code.one 3))) &0 (Rew.shift (i) :> ‘0’ :> fun j => Rew.shift (w j)))
    (by rw [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) hc
  have hd1 := Hyp.conv (ψ := EvK cSt (Rew.shift (d)) (Rew.shift (i) :> ‘0’ :> fun j => Rew.shift (w j))) (by rw [shift_EvF, ← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (s1 hd)
  have ev : Hyp 𝗣𝗔 H1 (EvF cSt ‘0’ (Rew.shift (i) :> ‘0’ :> fun j => Rew.shift (w j))) := up1 (fun G a => by
    unfold cSt cStep
    exact ev_cIfz_z (by simpa using ev_proj (H := G) (Rew.shift (i) :> ‘0’ :> fun j => Rew.shift (w j)) 1) (ev_zero _) a) hc'
  have e := up2 (fun _ a b => ev_uniq cSt (fun j => PA_eq_refl_syn _) a b) hd1 ev
  exact Hyp.conv (by unfold Rewriting.shift; simp) e


/-- `0 < c → stepf c < c`. -/
theorem step_lt {i c d : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (hd : Hyp 𝗣𝗔 H (EvF cSt d (i :> c :> w))) (hc : Hyp 𝗣𝗔 H “0 < !!c”) : Hyp 𝗣𝗔 H “!!d < !!c” := by
  refine Hyp.exK (up1 (fun _ a => PA_pred_ex_syn a) hc) (fun {H1} s1 e1 => ?_)
  have e1' := Hyp.conv (ψ := “&0 + 1 = !!(Rew.shift c)”) (by simp) e1
  refine Hyp.exK (PA_pairS_surj (H := H1) &0) (fun {H2} s2 h2 => ?_)
  have h2' := Hyp.conv (ψ := ∃¹ pairS &1 &0 #0) (by simp [pairS]) h2
  refine Hyp.exK h2' (fun {H3} s3 hp => ?_)
  have hp3 := Hyp.conv (ψ := pairS &2 &1 &0) (by simp [pairS]) hp
  have e3 := Hyp.conv (ψ := “&2 + 1 = !!(Rew.shift (Rew.shift (Rew.shift (c))))”) (by unfold Rewriting.shift; simp) (s3 (s2 e1'))
  have hc3 := Hyp.conv (ψ := “0 < !!(Rew.shift (Rew.shift (Rew.shift (c))))”) (by unfold Rewriting.shift; simp) (s3 (s2 (s1 hc)))
  have hd3 := Hyp.conv (ψ := EvK cSt (Rew.shift (Rew.shift (Rew.shift (d)))) (Rew.shift (Rew.shift (Rew.shift (i))) :> Rew.shift (Rew.shift (Rew.shift (c))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by unfold Rewriting.shift; simp [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (s3 (s2 (s1 hd)))
  have hsub : Hyp 𝗣𝗔 H3 (EvF (cSub (Code.proj 1 : Code 3) (Code.one 3)) &2 (Rew.shift (Rew.shift (Rew.shift (i))) :> Rew.shift (Rew.shift (Rew.shift (c))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) := up1 (fun G a =>
    ev_cSub (by simpa using ev_proj (H := G) (Rew.shift (Rew.shift (Rew.shift (i))) :> Rew.shift (Rew.shift (Rew.shift (c))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j)))) 1) (ev_one _) (PA_eq_symm_syn a)) e3
  have u := up2 (fun _ a b => unp_of_pairS a b) hsub hp3
  have ev : Hyp 𝗣𝗔 H3 (EvF cSt &0 (Rew.shift (Rew.shift (Rew.shift (i))) :> Rew.shift (Rew.shift (Rew.shift (c))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) := up2 (fun G a b => by
    unfold cSt cStep
    exact ev_cIfz_p (by simpa using ev_proj (H := G) (Rew.shift (Rew.shift (Rew.shift (i))) :> Rew.shift (Rew.shift (Rew.shift (c))) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j)))) 1) b (ev_zero _) a) u.andR hc3
  have e := up2 (fun _ a b => ev_uniq cSt (fun j => PA_eq_refl_syn _) a b) hd3 ev
  have le0 := up1 (fun _ a => pair_snd_le a) hp3
  have l2 : Hyp 𝗣𝗔 H3 “&2 < !!(Rew.shift (Rew.shift (Rew.shift (c))))” := up1 (fun _ a => PA_lt_congr_syn (PA_eq_refl_syn _) a
    (Hyp.conv (by simp) (PA_lt_add_pos_syn (t := &2) (r := ‘1’) (Hyp.conv (by simp) PA_zero_lt_one_syn)))) e3
  have l := up3 (fun _ a b c => PA_lt_congr_syn (PA_eq_symm_syn a) (PA_eq_refl_syn _) (PA_lt_of_le_of_lt_syn b c)) e le0 l2
  exact Hyp.conv (by unfold Rewriting.shift; simp) l

end CurStep


section CurZero
variable {H : Finset (Proposition ℒₒᵣ)}

theorem tot_cSt : TotP cSt := tot_cStep (tot_proj 1)

/-- the descent invariant `∃ c, cur(x, t) = c ∧ (c = 0 ∨ c + t ≤ x)`. -/
def curI (t : SyntacticTerm ℒₒᵣ) (w : Fin 1 → SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ :=
  ∃¹ (EvK cCur #0 (Rew.bShift t :> fun j => Rew.bShift (w j)) ⋏
    (“#0 = 0” ⋎ (“#0 + !!(Rew.bShift t) = !!(Rew.bShift (w 0))” ⋎ “#0 + !!(Rew.bShift t) < !!(Rew.bShift (w 0))”)))

lemma shift_curI (t : SyntacticTerm ℒₒᵣ) (w : Fin 1 → SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (curI t w) = curI (Rew.shift t) (fun j => Rew.shift (w j)) := by
  unfold Rewriting.shift curI; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem curI_intro {T : ArithmeticTheory} {t c : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (h1 : Hyp T H (EvF cCur c (t :> w))) (h2 : Hyp T H (“!!c = 0” ⋎ le ‘!!c + !!t’ (w 0))) : Hyp T H (curI t w) := by
  unfold curI
  refine Hyp.exI c (Hyp.conv ?_ (Hyp.andI h1 h2))
  simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rw [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp


theorem cur_base {w : Fin 1 → SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (curI ‘0’ w) := by
  refine totK tot_cCur' (v := ‘0’ :> w) (fun {H1} s1 ha => ?_)
  have ha' : Hyp 𝗣𝗔 H1 (EvF cCur &0 (‘0’ :> fun j => Rew.shift (w j))) := Hyp.conv (by refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) ha
  have ha'' : Hyp 𝗣𝗔 H1 (EvF (cPrec (Code.proj 0) cSt) &0 (‘0’ :> fun j => Rew.shift (w j))) := ha'
  have hf := ev_cPrec_zero (cf := Code.proj 0) (cg := cSt) (a := &0) (w := fun j => Rew.shift (w j)) (tot_proj 0) tot_cSt ha''
  have e : Hyp 𝗣𝗔 H1 “&0 = !!(Rew.shift (w 0))” :=
    up1 (fun G a => ev_uniq (Code.proj 0) (fun j => PA_eq_refl_syn _) a (ev_proj (H := G) (fun j => Rew.shift (w j)) 0)) hf
  refine Hyp.conv (φ := curI ‘0’ (fun j => Rew.shift (w j))) (by rw [shift_curI]; simp) ?_
  refine curI_intro (t := ‘0’) (c := &0) ha' (Hyp.orIR (Hyp.orIL ?_))
  exact up1 (fun _ a => PA_eq_trans_syn (PA_add_zero_syn _) a) e

theorem cur_step {t : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ} (ih : Hyp 𝗣𝗔 H (curI t w)) :
    Hyp 𝗣𝗔 H (curI ‘!!t + 1’ w) := by
  unfold curI at ih
  refine Hyp.exK ih (fun {H1} s1 h => ?_)
  have h' := Hyp.conv (ψ := EvK cCur &0 (Rew.shift t :> fun j => Rew.shift (w j)) ⋏
      (“&0 = 0” ⋎ (“&0 + !!(Rew.shift t) = !!(Rew.shift (w 0))” ⋎ “&0 + !!(Rew.shift t) < !!(Rew.shift (w 0))”)))
    (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) h
  refine Hyp.conv (φ := curI ‘!!(Rew.shift t) + 1’ (fun j => Rew.shift (w j))) (by rw [shift_curI]; simp) ?_
  refine totK tot_cCur' (v := ‘!!(Rew.shift t) + 1’ :> fun j => Rew.shift (w j)) (fun {H2} s2 hb => ?_)
  have hb' : Hyp 𝗣𝗔 H2 (EvF cCur &0 (‘!!(Rew.shift (Rew.shift (t))) + 1’ :> fun j => Rew.shift (Rew.shift (w j)))) := Hyp.conv (by refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) hb
  have ha2 := Hyp.conv (ψ := EvK cCur &1 (Rew.shift (Rew.shift (t)) :> fun j => Rew.shift (Rew.shift (w j))) ⋏
      (“&1 = 0” ⋎ (“&1 + !!(Rew.shift (Rew.shift (t))) = !!(Rew.shift (Rew.shift (w 0)))” ⋎ “&1 + !!(Rew.shift (Rew.shift (t))) < !!(Rew.shift (Rew.shift (w 0)))”)))
    (by unfold Rewriting.shift; simp; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) (s2 h')
  have ha2l : Hyp 𝗣𝗔 H2 (EvF (cPrec (Code.proj 0) cSt) &1 (Rew.shift (Rew.shift (t)) :> fun j => Rew.shift (Rew.shift (w j)))) := ha2.andL
  have hb2 : Hyp 𝗣𝗔 H2 (EvF (cPrec (Code.proj 0) cSt) &0 (‘!!(Rew.shift (Rew.shift (t))) + 1’ :> fun j => Rew.shift (Rew.shift (w j)))) := hb'
  have st := ev_cPrec_succ (cf := Code.proj 0) (cg := cSt) (a := &1) (b := &0) (y := Rew.shift (Rew.shift (t))) (w := fun j => Rew.shift (Rew.shift (w j))) (tot_proj 0) tot_cSt ha2l hb2
  refine Hyp.conv (φ := curI ‘!!(Rew.shift (Rew.shift (t))) + 1’ (fun j => Rew.shift (Rew.shift (w j)))) (by rw [shift_curI]; simp) ?_
  refine curI_intro (t := ‘!!(Rew.shift (Rew.shift (t))) + 1’) (c := &0) hb' ?_
  show Hyp 𝗣𝗔 H2 (“&0 = 0” ⋎ le ‘&0 + !!(‘!!(Rew.shift (Rew.shift (t))) + 1’)’ (Rew.shift (Rew.shift (w 0))))
  have z0 : ∀ {G}, (∀ {ψ}, Hyp 𝗣𝗔 H2 ψ → Hyp 𝗣𝗔 G ψ) → Hyp 𝗣𝗔 G “&1 = 0” → Hyp 𝗣𝗔 G “&0 = 0” := fun wk e =>
    step_zero (up2 (fun _ a b => ev_congr cSt (PA_eq_refl_syn _) (v := Rew.shift (Rew.shift (t)) :> &1 :> fun j => Rew.shift (Rew.shift (w j))) (v' := Rew.shift (Rew.shift (t)) :> ‘0’ :> fun j => Rew.shift (Rew.shift (w j))) (fun j => by
        refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) j
        · simpa using PA_eq_refl_syn _
        · simpa using a
        · simpa using PA_eq_refl_syn _) b) e (wk st))
  refine Hyp.orE ha2.andR (Hyp.intro_use (fun e => Hyp.orIL (z0 (fun h => Hyp.wkAs' h e) e))) (Hyp.intro_use (fun hle => ?_))
  refine Hyp.orE (up (PA_zero_le_syn &1)) (Hyp.intro_use (fun e0 => Hyp.orIL (z0 (fun h => Hyp.wkAs' (Hyp.wkAs' h hle) e0)
    (up1 (fun _ a => PA_eq_symm_syn a) e0)))) (Hyp.intro_use (fun p => Hyp.orIR ?_))
  have l := step_lt (Hyp.wkAs' (Hyp.wkAs' st hle) p) p
  have hle' := Hyp.wkAs' hle p
  refine up2 (fun _ a b => PA_le_congr_syn ?_ (PA_eq_refl_syn _) (PA_le_trans_syn (le_add_right (Rew.shift (Rew.shift (t))) (PA_succ_le_le_syn a)) b)) l hle'
  exact PA_eq_trans_syn (PA_add_assoc_syn _ _ _) (PA_add_congr_syn (PA_eq_refl_syn _) (PA_add_comm_syn _ _))


/-- the induction formula of the descent. -/
def curφ (v : Fin 1 → SyntacticTerm ℒₒᵣ) : Semiformula ℒₒᵣ ℕ 1 :=
  ∃¹ (EvK cCur #0 (#1 :> fun j => Rew.bShift (Rew.bShift (v j))) ⋏
    (“#0 = 0” ⋎ (“#0 + #1 = !!(Rew.bShift (Rew.bShift (v 0)))” ⋎ “#0 + #1 < !!(Rew.bShift (Rew.bShift (v 0)))”)))

lemma curφ_subst (v : Fin 1 → SyntacticTerm ℒₒᵣ) (t : SyntacticTerm ℒₒᵣ) : (curφ v)/[t] = curI t v := by
  unfold curφ curI; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

/-- **the zero of `cCur`** (`hL`): every list code is exhausted, `cur(x, x) = 0`, by PA induction on the
descent invariant. -/
theorem PA_cur_zero (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (∃¹ zB cCur v) := by
  have all : Hyp 𝗣𝗔 H (∀¹ curφ v) := by
    refine PA_ind_syn _ (by rw [curφ_subst]; exact cur_base) ?_
    refine Hyp.allI (Hyp.conv (φ := curI &0 (fun j => Rew.shift (v j)) 🡒 curI ‘&0 + 1’ (fun j => Rew.shift (v j))) ?_ ?_)
    · unfold curφ curI; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; constructor <;> (refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift])
    · exact Hyp.impI (cur_step (Hyp.hyp (Finset.mem_insert_self _ _)))
  have inst := Hyp.conv (ψ := curI (v 0) v) (by rw [curφ_subst]) (Hyp.allE all (v 0))
  unfold curI at inst
  refine Hyp.exK inst (fun {H1} s1 h => ?_)
  have h' := Hyp.conv (ψ := EvK cCur &0 (Rew.shift (v 0) :> fun j => Rew.shift (v j)) ⋏
      (“&0 = 0” ⋎ (“&0 + !!(Rew.shift (v 0)) = !!(Rew.shift (v 0))” ⋎ “&0 + !!(Rew.shift (v 0)) < !!(Rew.shift (v 0))”)))
    (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) h
  have e : Hyp 𝗣𝗔 H1 “&0 = 0” := by
    refine Hyp.orE h'.andR (Hyp.intro_use (fun e => e)) (Hyp.intro_use (fun hle => ?_))
    refine Hyp.orE (up (PA_zero_le_syn &0)) (Hyp.intro_use (fun e0 => up1 (fun _ a => PA_eq_symm_syn a) e0)) (Hyp.intro_use (fun p => ?_))
    refine up2 (fun _ a b => ?_) p (Hyp.wkAs' hle p)
    have l1 := PA_lt_congr_syn (PA_eq_refl_syn _) (PA_add_comm_syn _ _) (PA_lt_add_pos_syn (t := Rew.shift (v 0)) a)
    exact Hyp.absurd (PA_lt_of_lt_of_le_syn l1 b) (PA_lt_irrefl_syn _)
  rw [zB_shiftE]
  refine zexI (Rew.shift (v 0)) ?_
  exact up2 (fun _ a b => ev_congr cCur a (fun j => PA_eq_refl_syn _) b) e h'.andL


/-- `cLf` is PA-total (unconditionally). -/
theorem tot_cLf'' : TotP cLf := tot_cLf' PA_cur_zero

/-- `cOkSearch` is PA-total (unconditionally). -/
theorem tot_cOkSearch'' : TotP cOkSearch := tot_cOkSearch' PA_cur_zero

theorem tot_cConst' {k : ℕ} : ∀ m : ℕ, TotP (cConst k m)
  | 0 => tot_zero _
  | m + 1 => tot_cAdd (tot_cConst' m) (tot_one _)

/-- the validity search has a zero at `i = Lf x`. -/
theorem PA_okSearch_zero (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (∃¹ zB cOkSearch v) := by
  refine totK tot_cLf'' (v := v) (fun {H1} s1 hL => ?_)
  rw [zB_shiftE]
  refine totK (tot_cLt (tot_cUnpair1 (tot_cSub tot_cCur' (tot_one 2))) (tot_cConst' (k := 2) 2)) (v := &0 :> fun j => Rew.shift (v j))
    (fun {H2} s2 hB => ?_)
  rw [zB_shiftE]
  refine zexI &1 ?_
  have hL2 := Hyp.conv (ψ := EvF cLf &1 (fun j => Rew.shift (Rew.shift (v j)))) (by rw [shift_EvF]; simp) (s2 hL)
  have hB2 : Hyp 𝗣𝗔 H2 (EvF (cLt (cUnpair1 (cSub cCur (Code.one 2))) (cConst 2 2)) &0 (&1 :> fun j => Rew.shift (Rew.shift (v j)))) :=
    Hyp.conv (by refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => ?_) x <;> simp) hB
  refine up2 (fun G a b => ?_) hL2 hB2
  unfold cOkSearch
  refine ev_cMul (a := ‘0’) (b := &0) ?_ b (PA_eq_symm_syn (PA_zero_mul_syn _))
  exact ev_cLt_f (by simpa using ev_proj (H := G) (&1 :> fun j => Rew.shift (Rew.shift (v j))) 0) (ev_lift a) (PA_lt_irrefl_syn _)

/-- `cInputLen` is PA-total (unconditionally). -/
theorem tot_cInputLen' : TotP cInputLen :=
  tot_cMul (tot_cEq (tot_rfind tot_cOkSearch'' PA_okSearch_zero) tot_cLf'') tot_cLf''

/-- **the pinned `c_poly`** (`inputLen x ^ k + k`) is PA-total (unconditionally). -/
theorem tot_c_poly' : TotP c_poly :=
  tot_cAdd (tot_comp2 _ tot_cPow' (tot_proj 1) (tot_comp _ _ tot_cInputLen' (fun i => by
    refine Fin.cases ?_ (fun j => j.elim0) i; exact tot_proj 0))) (tot_proj 1)

end CurZero


section ExVals
variable {H : Finset (Proposition ℒₒᵣ)}

/-- `PowE(0, b) = 1` in PA. -/
theorem PA_PowE_zero {a : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (ha : Hyp 𝗣𝗔 H (EvF Ex.PowE.code a (‘0’ :> w))) : Hyp 𝗣𝗔 H “!!a = 1” := by
  have h : Hyp 𝗣𝗔 H (EvF (cPrec (Code.one 1) (cMul (Code.proj 1) (Code.proj 2))) a (‘0’ :> w)) := ha
  have hf := ev_cPrec_zero (cf := Code.one 1) (cg := cMul (Code.proj 1) (Code.proj 2)) (a := a) (w := w)
    (tot_one 1) (tot_cMul (tot_proj 1) (tot_proj 2)) h
  exact up1 (fun G u => Hyp.conv (by simp) (ev_uniq (Code.one 1) (fun j => PA_eq_refl_syn _) u (ev_one (H := G) w))) hf

/-- `PowE(k+1, b) = PowE(k, b) · b` in PA. -/
theorem PA_PowE_succ {k a c : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (ha : Hyp 𝗣𝗔 H (EvF Ex.PowE.code a (k :> w))) (hc : Hyp 𝗣𝗔 H (EvF Ex.PowE.code c (‘!!k + 1’ :> w))) :
    Hyp 𝗣𝗔 H “!!c = !!a * !!(w 0)” := by
  have st := ev_cPrec_succ (cf := Code.one 1) (cg := cMul (Code.proj 1) (Code.proj 2)) (a := a) (b := c) (y := k) (w := w)
    (tot_one 1) (tot_cMul (tot_proj 1) (tot_proj 2)) ha hc
  refine up1 (fun G u => ev_uniq _ (fun j => PA_eq_refl_syn _) u ?_) st
  exact ev_cMul (by simpa using ev_proj (H := G) (k :> a :> w) 1) (by simpa using ev_proj (H := G) (k :> a :> w) 2) (PA_eq_refl_syn _)

/-- `CntE(0, x) = 0` in PA. -/
theorem PA_CntE_zero {a : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (ha : Hyp 𝗣𝗔 H (EvF Ex.CntE.code a (‘0’ :> w))) : Hyp 𝗣𝗔 H “!!a = 0” := by
  have hf := ev_cPrec_zero (cf := Ex.zero.code) (cg := (Ex.add (Ex.var 1) (Ex.nth (Ex.var 2) (Ex.var 0))).code) (a := a) (w := w)
    (tot_Ex_code' _) (tot_Ex_code' _) ha
  exact up1 (fun G u => Hyp.conv (by simp) (ev_uniq (Code.zero 1) (fun j => PA_eq_refl_syn _) u (ev_zero (H := G) w))) hf

/-- `CntE(n+1, x) = CntE(n, x) + nth(x, n)` in PA. -/
theorem PA_CntE_succ {m a c d : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (ha : Hyp 𝗣𝗔 H (EvF Ex.CntE.code a (m :> w))) (hc : Hyp 𝗣𝗔 H (EvF Ex.CntE.code c (‘!!m + 1’ :> w)))
    (hd : Hyp 𝗣𝗔 H (EvF (Ex.nth (Ex.var 2) (Ex.var 0) : Ex 3).code d (m :> a :> w))) :
    Hyp 𝗣𝗔 H “!!c = !!a + !!d” := by
  have st := ev_cPrec_succ (cf := Ex.zero.code) (cg := (Ex.add (Ex.var 1) (Ex.nth (Ex.var 2) (Ex.var 0))).code)
    (a := a) (b := c) (y := m) (w := w) (tot_Ex_code' _) (tot_Ex_code' _) ha hc
  refine up2 (fun G u v => ev_uniq _ (fun j => PA_eq_refl_syn _) u ?_) st hd
  exact ev_cAdd (by have h1 := ev_proj (H := G) (m :> a :> w) 1; simp at h1; exact h1) v (PA_eq_refl_syn _)

end ExVals

end PCNPStep2.CU
