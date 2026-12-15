import Audit.PAList

/-! # the value of the pinned `len` program (`LenE`, a bounded minimisation over `drop`) on a list
code with the facts of `true^e false^k`, inside 𝗣𝗔; purely syntactic (LK2 `Hyp` derivations). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)

namespace PCNPStep2.CU
open PCNPStep2.Pin

section LenCodes
variable {H : Finset (Proposition ℒₒᵣ)}

abbrev cBm : Code 2 := (Ex.BminE (Ex.drop (Ex.var 1) (Ex.var 0)) : Ex 2).code
abbrev cBp : Code 3 := (Ex.subst0 (Ex.drop (Ex.var 1) (Ex.var 0) : Ex 2) (Ex.var 0) (fun j => Ex.var j.succ.succ) : Ex 3).code
abbrev cBi : Code 3 := (Ex.ifz (Ex.subst0 (Ex.drop (Ex.var 1) (Ex.var 0) : Ex 2) (Ex.var 0) (fun j => Ex.var j.succ.succ))
  (Ex.var 0) (Ex.add (Ex.var 0) Ex.one) : Ex 3).code
abbrev cBg : Code 3 := (Ex.ifz (Ex.eq (Ex.var 1) (Ex.var 0)) (Ex.var 1)
  (Ex.ifz (Ex.subst0 (Ex.drop (Ex.var 1) (Ex.var 0) : Ex 2) (Ex.var 0) (fun j => Ex.var j.succ.succ))
    (Ex.var 0) (Ex.add (Ex.var 0) Ex.one)) : Ex 3).code

lemma cBm_eq : cBm = cPrec (Code.zero 1) cBg := rfl
lemma cBg_eq : cBg = cIfz (cEq (Code.proj 1) (Code.proj 0)) (Code.proj 1) cBi := rfl
lemma cBi_eq : cBi = cIfz cBp (Code.proj 0) (cAdd (Code.proj 0) (Code.one 3)) := rfl
lemma cBp_eq : cBp = Code.comp (Code.comp cDr (fun i => (![(Ex.var 0 : Ex 2), Ex.var 1] i).code))
    (fun i => ((Matrix.vecCons (Ex.var 0) (fun j => Ex.var j.succ.succ) : Fin 2 → Ex 3) i).code) := rfl

theorem tot_cBm : TotP cBm := tot_Ex_code' _
theorem tot_cBg : TotP cBg := tot_Ex_code' _
theorem tot_cBi : TotP cBi := tot_Ex_code' _

theorem pj3 (i a x : SyntacticTerm ℒₒᵣ) (t : Fin 3) : Hyp PAm H (EvF (Code.proj t) ((i :> a :> ![x]) t) (i :> a :> ![x])) :=
  ev_proj _ t

/-- the minimisation predicate `drop(i, x)` read at `(i, b, x)`. -/
theorem ev_Bp {i a x d : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (EvF cDr d (i :> ![x]))) : Hyp PAm H (EvF cBp d (i :> a :> ![x])) := by
  rw [cBp_eq]
  refine ev_comp _ _ ![i, x] (fun t => ?_) ?_
  · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) t
    · exact pj3 i a x 0
    · exact pj3 i a x 2
  · refine ev_comp _ _ ![i, x] (fun t => ?_) (Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) h)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) t
    · exact ev_proj ![i, x] 0
    · exact ev_proj ![i, x] 1

theorem ev_cIfz_z' {k : ℕ} {a b c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {yb : SyntacticTerm ℒₒᵣ} (tc : TotP c)
    (ha : Hyp 𝗣𝗔 H (EvF a ‘0’ v)) (hb : Hyp 𝗣𝗔 H (EvF b yb v)) : Hyp 𝗣𝗔 H (EvF (cIfz a b c) yb v) := by
  refine totK tc (v := v) (fun {H1} s1 hc => ?_)
  rw [shift_EvF]
  have ha1 : Hyp 𝗣𝗔 H1 (EvF a ‘0’ (fun i => Rew.shift (v i))) := Hyp.conv (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) rfl) (s1 ha)
  have hb1 : Hyp 𝗣𝗔 H1 (EvF b (Rew.shift yb) (fun i => Rew.shift (v i))) := Hyp.conv (by rw [shift_EvF]) (s1 hb)
  exact up3 (fun _ p q r => ev_cIfz_z p q r) ha1 hb1 hc

theorem ev_cIfz_p' {k : ℕ} {a b c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {t yc : SyntacticTerm ℒₒᵣ} (tb : TotP b)
    (ha : Hyp 𝗣𝗔 H (EvF a t v)) (hp : Hyp 𝗣𝗔 H “0 < !!t”) (hc : Hyp 𝗣𝗔 H (EvF c yc v)) : Hyp 𝗣𝗔 H (EvF (cIfz a b c) yc v) := by
  refine totK tb (v := v) (fun {H1} s1 hb => ?_)
  rw [shift_EvF]
  have ha1 : Hyp 𝗣𝗔 H1 (EvF a (Rew.shift t) (fun i => Rew.shift (v i))) := Hyp.conv (by rw [shift_EvF]) (s1 ha)
  have hp1 : Hyp 𝗣𝗔 H1 “0 < !!(Rew.shift t)” := Hyp.conv (by simp) (s1 hp)
  have hc1 : Hyp 𝗣𝗔 H1 (EvF c (Rew.shift yc) (fun i => Rew.shift (v i))) := Hyp.conv (by rw [shift_EvF]) (s1 hc)
  exact up3 (fun _ p q r => ev_cIfz_p p.andL p.andR q r) (Hyp.andI ha1 hp1) hb hc1

/-- the minimisation step keeps an earlier hit: `b ≠ i ⇒ g(i, b, x) = b`. -/
theorem bg_keep {i a x : SyntacticTerm ℒₒᵣ} (he : Hyp 𝗣𝗔 H (∼“!!a = !!i”)) : Hyp 𝗣𝗔 H (EvF cBg a (i :> a :> ![x])) := by
  rw [cBg_eq]
  exact ev_cIfz_z' tot_cBi (up1 (fun _ u => ev_cEq_f (pj3 i a x 1) (pj3 i a x 0) u) he) (up (pj3 i a x 1))

/-- the minimisation step moves on past a nonzero `drop(i, x)`: `b = i, drop(i,x) = d > 0 ⇒ g = i + 1`. -/
theorem bg_step {i a x d : SyntacticTerm ℒₒᵣ} (he : Hyp 𝗣𝗔 H “!!a = !!i”) (hd : Hyp 𝗣𝗔 H (EvF cDr d (i :> ![x])))
    (hp : Hyp 𝗣𝗔 H “0 < !!d”) : Hyp 𝗣𝗔 H (EvF cBg ‘!!i + 1’ (i :> a :> ![x])) := by
  rw [cBg_eq]
  refine ev_cIfz_p' (tot_proj 1) (up1 (fun _ u => ev_cEq_t (pj3 i a x 1) (pj3 i a x 0) u) he) (up PA_zero_lt_one_syn) ?_
  rw [cBi_eq]
  refine ev_cIfz_p' (tot_proj 0) (up1 (fun _ u => ev_Bp u) hd) hp ?_
  exact up (ev_cAdd (pj3 i a x 0) (ev_one _) (PA_eq_refl_syn _))

/-- the minimisation step stops at a zero `drop(i, x)`: `b = i, drop(i,x) = 0 ⇒ g = i`. -/
theorem bg_stop {i a x : SyntacticTerm ℒₒᵣ} (he : Hyp 𝗣𝗔 H “!!a = !!i”) (hd : Hyp 𝗣𝗔 H (EvF cDr ‘0’ (i :> ![x]))) :
    Hyp 𝗣𝗔 H (EvF cBg i (i :> a :> ![x])) := by
  rw [cBg_eq]
  refine ev_cIfz_p' (tot_proj 1) (up1 (fun _ u => ev_cEq_t (pj3 i a x 1) (pj3 i a x 0) u) he) (up PA_zero_lt_one_syn) ?_
  rw [cBi_eq]
  exact ev_cIfz_z' (tot_cAdd (tot_proj 0) (tot_one 3)) (up1 (fun _ u => ev_Bp u) hd) (up (pj3 i a x 0))

theorem bm_zero {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (EvF cBm ‘0’ (‘0’ :> ![x])) := by
  refine totK tot_cBm (v := ‘0’ :> ![x]) (fun {H1} s1 h => ?_)
  have h' : Hyp 𝗣𝗔 H1 (EvF (cPrec (Code.zero 1) cBg) &0 (‘0’ :> ![Rew.shift x])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) h
  have z := ev_cPrec_zero (cf := Code.zero 1) (cg := cBg) (a := &0) (w := ![Rew.shift x]) (tot_zero 1) tot_cBg h'
  have e0 := up1 (fun _ u => ev_uniq (Code.zero 1) (fun j => PA_eq_refl_syn _) u (ev_zero _)) z
  refine Hyp.conv (φ := EvF cBm ‘0’ (‘0’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
  exact up2 (fun _ u v => ev_congr cBm u (fun j => PA_eq_refl_syn _) v) e0 h'

theorem bm_succ {i a c x : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (EvF cBm a (i :> ![x]))) (hc : Hyp 𝗣𝗔 H (EvF cBm c (‘!!i + 1’ :> ![x]))) :
    Hyp 𝗣𝗔 H (EvF cBg c (i :> a :> ![x])) :=
  ev_cPrec_succ (cf := Code.zero 1) (cg := cBg) (a := a) (b := c) (y := i) (w := ![x]) (tot_zero 1) tot_cBg ha hc

end LenCodes

section Bound
variable {H : Finset (Proposition ℒₒᵣ)}

/-- the tail of a nonzero code is smaller: `0 < d, tl d = t ⇒ t < d`. -/
theorem tl_lt {d t : SyntacticTerm ℒₒᵣ} (hp : Hyp 𝗣𝗔 H “0 < !!d”) (ht : Hyp 𝗣𝗔 H (EvF cTl t ![d])) : Hyp 𝗣𝗔 H “!!t < !!d” := by
  refine Hyp.exK (up1 (fun _ u => PA_pred_ex_syn u) hp) (fun {H1} s1 hP => ?_)
  have hP1 := Hyp.conv (ψ := “&0 + 1 = !!(Rew.shift d)”) (by simp) hP
  refine Hyp.conv (φ := “!!(Rew.shift t) < !!(Rew.shift d)”) (by simp) ?_
  refine Hyp.exK (PA_pairS_surj (H := H1) &0) (fun {H2} s2 h2 => ?_)
  have h2' := Hyp.conv (ψ := ∃¹ pairS &1 &0 #0) (by simp [pairS]) h2
  refine Hyp.conv (φ := “!!(Rew.shift (Rew.shift t)) < !!(Rew.shift (Rew.shift d))”) (by unfold Rewriting.shift; simp) ?_
  refine Hyp.exK h2' (fun {H3} s3 hp3 => ?_)
  have hp' := Hyp.conv (ψ := pairS &2 &1 &0) (by simp [pairS]) hp3
  have hP3 := Hyp.conv (ψ := “&2 + 1 = !!(Rew.shift (Rew.shift (Rew.shift d)))”) (by unfold Rewriting.shift; simp) (s3 (s2 hP1))
  have ht3 : Hyp 𝗣𝗔 H3 (EvF cTl (Rew.shift (Rew.shift (Rew.shift t))) ![Rew.shift (Rew.shift (Rew.shift d))]) :=
    Hyp.conv (by rw [shift_EvF, shift_EvF, shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j; simp) (s3 (s2 (s1 ht)))
  refine Hyp.conv (φ := “!!(Rew.shift (Rew.shift (Rew.shift t))) < !!(Rew.shift (Rew.shift (Rew.shift d)))”) (by unfold Rewriting.shift; simp) ?_
  refine up3 (fun _ u v w => ?_) hp' hP3 ht3
  have tl := ev_tl_cons u (PA_eq_symm_syn v)
  have q := ev_uniq cTl (fun j => PA_eq_refl_syn _) w tl
  have lt := PA_lt_of_le_of_lt_syn (pair_snd_le u) (PA_lt_add_pos_syn (t := &2) PA_zero_lt_one_syn)
  exact PA_lt_congr_syn (PA_eq_symm_syn q) v lt

/-- `≤` as a formula at any level. -/
def leF {l : ℕ} (a b : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l := “!!a = !!b” ⋎ “!!a < !!b”

@[simp] lemma rew_leF {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (a b : Semiterm ℒₒᵣ ℕ l) : ω ▹ leF a b = leF (ω a) (ω b) := by
  unfold leF; simp

lemma leF_zero (a b : SyntacticTerm ℒₒᵣ) : leF a b = le a b := rfl

/-- `∃ d, drop(i, x) = d ∧ d + i ≤ x`. -/
def dbS {l : ℕ} (x i : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  ∃¹ (EvK cDr #0 (Rew.bShift i :> ![Rew.bShift x]) ⋏ leF ‘#0 + !!(Rew.bShift i)’ (Rew.bShift x))

@[simp] lemma rew_dbS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x i : Semiterm ℒₒᵣ ℕ l) : ω ▹ dbS x i = dbS (ω x) (ω i) := by
  unfold dbS; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem dbS_intro {T : ArithmeticTheory} {x i d : SyntacticTerm ℒₒᵣ} (h1 : Hyp T H (EvF cDr d (i :> ![x])))
    (h2 : Hyp T H (le ‘!!d + !!i’ x)) : Hyp T H (dbS x i) := by
  unfold dbS
  refine Hyp.exI d (Hyp.conv ?_ (Hyp.andI h1 h2))
  simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rw [← EvK_zero, ← leF_zero]; constructor
  · refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
  · simp

theorem dbS_elim {T : ArithmeticTheory} {x i : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (h : Hyp T H (dbS x i))
    (k : ∀ {H'}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) →
      Hyp T H' (EvF cDr &0 (Rew.shift i :> ![Rew.shift x])) → Hyp T H' (le ‘&0 + !!(Rew.shift i)’ (Rew.shift x)) →
      Hyp T H' (Rewriting.shift χ)) : Hyp T H χ := by
  unfold dbS at h
  refine Hyp.exK h (fun {H1} s1 h1 => ?_)
  have h1' := Hyp.conv (ψ := EvK cDr &0 (Rew.shift i :> ![Rew.shift x]) ⋏ leF ‘&0 + !!(Rew.shift i)’ (Rew.shift x))
    (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) h1
  exact k s1 h1'.andL h1'.andR

/-- bound invariant: `i < s+1 → dbS x i`. -/
def bdS {l : ℕ} (x s i : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l := “!!i < !!s + 1” 🡒 dbS x i

@[simp] lemma rew_bdS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x s i : Semiterm ℒₒᵣ ℕ l) : ω ▹ bdS x s i = bdS (ω x) (ω s) (ω i) := by
  unfold bdS; simp

theorem bd_phase {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (∀¹ bdS (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := bdS x ‘!!e + !!k’ ‘0’) (by simp) ?_
    unfold bdS
    refine Hyp.impI (dbS_intro drop_zero (Hyp.orIL (up (PA_add_zero_syn _))))
  · have hf1 : Hyp 𝗣𝗔 (H.image Rewriting.shift) (factsS (Rew.shift x) (Rew.shift e) (Rew.shift k)) :=
      Hyp.conv (by unfold Rewriting.shift; simp) (Hyp.shift hf)
    refine Hyp.allI (Hyp.conv (φ := bdS (Rew.shift x) ‘!!(Rew.shift e) + !!(Rew.shift k)’ &0 🡒 bdS (Rew.shift x) ‘!!(Rew.shift e) + !!(Rew.shift k)’ ‘&0 + 1’) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
    refine Hyp.impI (Hyp.intro_use (fun ih => ?_))
    unfold bdS at ih ⊢
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have l0 : Hyp 𝗣𝗔 _ “&0 < !!(Rew.shift e) + !!(Rew.shift k)” := up1 (fun _ u => PA_lt_of_succ_le_syn (PA_lt_succ_le_syn u)) l
    have iv := (Hyp.wkAs' ih l).mp (up1 (fun _ u => PA_lt_succ_of_lt_syn u) l0)
    have hf2 := Hyp.wkAs' (Hyp.wkAs' hf1 ih) l
    have df := factsS_at hf2 l0
    refine dbS_elim iv (fun {H1} s1 hd hle => ?_)
    have hd1 : Hyp 𝗣𝗔 H1 (EvF cDr &0 (&1 :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hd
    have hle1 : Hyp 𝗣𝗔 H1 (le ‘&0 + &1’ (Rew.shift (Rew.shift x))) := Hyp.conv (by simp) hle
    have df1 := Hyp.conv (ψ := dfS (Rew.shift (Rew.shift x)) (Rew.shift (Rew.shift e)) &1) (by unfold Rewriting.shift; simp) (s1 df)
    refine Hyp.conv (φ := dbS (Rew.shift (Rew.shift x)) ‘&1 + 1’) (by unfold Rewriting.shift; simp) ?_
    refine dfS_elim df1 (fun {H2} s2 hd2 hp2 _ => ?_)
    have hd2' : Hyp 𝗣𝗔 H2 (EvF cDr &0 (&2 :> ![Rew.shift (Rew.shift (Rew.shift x))])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hd2
    have hdd : Hyp 𝗣𝗔 H2 (EvF cDr &1 (&2 :> ![Rew.shift (Rew.shift (Rew.shift x))])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s2 hd1)
    have hle2 := Hyp.conv (ψ := le ‘&1 + &2’ (Rew.shift (Rew.shift (Rew.shift x)))) (by unfold Rewriting.shift; simp) (s2 hle1)
    have eqd := up2 (fun _ u v => ev_uniq cDr (fun j => PA_eq_refl_syn _) u v) hdd hd2'
    have hpos : Hyp 𝗣𝗔 H2 “0 < &1” := up2 (fun _ u v => PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn u) v) eqd hp2
    refine Hyp.conv (φ := dbS (Rew.shift (Rew.shift (Rew.shift x))) ‘&2 + 1’) (by unfold Rewriting.shift; simp) ?_
    refine totK tot_cTl (v := ![&1]) (fun {H3} s3 ht => ?_)
    have ht3 : Hyp 𝗣𝗔 H3 (EvF cTl &0 ![&2]) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ht
    have hdd3 : Hyp 𝗣𝗔 H3 (EvF cDr &2 (&3 :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift x)))])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s3 hdd)
    have hle3 := Hyp.conv (ψ := le ‘&2 + &3’ (Rew.shift (Rew.shift (Rew.shift (Rew.shift x))))) (by unfold Rewriting.shift; simp) (s3 hle2)
    have hpos3 := Hyp.conv (ψ := “0 < &2”) (by unfold Rewriting.shift; simp) (s3 hpos)
    have lt := tl_lt hpos3 ht3
    refine Hyp.conv (φ := dbS (Rew.shift (Rew.shift (Rew.shift (Rew.shift x)))) ‘&3 + 1’) (by unfold Rewriting.shift; simp) ?_
    refine dbS_intro (d := &0) (drop_succ hdd3 ht3) ?_
    refine up2 (fun G u v => ?_) lt hle3
    have q : Hyp PAm G “(&0 + 1) + &3 = &0 + (&3 + 1)” := PA_eq_trans_syn (idx_cons1 _ _) (PA_eq_symm_syn (idx_cons0 _ _))
    exact PA_le_congr_syn q (PA_eq_refl_syn _) (PA_le_trans_syn (le_add_right &3 (PA_succ_le_le_syn u)) v)

/-- the list code bounds its length: `e + k ≤ x`. -/
theorem PA_len_bound {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) : Hyp 𝗣𝗔 H (le ‘!!e + !!k’ x) := by
  have p := Hyp.conv (ψ := bdS x ‘!!e + !!k’ ‘!!e + !!k’) (by simp) (Hyp.allE (bd_phase hf) ‘!!e + !!k’)
  unfold bdS at p
  refine dbS_elim (p.mp (up (PA_lt_add_pos_syn PA_zero_lt_one_syn))) (fun {H1} s1 _ hle => ?_)
  refine Hyp.conv (φ := le ‘!!(Rew.shift e) + !!(Rew.shift k)’ (Rew.shift x)) (by simp) ?_
  have hle' : Hyp 𝗣𝗔 H1 (le ‘&0 + (!!(Rew.shift e) + !!(Rew.shift k))’ (Rew.shift x)) := Hyp.conv (by simp) hle
  exact up1 (fun _ u => PA_le_trans_syn (PA_le_congr_syn (PA_eq_refl_syn _) (PA_add_comm_syn _ _) (PA_le_add_syn _ &0)) u) hle'

end Bound

section LenPhases
variable {H : Finset (Proposition ℒₒᵣ)}

/-- phase L1 invariant: `n < s+1 → Bmin(n, x) = n`. -/
def b1S {l : ℕ} (x s n : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l := “!!n < !!s + 1” 🡒 EvK cBm n (n :> ![x])

@[simp] lemma rew_b1S {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x s n : Semiterm ℒₒᵣ ℕ l) : ω ▹ b1S x s n = b1S (ω x) (ω s) (ω n) := by
  unfold b1S; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

/-- phase L3 invariant: `Bmin((s+1)+j, x) = s`. -/
def b3S {l : ℕ} (x s j : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l := EvK cBm s (‘(!!s + 1) + !!j’ :> ![x])

@[simp] lemma rew_b3S {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x s j : Semiterm ℒₒᵣ ℕ l) : ω ▹ b3S x s j = b3S (ω x) (ω s) (ω j) := by
  unfold b3S; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem bm_phase1 {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (∀¹ b1S (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := b1S x ‘!!e + !!k’ ‘0’) (by simp) ?_
    unfold b1S
    exact Hyp.impI (Hyp.conv (by rw [EvK_zero]) (bm_zero.wk (Finset.subset_insert _ _)))
  · have hf1 : Hyp 𝗣𝗔 (H.image Rewriting.shift) (factsS (Rew.shift x) (Rew.shift e) (Rew.shift k)) :=
      Hyp.conv (by unfold Rewriting.shift; simp) (Hyp.shift hf)
    refine Hyp.allI (Hyp.conv (φ := b1S (Rew.shift x) ‘!!(Rew.shift e) + !!(Rew.shift k)’ &0 🡒 b1S (Rew.shift x) ‘!!(Rew.shift e) + !!(Rew.shift k)’ ‘&0 + 1’) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
    refine Hyp.impI (Hyp.intro_use (fun ih => ?_))
    unfold b1S at ih ⊢
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have l0 : Hyp 𝗣𝗔 _ “&0 < !!(Rew.shift e) + !!(Rew.shift k)” := up1 (fun _ u => PA_lt_of_succ_le_syn (PA_lt_succ_le_syn u)) l
    have iv : Hyp 𝗣𝗔 _ (EvF cBm &0 (&0 :> ![Rew.shift x])) :=
      Hyp.conv (by rw [EvK_zero]) ((Hyp.wkAs' ih l).mp (up1 (fun _ u => PA_lt_succ_of_lt_syn u) l0))
    have hf2 := Hyp.wkAs' (Hyp.wkAs' hf1 ih) l
    have df := factsS_at hf2 l0
    refine Hyp.conv (φ := EvF cBm ‘&0 + 1’ (‘&0 + 1’ :> ![Rew.shift x])) (by rw [EvK_zero]) ?_
    refine dfS_elim df (fun {H1} s1 hd hp _ => ?_)
    have hd1 : Hyp 𝗣𝗔 H1 (EvF cDr &0 (&1 :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hd
    have iv1 : Hyp 𝗣𝗔 H1 (EvF cBm &1 (&1 :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s1 iv)
    refine Hyp.conv (φ := EvF cBm ‘&1 + 1’ (‘&1 + 1’ :> ![Rew.shift (Rew.shift x)])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    refine totK tot_cBm (v := ‘&1 + 1’ :> ![Rew.shift (Rew.shift x)]) (fun {H2} s2 hc => ?_)
    have hc2 : Hyp 𝗣𝗔 H2 (EvF cBm &0 (‘&2 + 1’ :> ![Rew.shift (Rew.shift (Rew.shift x))])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hc
    have iv2 : Hyp 𝗣𝗔 H2 (EvF cBm &2 (&2 :> ![Rew.shift (Rew.shift (Rew.shift x))])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s2 iv1)
    have hd2 : Hyp 𝗣𝗔 H2 (EvF cDr &1 (&2 :> ![Rew.shift (Rew.shift (Rew.shift x))])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s2 hd1)
    have hp2 := Hyp.conv (ψ := “0 < &1”) (by simp) (s2 hp)
    have g1 := bm_succ iv2 hc2
    have g2 := bg_step (a := &2) (up (PA_eq_refl_syn _)) hd2 hp2
    have eq := up2 (fun _ u v => ev_uniq cBg (fun j => PA_eq_refl_syn _) u v) g1 g2
    refine Hyp.conv (φ := EvF cBm ‘&2 + 1’ (‘&2 + 1’ :> ![Rew.shift (Rew.shift (Rew.shift x))])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    exact up2 (fun _ u v => ev_congr cBm u (fun j => PA_eq_refl_syn _) v) eq hc2

/-- phase L2: `Bmin(s+1, x) = s` for `s = e + k`. -/
theorem bm_phase2 {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (EvF cBm ‘!!e + !!k’ (‘(!!e + !!k) + 1’ :> ![x])) := by
  have p := Hyp.conv (ψ := b1S x ‘!!e + !!k’ ‘!!e + !!k’) (by simp) (Hyp.allE (bm_phase1 hf) ‘!!e + !!k’)
  unfold b1S at p
  have iv : Hyp 𝗣𝗔 H (EvF cBm ‘!!e + !!k’ (‘!!e + !!k’ :> ![x])) := Hyp.conv (by rw [EvK_zero]) (p.mp (up (PA_lt_add_pos_syn PA_zero_lt_one_syn)))
  have hend := factsS_end hf
  refine totK tot_cBm (v := ‘(!!e + !!k) + 1’ :> ![x]) (fun {H1} s1 hc => ?_)
  have hc1 : Hyp 𝗣𝗔 H1 (EvF cBm &0 (‘(!!(Rew.shift e) + !!(Rew.shift k)) + 1’ :> ![Rew.shift x])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hc
  have iv1 : Hyp 𝗣𝗔 H1 (EvF cBm ‘!!(Rew.shift e) + !!(Rew.shift k)’ (‘!!(Rew.shift e) + !!(Rew.shift k)’ :> ![Rew.shift x])) :=
    Hyp.conv (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s1 iv)
  have hend1 : Hyp 𝗣𝗔 H1 (EvF cDr ‘0’ (‘!!(Rew.shift e) + !!(Rew.shift k)’ :> ![Rew.shift x])) := Hyp.conv (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s1 hend)
  have g1 := bm_succ iv1 hc1
  have g2 := bg_stop (a := ‘!!(Rew.shift e) + !!(Rew.shift k)’) (up (PA_eq_refl_syn _)) hend1
  have eq := up2 (fun _ u v => ev_uniq cBg (fun j => PA_eq_refl_syn _) u v) g1 g2
  refine Hyp.conv (φ := EvF cBm ‘!!(Rew.shift e) + !!(Rew.shift k)’ (‘(!!(Rew.shift e) + !!(Rew.shift k)) + 1’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
  exact up2 (fun _ u v => ev_congr cBm u (fun j => PA_eq_refl_syn _) v) eq hc1

theorem ne_succ_add (s j : SyntacticTerm ℒₒᵣ) : Hyp PAm H (∼“!!s = (!!s + 1) + !!j”) := by
  refine Hyp.notI (Hyp.intro_use (fun q => ?_))
  exact Hyp.absurd (PA_lt_congr_syn q (PA_eq_refl_syn _) (PA_lt_of_lt_of_le_syn (PA_lt_add_pos_syn (t := s) PA_zero_lt_one_syn) (PA_le_add_syn ‘!!s + 1’ j))) (PA_lt_irrefl_syn _)

/-- phase L3: `∀ j, Bmin((s+1)+j, x) = s` for `s = e + k`. -/
theorem bm_phase3 {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (∀¹ b3S (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := b3S x ‘!!e + !!k’ ‘0’) (by simp) ?_
    unfold b3S
    refine Hyp.conv (by rw [EvK_zero]) ?_
    refine up1 (fun _ u => ev_congr cBm (v := ‘(!!e + !!k) + 1’ :> ![x]) (v' := ‘((!!e + !!k) + 1) + 0’ :> ![x]) (PA_eq_refl_syn _) (fun j => ?_) u) (bm_phase2 hf)
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using PA_eq_symm_syn (PA_add_zero_syn _)
    · fin_cases j; simpa using PA_eq_refl_syn _
  · refine Hyp.allI (Hyp.conv (φ := b3S (Rew.shift x) ‘!!(Rew.shift e) + !!(Rew.shift k)’ &0 🡒 b3S (Rew.shift x) ‘!!(Rew.shift e) + !!(Rew.shift k)’ ‘&0 + 1’) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
    refine Hyp.impI (Hyp.intro_use (fun ih => ?_))
    unfold b3S at ih ⊢
    have iv : Hyp 𝗣𝗔 _ (EvF cBm ‘!!(Rew.shift e) + !!(Rew.shift k)’ (‘((!!(Rew.shift e) + !!(Rew.shift k)) + 1) + &0’ :> ![Rew.shift x])) :=
      Hyp.conv (by rw [EvK_zero]) ih
    refine Hyp.conv (φ := EvF cBm ‘!!(Rew.shift e) + !!(Rew.shift k)’ (‘((!!(Rew.shift e) + !!(Rew.shift k)) + 1) + (&0 + 1)’ :> ![Rew.shift x])) (by rw [EvK_zero]) ?_
    refine totK tot_cBm (v := ‘(((!!(Rew.shift e) + !!(Rew.shift k)) + 1) + &0) + 1’ :> ![Rew.shift x]) (fun {H1} s1 hc => ?_)
    have hc1 : Hyp 𝗣𝗔 H1 (EvF cBm &0 (‘(((!!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))) + 1) + &1) + 1’ :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hc
    have iv1 : Hyp 𝗣𝗔 H1 (EvF cBm ‘!!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))’ (‘((!!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))) + 1) + &1’ :> ![Rew.shift (Rew.shift x)])) :=
      Hyp.conv (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s1 iv)
    have g1 := bm_succ iv1 hc1
    have g2 := bg_keep (H := H1) (i := ‘((!!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))) + 1) + &1’) (x := Rew.shift (Rew.shift x)) (up (ne_succ_add _ _))
    have eq := up2 (fun _ u v => ev_uniq cBg (fun j => PA_eq_refl_syn _) u v) g1 g2
    refine Hyp.conv (φ := EvF cBm ‘!!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))’ (‘((!!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))) + 1) + (&1 + 1)’ :> ![Rew.shift (Rew.shift x)])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    refine up2 (fun _ u v => ev_congr cBm (v := ‘(((!!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))) + 1) + &1) + 1’ :> ![Rew.shift (Rew.shift x)]) (v' := ‘((!!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))) + 1) + (&1 + 1)’ :> ![Rew.shift (Rew.shift x)]) u (fun j => ?_) v) eq hc1
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using PA_eq_symm_syn (idx_cons0 _ _)
    · fin_cases j; simpa using PA_eq_refl_syn _

theorem bm_at_j {G : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (j : SyntacticTerm ℒₒᵣ)
    (hall : Hyp 𝗣𝗔 G (∀¹ b3S (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0))
    (q : Hyp 𝗣𝗔 G “((!!e + !!k) + 1) + !!j = !!x + 1”) : Hyp 𝗣𝗔 G (EvF cBm ‘!!e + !!k’ (‘!!x + 1’ :> ![x])) := by
  have p := Hyp.conv (ψ := b3S x ‘!!e + !!k’ j) (by simp) (Hyp.allE hall j)
  unfold b3S at p
  have p' : Hyp 𝗣𝗔 G (EvF cBm ‘!!e + !!k’ (‘((!!e + !!k) + 1) + !!j’ :> ![x])) := Hyp.conv (by rw [EvK_zero]) p
  refine up2 (fun _ u v => ev_congr cBm (v := ‘((!!e + !!k) + 1) + !!j’ :> ![x]) (v' := ‘!!x + 1’ :> ![x]) (PA_eq_refl_syn _) (fun j => ?_) v) q p'
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa using u
  · fin_cases j; simpa using PA_eq_refl_syn _

/-- `Bmin(x+1, x) = e + k`. -/
theorem bm_at_len {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (EvF cBm ‘!!e + !!k’ (‘!!x + 1’ :> ![x])) := by
  have all := bm_phase3 hf
  refine Hyp.orE (PA_len_bound hf) (Hyp.intro_use (fun q => ?_)) (Hyp.intro_use (fun l => ?_))
  · refine bm_at_j ‘0’ (Hyp.wkAs' all q) (up1 (fun _ u => PA_eq_trans_syn (PA_add_zero_syn _) (PA_add_congr_syn u (PA_eq_refl_syn _))) q)
  · refine Hyp.exK (up1 (fun _ u => PA_add_eq_of_lt_syn u) l) (fun {H1} s1 hj => ?_)
    have hj' := Hyp.conv (ψ := “&0 < !!(Rew.shift x) + 1” ⋏ “(!!(Rew.shift e) + !!(Rew.shift k)) + &0 = !!(Rew.shift x)”) (by simp) hj
    have all1 := Hyp.conv (ψ := ∀¹ b3S (Rew.bShift (Rew.shift x)) (Rew.bShift ‘!!(Rew.shift e) + !!(Rew.shift k)’) #0) (by unfold Rewriting.shift; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) (s1 (Hyp.wkAs' all l))
    refine Hyp.conv (φ := EvF cBm ‘!!(Rew.shift e) + !!(Rew.shift k)’ (‘!!(Rew.shift x) + 1’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    refine bm_at_j &0 all1 (up1 (fun _ u => PA_eq_trans_syn (idx_cons1 _ _) (PA_add_congr_syn u.andR (PA_eq_refl_syn _))) hj')

/-- **the length of `encode(true^e false^k)`**: `LenE(x) = e + k`. -/
theorem PA_len_facts {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (EvF Ex.LenE.code ‘!!e + !!k’ ![x]) := by
  have hb := bm_at_len hf
  show Hyp 𝗣𝗔 H (EvF (Code.comp cBm (fun i => (![Ex.add (Ex.var 0) Ex.one, (Ex.var 0 : Ex 1)] i).code)) _ _)
  refine up1 (fun _ u => ev_comp _ _ ![‘!!x + 1’, x] (fun i => ?_) (Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) u)) hb
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i
  · show Hyp PAm _ (EvF (cAdd (Code.proj 0) (Code.one 1)) ‘!!x + 1’ ![x])
    exact ev_cAdd (by simpa using ev_proj ![x] 0) (ev_one _) (PA_eq_refl_syn _)
  · show Hyp PAm _ (EvF (Code.proj 0) x ![x])
    simpa using ev_proj ![x] 0

end LenPhases

section Encode
variable {H : Finset (Proposition ℒₒᵣ)}

abbrev cLenX : Code 1 := Ex.LenE.code
/-- `CntE(len x, x)`, the count read by `DiagE`. -/
abbrev cCntL : Code 1 := (Ex.app2 Ex.CntE (Ex.len (Ex.var 0)) (Ex.var 0) : Ex 1).code
/-- `len x − c` at `(c, x)`, the `k`-slot read by `DiagE`. -/
abbrev cLmC : Code 2 := (Ex.sub (Ex.len (Ex.var 1)) (Ex.var 0) : Ex 2).code

/-- `CntE(len x, x) = e`. -/
theorem PA_cntL_facts {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) : Hyp 𝗣𝗔 H (EvF cCntL e ![x]) := by
  show Hyp 𝗣𝗔 H (EvF (Code.comp cCnt (fun i => (![Ex.len (Ex.var 0), (Ex.var 0 : Ex 1)] i).code)) e ![x])
  refine up2 (fun G u v => ev_comp _ _ ![‘!!e + !!k’, x] (fun i => ?_) (Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) v)) (PA_len_facts hf) (PA_cnt_facts hf)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i
  · show Hyp PAm G (EvF (Code.comp cLenX (fun i => (![(Ex.var 0 : Ex 1)] i).code)) ‘!!e + !!k’ ![x])
    refine ev_comp _ _ ![x] (fun i => ?_) u
    refine Fin.cases ?_ (fun j => j.elim0) i
    show Hyp PAm G (EvF (Code.proj 0) x ![x]); simpa using ev_proj (H := G) ![x] 0
  · show Hyp PAm G (EvF (Code.proj 0) x ![x]); simpa using ev_proj (H := G) ![x] 0

/-- `len x − e = k`. -/
theorem PA_lmc_facts {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) : Hyp 𝗣𝗔 H (EvF cLmC k (e :> ![x])) := by
  show Hyp 𝗣𝗔 H (EvF (cSub (Code.comp cLenX (fun i => (![(Ex.var 1 : Ex 2)] i).code)) (Code.proj 0)) k (e :> ![x]))
  refine up1 (fun G u => ev_cSub (A := ‘!!e + !!k’) ?_ (by simpa using ev_proj (H := G) (e :> ![x]) 0) (PA_add_comm_syn _ _)) (PA_len_facts hf)
  refine ev_comp _ _ ![x] (fun i => ?_) u
  refine Fin.cases ?_ (fun j => j.elim0) i
  show Hyp PAm G (EvF (Code.proj 1) x (e :> ![x])); simpa using ev_proj (H := G) (e :> ![x]) 1

/-- the full encoding facts of `x` as `true^e false^k`: list facts, `len x = e + k`, `CntE(len x, x) = e`,
`len x − e = k`. -/
def encF {l : ℕ} (x e k : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  factsS x e k ⋏ (EvK cLenX ‘!!e + !!k’ ![x] ⋏ (EvK cCntL e ![x] ⋏ EvK cLmC k (e :> ![x])))

@[simp] lemma rew_encF {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x e k : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ encF x e k = encF (ω x) (ω e) (ω k) := by
  unfold encF; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
  refine ⟨?_, ?_, ?_⟩ <;> (refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift])

theorem encF_of_facts {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) : Hyp 𝗣𝗔 H (encF x e k) := by
  unfold encF
  exact Hyp.andI hf (Hyp.andI (PA_len_facts hf) (Hyp.andI (PA_cntL_facts hf) (PA_lmc_facts hf)))

/-- `∃ x, encF x e k`. -/
def exEnc {l : ℕ} (e k : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l := ∃¹ encF #0 (Rew.bShift e) (Rew.bShift k)

@[simp] lemma rew_exEnc {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (e k : Semiterm ℒₒᵣ ℕ l) : ω ▹ exEnc e k = exEnc (ω e) (ω k) := by
  unfold exEnc; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

/-- **existence with the count facts, for terms `e, k`**: `𝗣𝗔 ⊢ ∃ x, encF x e k`. -/
theorem PA_exEnc (e k : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (exEnc e k) := by
  have h := Hyp.conv (ψ := exF e k) (by simp) (Hyp.allE (PA_exF_all (H := H) k) e)
  refine exF_elim h (fun {H1} s1 hf => ?_)
  refine Hyp.conv (φ := exEnc (Rew.shift e) (Rew.shift k)) (by simp) ?_
  unfold exEnc
  exact Hyp.exI &0 (Hyp.conv (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) (encF_of_facts hf))

/-- **existence of `x = encode(true^e false^k)` with `cnt = e`, `len − cnt = k`, internally uniform in `e, k`**:
`𝗣𝗔 ⊢ ∀ k ∀ e ∃ x, encF x e k`. -/
theorem PA_exEnc_all2 : Hyp 𝗣𝗔 H (∀¹ ∀¹ exEnc #0 #1) := by
  refine Hyp.allI (Hyp.conv (φ := ∀¹ exEnc #0 (Rew.bShift &0)) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
  refine Hyp.allI (Hyp.conv (φ := exEnc &0 (Rew.shift &0)) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
  exact PA_exEnc &0 (Rew.shift &0)

end Encode

end PCNPStep2.CU
