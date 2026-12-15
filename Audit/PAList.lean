import Audit.PACur

/-! # List Bool codes inside 𝗣𝗔 (cons = pairing code + 1) and the values of the pinned list
programs (`tl`, `hd`, `drop`, `nth`, `CntE`) on them; purely syntactic (LK2 `Hyp` derivations). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)

namespace PCNPStep2.CU
open PCNPStep2.Pin

section ListCodes
variable {H : Finset (Proposition ℒₒᵣ)}

abbrev cTl : Code 1 := Ex.TlE.code
abbrev cHd : Code 1 := Ex.HdE.code
abbrev cDr : Code 2 := Ex.RecDropE.code
abbrev cDrG : Code 3 := (Ex.tl (Ex.var 1) : Ex 3).code

lemma cTl_eq : cTl = cIfz (Code.proj 0) (Code.zero 1) ((cUnpair2 (Code.proj 0)).comp fun i => (![Ex.sub (Ex.var 0) Ex.one] i).code) := rfl
lemma cHd_eq : cHd = cIfz (Code.proj 0) (Code.zero 1) ((cUnpair1 (Code.proj 0)).comp fun i => (![Ex.sub (Ex.var 0) Ex.one] i).code) := rfl
lemma cDr_eq : cDr = cPrec (Code.proj 0) cDrG := rfl

/-- the tail of a cons code. -/
theorem ev_tl_cons {Z b l x : SyntacticTerm ℒₒᵣ} (hp : Hyp PAm H (pairS Z b l)) (hx : Hyp PAm H “!!x = !!Z + 1”) :
    Hyp PAm H (EvF cTl l ![x]) := by
  rw [cTl_eq]
  have hpos : Hyp PAm H “0 < !!x” := PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn hx) (PA_zero_lt_succ_syn Z)
  refine ev_cIfz_p (by simpa using ev_proj (H := H) ![x] 0) hpos (ev_zero _) ?_
  refine ev_comp _ _ ![Z] (fun i => ?_) ?_
  · refine Fin.cases ?_ (fun j => j.elim0) i
    exact ev_cSub (by have h := ev_proj (H := H) ![x] 0; simp at h; exact h) (ev_one _) hx
  · exact (unp_of_pairS (by simpa using ev_proj (H := H) ![Z] 0) hp).andR

/-- the head of a cons code. -/
theorem ev_hd_cons {Z b l x : SyntacticTerm ℒₒᵣ} (hp : Hyp PAm H (pairS Z b l)) (hx : Hyp PAm H “!!x = !!Z + 1”) :
    Hyp PAm H (EvF cHd b ![x]) := by
  rw [cHd_eq]
  have hpos : Hyp PAm H “0 < !!x” := PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn hx) (PA_zero_lt_succ_syn Z)
  refine ev_cIfz_p (by simpa using ev_proj (H := H) ![x] 0) hpos (ev_zero _) ?_
  refine ev_comp _ _ ![Z] (fun i => ?_) ?_
  · refine Fin.cases ?_ (fun j => j.elim0) i
    exact ev_cSub (by have h := ev_proj (H := H) ![x] 0; simp at h; exact h) (ev_one _) hx
  · exact (unp_of_pairS (by simpa using ev_proj (H := H) ![Z] 0) hp).andL

theorem ev_drG {i a t : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (EvF cTl t ![a])) :
    Hyp PAm H (EvF cDrG t (i :> a :> w)) := by
  refine ev_comp _ _ ![a] (fun j => ?_) h
  refine Fin.cases ?_ (fun j => j.elim0) j
  have h := ev_proj (H := H) (i :> a :> w) 1; simp at h; exact h

theorem tot_cTl : TotP cTl := tot_Ex_code' _
theorem tot_cHd : TotP cHd := tot_Ex_code' _
theorem tot_cDr : TotP cDr := tot_Ex_code' _
theorem tot_cDrG : TotP cDrG := tot_Ex_code' _

end ListCodes


section Drop
variable {H : Finset (Proposition ℒₒᵣ)}

/-- `drop(0, x) = x`. -/
theorem drop_zero {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (EvF cDr x (‘0’ :> ![x])) := by
  refine totK tot_cDr (v := ‘0’ :> ![x]) (fun {H1} s1 ha => ?_)
  have ha' : Hyp 𝗣𝗔 H1 (EvF cDr &0 (‘0’ :> ![Rew.shift x])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ha
  have hf := ev_cPrec_zero (cf := Code.proj 0) (cg := cDrG) (a := &0) (w := ![Rew.shift x]) (tot_proj 0) tot_cDrG ha'
  have e : Hyp 𝗣𝗔 H1 “&0 = !!(Rew.shift x)” :=
    up1 (fun G u => by have h := ev_uniq (Code.proj 0) (fun j => PA_eq_refl_syn _) u (ev_proj (H := G) ![Rew.shift x] 0); simpa using h) hf
  refine Hyp.conv (φ := EvF cDr (Rew.shift x) (‘0’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ?_
  exact up2 (fun _ u v => ev_congr cDr u (fun j => PA_eq_refl_syn _) v) e ha'

/-- `drop(i+1, x) = tl(drop(i, x))`, forward form. -/
theorem drop_succ {i a t x : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (EvF cDr a (i :> ![x]))) (ht : Hyp 𝗣𝗔 H (EvF cTl t ![a])) :
    Hyp 𝗣𝗔 H (EvF cDr t (‘!!i + 1’ :> ![x])) := by
  refine totK tot_cDr (v := ‘!!i + 1’ :> ![x]) (fun {H1} s1 hb => ?_)
  have hb' : Hyp 𝗣𝗔 H1 (EvF cDr &0 (‘!!(Rew.shift i) + 1’ :> ![Rew.shift x])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hb
  have ha1 : Hyp 𝗣𝗔 H1 (EvF cDr (Rew.shift a) (Rew.shift i :> ![Rew.shift x])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s1 ha)
  have ht1 : Hyp 𝗣𝗔 H1 (EvF cTl (Rew.shift t) ![Rew.shift a]) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s1 ht)
  have st := ev_cPrec_succ (cf := Code.proj 0) (cg := cDrG) (a := Rew.shift a) (b := &0) (y := Rew.shift i) (w := ![Rew.shift x])
    (tot_proj 0) tot_cDrG ha1 hb'
  have e := up2 (fun _ u v => ev_uniq cDrG (fun j => PA_eq_refl_syn _) u (ev_drG v)) st ht1
  refine Hyp.conv (φ := EvF cDr (Rew.shift t) (‘!!(Rew.shift i) + 1’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ?_
  exact up2 (fun _ u v => ev_congr cDr u (fun j => PA_eq_refl_syn _) v) e hb'

end Drop


section DropCons
variable {H : Finset (Proposition ℒₒᵣ)}

/-- `∃ d, drop(i, x) = d ∧ drop(i+1, x') = d`. -/
def dcS {l : ℕ} (x x' i : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  ∃¹ (EvK cDr #0 (Rew.bShift i :> ![Rew.bShift x]) ⋏ EvK cDr #0 (‘!!(Rew.bShift i) + 1’ :> ![Rew.bShift x']))

@[simp] lemma rew_dcS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x x' i : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ dcS x x' i = dcS (ω x) (ω x') (ω i) := by
  unfold dcS; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; constructor <;> (refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift])

theorem dcS_intro {T : ArithmeticTheory} {x x' i d : SyntacticTerm ℒₒᵣ}
    (h1 : Hyp T H (EvF cDr d (i :> ![x]))) (h2 : Hyp T H (EvF cDr d (‘!!i + 1’ :> ![x']))) : Hyp T H (dcS x x' i) := by
  unfold dcS
  refine Hyp.exI d (Hyp.conv ?_ (Hyp.andI h1 h2))
  simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rw [← EvK_zero, ← EvK_zero]; constructor <;> (refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift])

theorem dcS_elim {T : ArithmeticTheory} {x x' i : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (h : Hyp T H (dcS x x' i))
    (k : ∀ {H'}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) →
      Hyp T H' (EvF cDr &0 (Rew.shift i :> ![Rew.shift x])) → Hyp T H' (EvF cDr &0 (‘!!(Rew.shift i) + 1’ :> ![Rew.shift x'])) →
      Hyp T H' (Rewriting.shift χ)) : Hyp T H χ := by
  unfold dcS at h
  refine Hyp.exK h (fun {H1} s1 h1 => ?_)
  have h1' := Hyp.conv (ψ := EvK cDr &0 (Rew.shift i :> ![Rew.shift x]) ⋏ EvK cDr &0 (‘!!(Rew.shift i) + 1’ :> ![Rew.shift x']))
    (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; constructor <;> (refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift])) h1
  exact k s1 h1'.andL h1'.andR

/-- **drop on a cons code**: `x' = pair(b, x) + 1` ⇒ `∀ i, drop(i+1, x') = drop(i, x)` (𝗣𝗔 induction on `i`). -/
theorem PA_drop_cons {Z b x x' : SyntacticTerm ℒₒᵣ} (hp : Hyp 𝗣𝗔 H (pairS Z b x)) (hx : Hyp 𝗣𝗔 H “!!x' = !!Z + 1”) :
    Hyp 𝗣𝗔 H (∀¹ dcS (Rew.bShift x) (Rew.bShift x') #0) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := dcS x x' ‘0’) (by simp) ?_
    have htl := up2 (fun _ a b => ev_tl_cons a b) hp hx
    exact dcS_intro drop_zero (drop_succ drop_zero htl)
  · refine Hyp.allI (Hyp.conv (φ := dcS (Rew.shift x) (Rew.shift x') &0 🡒 dcS (Rew.shift x) (Rew.shift x') ‘&0 + 1’) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
    refine Hyp.impI (dcS_elim (Hyp.hyp (Finset.mem_insert_self _ _)) (fun {H1} s1 h1 h2 => ?_))
    refine Hyp.conv (φ := dcS (Rew.shift (Rew.shift (x))) (Rew.shift (Rew.shift (x'))) ‘&1 + 1’) (by unfold Rewriting.shift; simp) ?_
    refine totK tot_cTl (v := ![&0]) (fun {H2} s2 ht => ?_)
    have ht' : Hyp 𝗣𝗔 H2 (EvF cTl &0 ![&1]) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ht
    have h1' : Hyp 𝗣𝗔 H2 (EvF cDr &1 (&2 :> ![Rew.shift (Rew.shift (Rew.shift (x)))])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s2 h1)
    have h2' : Hyp 𝗣𝗔 H2 (EvF cDr &1 (‘&2 + 1’ :> ![Rew.shift (Rew.shift (Rew.shift (x')))])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s2 h2)
    refine Hyp.conv (φ := dcS (Rew.shift (Rew.shift (Rew.shift (x)))) (Rew.shift (Rew.shift (Rew.shift (x')))) ‘&2 + 1’) (by unfold Rewriting.shift; simp) ?_
    exact dcS_intro (drop_succ h1' ht') (drop_succ h2' ht')

end DropCons


section Facts
variable {H : Finset (Proposition ℒₒᵣ)}

/-- the head-bit branch: `(i < e ∧ hd d = 1) ∨ (¬ i < e ∧ hd d = 0)`. -/
def brS {l : ℕ} (e i d : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  (“!!i < !!e” ⋏ EvK cHd ‘1’ ![d]) ⋎ (∼“!!i < !!e” ⋏ EvK cHd ‘0’ ![d])

@[simp] lemma rew_brS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (e i d : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ brS e i d = brS (ω e) (ω i) (ω d) := by
  unfold brS; simp; constructor <;> (refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => j.elim0) j; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift])

/-- `∃ d, drop(i, x) = d ∧ 0 < d ∧ brS e i d`. -/
def dfS {l : ℕ} (x e i : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  ∃¹ (EvK cDr #0 (Rew.bShift i :> ![Rew.bShift x]) ⋏ (“0 < #0” ⋏ brS (Rew.bShift e) (Rew.bShift i) #0))

@[simp] lemma rew_dfS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x e i : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ dfS x e i = dfS (ω x) (ω e) (ω i) := by
  unfold dfS; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

/-- the list facts of `true^e false^k`: every `i < e+k` has a nonzero `drop(i,x)` whose head bit is
`[i < e]`, and `drop(e+k, x) = 0`. -/
def factsS {l : ℕ} (x e k : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  (∀¹ (“#0 < !!(Rew.bShift e) + !!(Rew.bShift k)” 🡒 dfS (Rew.bShift x) (Rew.bShift e) #0)) ⋏
    EvK cDr ‘0’ (‘!!e + !!k’ :> ![x])

@[simp] lemma rew_factsS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x e k : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ factsS x e k = factsS (ω x) (ω e) (ω k) := by
  unfold factsS; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem dfS_intro {T : ArithmeticTheory} {x e i d : SyntacticTerm ℒₒᵣ} (h1 : Hyp T H (EvF cDr d (i :> ![x])))
    (h2 : Hyp T H “0 < !!d”) (h3 : Hyp T H (brS e i d)) : Hyp T H (dfS x e i) := by
  unfold dfS
  refine Hyp.exI d (Hyp.conv ?_ (Hyp.andI h1 (Hyp.andI h2 h3)))
  simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rw [← EvK_zero]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem dfS_elim {T : ArithmeticTheory} {x e i : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (h : Hyp T H (dfS x e i))
    (k : ∀ {H'}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) →
      Hyp T H' (EvF cDr &0 (Rew.shift i :> ![Rew.shift x])) → Hyp T H' “0 < &0” →
      Hyp T H' (brS (Rew.shift e) (Rew.shift i) &0) → Hyp T H' (Rewriting.shift χ)) : Hyp T H χ := by
  unfold dfS at h
  refine Hyp.exK h (fun {H1} s1 h1 => ?_)
  have h1' := Hyp.conv (ψ := EvK cDr &0 (Rew.shift i :> ![Rew.shift x]) ⋏ (“0 < &0” ⋏ brS (Rew.shift e) (Rew.shift i) &0))
    (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) h1
  exact k s1 h1'.andL h1'.andR.andL h1'.andR.andR

theorem factsS_intro {T : ArithmeticTheory} {x e k : SyntacticTerm ℒₒᵣ}
    (hall : Hyp T (H.image Rewriting.shift) (“&0 < !!(Rew.shift e) + !!(Rew.shift k)” 🡒 dfS (Rew.shift x) (Rew.shift e) &0))
    (hend : Hyp T H (EvF cDr ‘0’ (‘!!e + !!k’ :> ![x]))) : Hyp T H (factsS x e k) := by
  unfold factsS
  refine Hyp.andI (Hyp.allI (Hyp.conv ?_ hall)) hend
  simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem factsS_at {T : ArithmeticTheory} {x e k i : SyntacticTerm ℒₒᵣ} (h : Hyp T H (factsS x e k)) (l : Hyp T H “!!i < !!e + !!k”) :
    Hyp T H (dfS x e i) := by
  unfold factsS at h
  exact (Hyp.conv (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) (Hyp.allE h.andL i)).mp l

theorem factsS_end {T : ArithmeticTheory} {x e k : SyntacticTerm ℒₒᵣ} (h : Hyp T H (factsS x e k)) :
    Hyp T H (EvF cDr ‘0’ (‘!!e + !!k’ :> ![x])) := by
  unfold factsS at h; exact h.andR

end Facts


section Cons
variable {H : Finset (Proposition ℒₒᵣ)}

theorem br_succ {e i d : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (brS e i d)) : Hyp PAm H (brS ‘!!e + 1’ ‘!!i + 1’ d) := by
  unfold brS at h ⊢
  refine Hyp.orE h (Hyp.intro_use (fun a => Hyp.orIL (Hyp.andI ?_ a.andR))) (Hyp.intro_use (fun a => Hyp.orIR (Hyp.andI ?_ a.andR)))
  · exact Hyp.conv (by simp) (PA_add_lt_add_syn ‘1’ a.andL)
  · refine Hyp.notI (Hyp.intro_use (fun l => ?_))
    exact Hyp.absurd (PA_lt_of_succ_le_syn (PA_lt_succ_le_syn l)) (Hyp.wkAs' a.andL l)


theorem br_zero_succ {i d : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (brS ‘0’ i d)) : Hyp PAm H (brS ‘0’ ‘!!i + 1’ d) := by
  unfold brS at h ⊢
  refine Hyp.orE h (Hyp.intro_use (fun a => ?_)) (Hyp.intro_use (fun a => Hyp.orIR (Hyp.andI (PA_not_lt_zero_syn _) a.andR)))
  exact Hyp.absurd a.andL (PA_not_lt_zero_syn _)

theorem brS_congr_i {e i i' d : SyntacticTerm ℒₒᵣ} (q : Hyp PAm H “!!i = !!i'”) (h : Hyp PAm H (brS e i d)) : Hyp PAm H (brS e i' d) := by
  unfold brS at h ⊢
  refine Hyp.orE h (Hyp.intro_use (fun a => Hyp.orIL (Hyp.andI ?_ a.andR))) (Hyp.intro_use (fun a => Hyp.orIR (Hyp.andI ?_ a.andR)))
  · exact PA_lt_congr_syn (Hyp.wkAs' q a) (PA_eq_refl_syn _) a.andL
  · refine Hyp.notI (Hyp.intro_use (fun l => Hyp.absurd ?_ (Hyp.wkAs' a.andL l)))
    exact PA_lt_congr_syn (PA_eq_symm_syn (Hyp.wkAs' (Hyp.wkAs' q a) l)) (PA_eq_refl_syn _) l

theorem idx_cons1 (e k : SyntacticTerm ℒₒᵣ) : Hyp PAm H “(!!e + 1) + !!k = (!!e + !!k) + 1” :=
  PA_eq_trans_syn (PA_add_assoc_syn _ _ _) (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) (PA_add_comm_syn _ _))
    (PA_eq_symm_syn (PA_add_assoc_syn _ _ _)))

theorem idx_cons0 (e k : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!e + (!!k + 1) = (!!e + !!k) + 1” :=
  PA_eq_symm_syn (PA_add_assoc_syn _ _ _)

/-- the empty list code `0` has the facts of `true^0 false^0`. -/
theorem facts_nil : Hyp 𝗣𝗔 H (factsS ‘0’ ‘0’ ‘0’) := by
  refine factsS_intro (Hyp.impI (Hyp.intro_use (fun l => ?_))) ?_
  · have l' := Hyp.conv (ψ := “&0 < 0 + 0”) (by simp) l
    exact up1 (fun _ a => Hyp.absurd (PA_lt_congr_syn (PA_eq_refl_syn _) (PA_add_zero_syn _) a) (PA_not_lt_zero_syn _)) l'
  · refine up1 (fun _ a => ev_congr cDr (v := ‘0’ :> ![‘0’]) (v' := ‘0 + 0’ :> ![‘0’]) (PA_eq_refl_syn _) (fun j => ?_) a) (drop_zero (x := ‘0’))
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using PA_eq_symm_syn (PA_add_zero_syn ‘0’)
    · fin_cases j; simpa using PA_eq_refl_syn ‘0’


/-- **cons 1**: prepending `true` turns the facts of `true^e false^k` into those of `true^(e+1) false^k`. -/
theorem facts_cons1 {x e k Z x' : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) (hp : Hyp 𝗣𝗔 H (pairS Z ‘1’ x))
    (hx : Hyp 𝗣𝗔 H “!!x' = !!Z + 1”) : Hyp 𝗣𝗔 H (factsS x' ‘!!e + 1’ k) := by
  have hdc := PA_drop_cons hp hx
  have hpos : Hyp 𝗣𝗔 H “0 < !!x'” := up1 (fun _ a => PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn a) (PA_zero_lt_succ_syn Z)) hx
  have hhd : Hyp 𝗣𝗔 H (EvF cHd ‘1’ ![x']) := up2 (fun _ a b => ev_hd_cons a b) hp hx
  have hbr0 : Hyp 𝗣𝗔 H (brS ‘!!(e) + 1’ ‘0’ x') := up1 (fun _ h => by unfold brS; exact Hyp.orIL (Hyp.andI (PA_zero_lt_succ_syn _) h)) hhd
  refine factsS_intro (Hyp.impI (Hyp.intro_use (fun l => ?_))) ?_
  · have sh : ∀ {φ}, Hyp 𝗣𝗔 H φ → Hyp 𝗣𝗔 _ (Rewriting.shift φ) := fun h => Hyp.wkAs' (Hyp.shift h) l
    have l1 := Hyp.conv (ψ := “&0 < !!(‘!!(Rew.shift (e)) + 1’) + !!(Rew.shift (k))”) (by simp) l
    have hf1 := Hyp.conv (ψ := factsS (Rew.shift (x)) (Rew.shift (e)) (Rew.shift (k))) (by unfold Rewriting.shift; simp) (sh hf)
    have hdc1 := Hyp.conv (ψ := ∀¹ dcS (Rew.bShift (Rew.shift (x))) (Rew.bShift (Rew.shift (x'))) #0) (by unfold Rewriting.shift; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) (sh hdc)
    have hpos1 := Hyp.conv (ψ := “0 < !!(Rew.shift (x'))”) (by unfold Rewriting.shift; simp) (sh hpos)
    have hbr1 := Hyp.conv (ψ := brS (‘!!(Rew.shift (e)) + 1’) ‘0’ (Rew.shift (x'))) (by unfold Rewriting.shift; simp) (sh hbr0)
    refine Hyp.conv (φ := dfS (Rew.shift (x')) (‘!!(Rew.shift (e)) + 1’) &0) (by simp) ?_
    refine Hyp.orE (up (PA_zero_le_syn &0)) (Hyp.intro_use (fun e0 => ?_)) (Hyp.intro_use (fun p => ?_))
    · have dz := Hyp.wkAs' (drop_zero (H := _) (x := Rew.shift (x'))) e0
      refine dfS_intro (d := Rew.shift (x')) ?_ (Hyp.wkAs' hpos1 e0) (up2 (fun _ a b => brS_congr_i a b) e0 (Hyp.wkAs' hbr1 e0))
      refine up2 (fun _ a b => ev_congr cDr (v := ‘0’ :> ![Rew.shift (x')]) (v' := &0 :> ![Rew.shift (x')]) (PA_eq_refl_syn _) (fun j => ?_) b) e0 dz
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using a
      · fin_cases j; simpa using PA_eq_refl_syn _
    · refine Hyp.exK (up1 (fun _ a => PA_pred_ex_syn a) p) (fun {H2} s2 hj => ?_)
      have hj' := Hyp.conv (ψ := “&0 + 1 = &1”) (by simp) hj
      have l2 := Hyp.conv (ψ := “&1 < !!(‘!!(Rew.shift (Rew.shift (e))) + 1’) + !!(Rew.shift (Rew.shift (k)))”) (by unfold Rewriting.shift; simp) (s2 (Hyp.wkAs' l1 p))
      have lj : Hyp 𝗣𝗔 H2 “&0 < !!(Rew.shift (Rew.shift (e))) + !!(Rew.shift (Rew.shift (k)))” := up2 (fun _ a b => PA_lt_of_succ_le_syn (PA_lt_succ_le_syn
        (PA_lt_congr_syn (PA_eq_symm_syn a) (idx_cons1 _ _) b))) hj' l2
      have hf2 := Hyp.conv (ψ := factsS (Rew.shift (Rew.shift (x))) (Rew.shift (Rew.shift (e))) (Rew.shift (Rew.shift (k)))) (by unfold Rewriting.shift; simp) (s2 (Hyp.wkAs' hf1 p))
      have hdc2 := Hyp.conv (ψ := ∀¹ dcS (Rew.bShift (Rew.shift (Rew.shift (x)))) (Rew.bShift (Rew.shift (Rew.shift (x')))) #0) (by unfold Rewriting.shift; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) (s2 (Hyp.wkAs' hdc1 p))
      have dc := Hyp.conv (ψ := dcS (Rew.shift (Rew.shift (x))) (Rew.shift (Rew.shift (x'))) &0) (by simp) (Hyp.allE hdc2 &0)
      refine Hyp.conv (φ := dfS (Rew.shift (Rew.shift (x'))) (‘!!(Rew.shift (Rew.shift (e))) + 1’) &1) (by unfold Rewriting.shift; simp) ?_
      refine dfS_elim (factsS_at hf2 lj) (fun {H3} s3 hd3 hp3 hb3 => ?_)
      have dc3 := Hyp.conv (ψ := dcS (Rew.shift (Rew.shift (Rew.shift (x)))) (Rew.shift (Rew.shift (Rew.shift (x')))) &1) (by unfold Rewriting.shift; simp) (s3 dc)
      refine Hyp.conv (φ := dfS (Rew.shift (Rew.shift (Rew.shift (x')))) (‘!!(Rew.shift (Rew.shift (Rew.shift (e)))) + 1’) &2) (by unfold Rewriting.shift; simp) ?_
      refine dcS_elim dc3 (fun {H4} s4 ha4 hb4 => ?_)
      have hd4 := Hyp.conv (ψ := EvF cDr &1 (&2 :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x))))])) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s4 hd3)
      have ha4' := Hyp.conv (ψ := EvF cDr &0 (&2 :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x))))])) (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ha4
      have hb4' := Hyp.conv (ψ := EvF cDr &0 (‘&2 + 1’ :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x'))))])) (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hb4
      have hj4 := Hyp.conv (ψ := “&2 + 1 = &3”) (by unfold Rewriting.shift; simp) (s4 (s3 hj'))
      have hp4 := Hyp.conv (ψ := “0 < &1”) (by unfold Rewriting.shift; simp) (s4 hp3)
      have hb34 := Hyp.conv (ψ := brS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (e))))) &2 &1) (by unfold Rewriting.shift; simp) (s4 hb3)
      have eu := up2 (fun _ a b => ev_uniq cDr (fun j => PA_eq_refl_syn _) a b) hd4 ha4'
      refine Hyp.conv (φ := dfS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (x'))))) (‘!!(Rew.shift (Rew.shift (Rew.shift (Rew.shift (e))))) + 1’) &3) (by unfold Rewriting.shift; simp) ?_
      refine dfS_intro (d := &1) ?_ hp4 (up2 (fun _ a b => brS_congr_i a (br_succ b)) hj4 hb34)
      refine up3 (fun _ a b c => ev_congr cDr (v := ‘&2 + 1’ :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x'))))]) (v' := &3 :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x'))))]) (PA_eq_symm_syn a) (fun j => ?_) c) eu hj4 hb4'
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using b
      · fin_cases j; simpa using PA_eq_refl_syn _
  · have hend := factsS_end hf
    have dc := Hyp.conv (ψ := dcS x x' ‘!!(e) + !!k’) (by simp) (Hyp.allE hdc ‘!!(e) + !!k’)
    refine dcS_elim dc (fun {H1} s1 ha hb => ?_)
    have hend1 := Hyp.conv (ψ := EvF cDr ‘0’ (‘!!(Rew.shift (e)) + !!(Rew.shift (k))’ :> ![Rew.shift (x)])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s1 hend)
    have ha' := Hyp.conv (ψ := EvF cDr &0 (‘!!(Rew.shift (e)) + !!(Rew.shift (k))’ :> ![Rew.shift (x)])) (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ha
    have hb' := Hyp.conv (ψ := EvF cDr &0 (‘(!!(Rew.shift (e)) + !!(Rew.shift (k))) + 1’ :> ![Rew.shift (x')])) (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hb
    have eu := up2 (fun _ a b => ev_uniq cDr (fun j => PA_eq_refl_syn _) a b) ha' hend1
    refine Hyp.conv (φ := EvF cDr ‘0’ (‘!!(‘!!(Rew.shift (e)) + 1’) + !!(Rew.shift (k))’ :> ![Rew.shift (x')])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    refine up2 (fun _ a b => ev_congr cDr (v := ‘(!!(Rew.shift (e)) + !!(Rew.shift (k))) + 1’ :> ![Rew.shift (x')]) (v' := ‘!!(‘!!(Rew.shift (e)) + 1’) + !!(Rew.shift (k))’ :> ![Rew.shift (x')]) a (fun j => ?_) b) eu hb'
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using PA_eq_symm_syn (idx_cons1 _ _)
      · fin_cases j; simpa using PA_eq_refl_syn _

/-- **cons 0**: prepending `false` turns the facts of `false^k` into those of `false^(k+1)`. -/
theorem facts_cons0 {x k Z x' : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x ‘0’ k)) (hp : Hyp 𝗣𝗔 H (pairS Z ‘0’ x))
    (hx : Hyp 𝗣𝗔 H “!!x' = !!Z + 1”) : Hyp 𝗣𝗔 H (factsS x' ‘0’ ‘!!k + 1’) := by
  have hdc := PA_drop_cons hp hx
  have hpos : Hyp 𝗣𝗔 H “0 < !!x'” := up1 (fun _ a => PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn a) (PA_zero_lt_succ_syn Z)) hx
  have hhd : Hyp 𝗣𝗔 H (EvF cHd ‘0’ ![x']) := up2 (fun _ a b => ev_hd_cons a b) hp hx
  have hbr0 : Hyp 𝗣𝗔 H (brS ‘0’ ‘0’ x') := up1 (fun _ h => by unfold brS; exact Hyp.orIR (Hyp.andI (PA_lt_irrefl_syn _) h)) hhd
  refine factsS_intro (Hyp.impI (Hyp.intro_use (fun l => ?_))) ?_
  · have sh : ∀ {φ}, Hyp 𝗣𝗔 H φ → Hyp 𝗣𝗔 _ (Rewriting.shift φ) := fun h => Hyp.wkAs' (Hyp.shift h) l
    have l1 := Hyp.conv (ψ := “&0 < !!(‘0’) + !!(‘!!(Rew.shift (k)) + 1’)”) (by simp) l
    have hf1 := Hyp.conv (ψ := factsS (Rew.shift (x)) (‘0’) (Rew.shift (k))) (by unfold Rewriting.shift; simp) (sh hf)
    have hdc1 := Hyp.conv (ψ := ∀¹ dcS (Rew.bShift (Rew.shift (x))) (Rew.bShift (Rew.shift (x'))) #0) (by unfold Rewriting.shift; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) (sh hdc)
    have hpos1 := Hyp.conv (ψ := “0 < !!(Rew.shift (x'))”) (by unfold Rewriting.shift; simp) (sh hpos)
    have hbr1 := Hyp.conv (ψ := brS (‘0’) ‘0’ (Rew.shift (x'))) (by unfold Rewriting.shift; simp) (sh hbr0)
    refine Hyp.conv (φ := dfS (Rew.shift (x')) (‘0’) &0) (by simp) ?_
    refine Hyp.orE (up (PA_zero_le_syn &0)) (Hyp.intro_use (fun e0 => ?_)) (Hyp.intro_use (fun p => ?_))
    · have dz := Hyp.wkAs' (drop_zero (H := _) (x := Rew.shift (x'))) e0
      refine dfS_intro (d := Rew.shift (x')) ?_ (Hyp.wkAs' hpos1 e0) (up2 (fun _ a b => brS_congr_i a b) e0 (Hyp.wkAs' hbr1 e0))
      refine up2 (fun _ a b => ev_congr cDr (v := ‘0’ :> ![Rew.shift (x')]) (v' := &0 :> ![Rew.shift (x')]) (PA_eq_refl_syn _) (fun j => ?_) b) e0 dz
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using a
      · fin_cases j; simpa using PA_eq_refl_syn _
    · refine Hyp.exK (up1 (fun _ a => PA_pred_ex_syn a) p) (fun {H2} s2 hj => ?_)
      have hj' := Hyp.conv (ψ := “&0 + 1 = &1”) (by simp) hj
      have l2 := Hyp.conv (ψ := “&1 < !!(‘0’) + !!(‘!!(Rew.shift (Rew.shift (k))) + 1’)”) (by unfold Rewriting.shift; simp) (s2 (Hyp.wkAs' l1 p))
      have lj : Hyp 𝗣𝗔 H2 “&0 < !!(‘0’) + !!(Rew.shift (Rew.shift (k)))” := up2 (fun _ a b => PA_lt_of_succ_le_syn (PA_lt_succ_le_syn
        (PA_lt_congr_syn (PA_eq_symm_syn a) (idx_cons0 _ _) b))) hj' l2
      have hf2 := Hyp.conv (ψ := factsS (Rew.shift (Rew.shift (x))) (‘0’) (Rew.shift (Rew.shift (k)))) (by unfold Rewriting.shift; simp) (s2 (Hyp.wkAs' hf1 p))
      have hdc2 := Hyp.conv (ψ := ∀¹ dcS (Rew.bShift (Rew.shift (Rew.shift (x)))) (Rew.bShift (Rew.shift (Rew.shift (x')))) #0) (by unfold Rewriting.shift; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) (s2 (Hyp.wkAs' hdc1 p))
      have dc := Hyp.conv (ψ := dcS (Rew.shift (Rew.shift (x))) (Rew.shift (Rew.shift (x'))) &0) (by simp) (Hyp.allE hdc2 &0)
      refine Hyp.conv (φ := dfS (Rew.shift (Rew.shift (x'))) (‘0’) &1) (by unfold Rewriting.shift; simp) ?_
      refine dfS_elim (factsS_at hf2 lj) (fun {H3} s3 hd3 hp3 hb3 => ?_)
      have dc3 := Hyp.conv (ψ := dcS (Rew.shift (Rew.shift (Rew.shift (x)))) (Rew.shift (Rew.shift (Rew.shift (x')))) &1) (by unfold Rewriting.shift; simp) (s3 dc)
      refine Hyp.conv (φ := dfS (Rew.shift (Rew.shift (Rew.shift (x')))) (‘0’) &2) (by unfold Rewriting.shift; simp) ?_
      refine dcS_elim dc3 (fun {H4} s4 ha4 hb4 => ?_)
      have hd4 := Hyp.conv (ψ := EvF cDr &1 (&2 :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x))))])) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s4 hd3)
      have ha4' := Hyp.conv (ψ := EvF cDr &0 (&2 :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x))))])) (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ha4
      have hb4' := Hyp.conv (ψ := EvF cDr &0 (‘&2 + 1’ :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x'))))])) (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hb4
      have hj4 := Hyp.conv (ψ := “&2 + 1 = &3”) (by unfold Rewriting.shift; simp) (s4 (s3 hj'))
      have hp4 := Hyp.conv (ψ := “0 < &1”) (by unfold Rewriting.shift; simp) (s4 hp3)
      have hb34 := Hyp.conv (ψ := brS (‘0’) &2 &1) (by unfold Rewriting.shift; simp) (s4 hb3)
      have eu := up2 (fun _ a b => ev_uniq cDr (fun j => PA_eq_refl_syn _) a b) hd4 ha4'
      refine Hyp.conv (φ := dfS (Rew.shift (Rew.shift (Rew.shift (Rew.shift (x'))))) (‘0’) &3) (by unfold Rewriting.shift; simp) ?_
      refine dfS_intro (d := &1) ?_ hp4 (up2 (fun _ a b => brS_congr_i a (br_zero_succ b)) hj4 hb34)
      refine up3 (fun _ a b c => ev_congr cDr (v := ‘&2 + 1’ :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x'))))]) (v' := &3 :> ![Rew.shift (Rew.shift (Rew.shift (Rew.shift (x'))))]) (PA_eq_symm_syn a) (fun j => ?_) c) eu hj4 hb4'
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using b
      · fin_cases j; simpa using PA_eq_refl_syn _
  · have hend := factsS_end hf
    have dc := Hyp.conv (ψ := dcS x x' ‘!!(‘0’) + !!k’) (by simp) (Hyp.allE hdc ‘!!(‘0’) + !!k’)
    refine dcS_elim dc (fun {H1} s1 ha hb => ?_)
    have hend1 := Hyp.conv (ψ := EvF cDr ‘0’ (‘!!(‘0’) + !!(Rew.shift (k))’ :> ![Rew.shift (x)])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s1 hend)
    have ha' := Hyp.conv (ψ := EvF cDr &0 (‘!!(‘0’) + !!(Rew.shift (k))’ :> ![Rew.shift (x)])) (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ha
    have hb' := Hyp.conv (ψ := EvF cDr &0 (‘(!!(‘0’) + !!(Rew.shift (k))) + 1’ :> ![Rew.shift (x')])) (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hb
    have eu := up2 (fun _ a b => ev_uniq cDr (fun j => PA_eq_refl_syn _) a b) ha' hend1
    refine Hyp.conv (φ := EvF cDr ‘0’ (‘!!(‘0’) + !!(‘!!(Rew.shift (k)) + 1’)’ :> ![Rew.shift (x')])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    refine up2 (fun _ a b => ev_congr cDr (v := ‘(!!(‘0’) + !!(Rew.shift (k))) + 1’ :> ![Rew.shift (x')]) (v' := ‘!!(‘0’) + !!(‘!!(Rew.shift (k)) + 1’)’ :> ![Rew.shift (x')]) a (fun j => ?_) b) eu hb'
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using PA_eq_symm_syn (idx_cons0 _ _)
      · fin_cases j; simpa using PA_eq_refl_syn _

end Cons

section Exists
variable {H : Finset (Proposition ℒₒᵣ)}

/-- `∃ x, factsS x e k`. -/
def exF {l : ℕ} (e k : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  ∃¹ factsS #0 (Rew.bShift e) (Rew.bShift k)

@[simp] lemma rew_exF {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (e k : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ exF e k = exF (ω e) (ω k) := by
  unfold exF; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem exF_intro {T : ArithmeticTheory} {x e k : SyntacticTerm ℒₒᵣ} (h : Hyp T H (factsS x e k)) : Hyp T H (exF e k) := by
  unfold exF
  exact Hyp.exI x (Hyp.conv (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) h)

theorem exF_elim {T : ArithmeticTheory} {e k : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (h : Hyp T H (exF e k))
    (c : ∀ {H'}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) →
      Hyp T H' (factsS &0 (Rew.shift e) (Rew.shift k)) → Hyp T H' (Rewriting.shift χ)) : Hyp T H χ := by
  unfold exF at h
  exact Hyp.exK h (fun {H1} s1 h1 => c s1 (Hyp.conv (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) h1))

/-- **existence of `encode(false^k)`**, uniformly in `k` (𝗣𝗔 induction on `k`). -/
theorem PA_exF_zero_all : Hyp 𝗣𝗔 H (∀¹ exF ‘0’ #0) := by
  refine PA_ind_syn _ (Hyp.conv (φ := exF ‘0’ ‘0’) (by simp) (exF_intro facts_nil)) ?_
  refine Hyp.allI (Hyp.conv (φ := exF ‘0’ &0 🡒 exF ‘0’ ‘&0 + 1’) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
  refine Hyp.impI (exF_elim (Hyp.hyp (Finset.mem_insert_self _ _)) (fun {H1} s1 hf => ?_))
  refine Hyp.conv (φ := exF ‘0’ ‘&1 + 1’) (by unfold Rewriting.shift; simp) ?_
  have hf' : Hyp 𝗣𝗔 H1 (factsS &0 ‘0’ &1) := Hyp.conv (by simp) hf
  refine PA_pair_exists (z := ‘0’) (m := &0) (fun Z {H2} sub hp => ?_)
  exact exF_intro (facts_cons0 (x' := ‘!!Z + 1’) (hf'.wk sub) hp (up (PA_eq_refl_syn _)))

/-- **existence of `encode(true^e false^k)`** for a term `k`, uniformly in `e` (𝗣𝗔 induction on `e`). -/
theorem PA_exF_all (k : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (∀¹ exF #0 (Rew.bShift k)) := by
  refine PA_ind_syn _ (Hyp.conv (φ := exF ‘0’ k) (by simp) ?_) ?_
  · exact Hyp.conv (by simp) (Hyp.allE (PA_exF_zero_all (H := H)) k)
  refine Hyp.allI (Hyp.conv (φ := exF &0 (Rew.shift k) 🡒 exF ‘&0 + 1’ (Rew.shift k)) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
  refine Hyp.impI (exF_elim (Hyp.hyp (Finset.mem_insert_self _ _)) (fun {H1} s1 hf => ?_))
  refine Hyp.conv (φ := exF ‘&1 + 1’ (Rew.shift (Rew.shift k))) (by unfold Rewriting.shift; simp) ?_
  have hf' : Hyp 𝗣𝗔 H1 (factsS &0 &1 (Rew.shift (Rew.shift k))) := Hyp.conv (by simp) hf
  refine PA_pair_exists (z := ‘1’) (m := &0) (fun Z {H2} sub hp => ?_)
  exact exF_intro (facts_cons1 (x' := ‘!!Z + 1’) (hf'.wk sub) hp (up (PA_eq_refl_syn _)))

/-- **existence, internally uniform in both `e` and `k`**: `𝗣𝗔 ⊢ ∀ k ∀ e ∃ x, factsS x e k`. -/
theorem PA_exF_all2 : Hyp 𝗣𝗔 H (∀¹ ∀¹ exF #0 #1) := by
  refine Hyp.allI (Hyp.conv (φ := ∀¹ exF #0 (Rew.bShift &0)) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) (PA_exF_all &0))

end Exists

section Count
variable {H : Finset (Proposition ℒₒᵣ)}

abbrev cCnt : Code 2 := Ex.CntE.code
theorem tot_cCnt : TotP cCnt := tot_Ex_code' _

/-- the value of the pinned `nth` program on a list code. -/
theorem ev_nth3 {m a x dd b : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (EvF cDr dd (m :> ![x]))) (h2 : Hyp PAm H (EvF cHd b ![dd])) :
    Hyp PAm H (EvF (Ex.nth (Ex.var 2) (Ex.var 0) : Ex 3).code b (m :> a :> ![x])) := by
  show Hyp PAm H (EvF (Code.comp cHd fun i => (![Ex.app2 Ex.RecDropE (Ex.var 0) (Ex.var 2)] i).code) b _)
  refine ev_comp _ _ ![dd] (fun i => ?_) h2
  refine Fin.cases ?_ (fun j => j.elim0) i
  show Hyp PAm H (EvF (Code.comp cDr fun i => (![(Ex.var 0 : Ex 3), Ex.var 2] i).code) dd _)
  refine ev_comp _ _ ![m, x] (fun i => ?_) (Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) h1)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i
  · show Hyp PAm H (EvF (Code.proj 0) m _); have h := ev_proj (H := H) (m :> a :> ![x]) 0; simp at h; simpa using h
  · show Hyp PAm H (EvF (Code.proj 2) x _); have h := ev_proj (H := H) (m :> a :> ![x]) 2; simp at h; simpa using h

/-- the branch of the count step. -/
def cvB (e i a c : SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ :=
  (“!!i < !!e” ⋏ “!!c = !!a + 1”) ⋎ (∼“!!i < !!e” ⋏ “!!c = !!a + 0”)

/-- **count step on a list with the facts of `true^e false^k`**: `CntE(i+1,x) = CntE(i,x) + [i < e]`. -/
theorem cnt_core {x e k i a c : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) (l : Hyp 𝗣𝗔 H “!!i < !!e + !!k”)
    (ha : Hyp 𝗣𝗔 H (EvF cCnt a (i :> ![x]))) (hc : Hyp 𝗣𝗔 H (EvF cCnt c (‘!!i + 1’ :> ![x]))) : Hyp 𝗣𝗔 H (cvB e i a c) := by
  refine dfS_elim (factsS_at hf l) (fun {H1} s1 hd hp hb => ?_)
  refine Hyp.conv (φ := cvB (Rew.shift e) (Rew.shift i) (Rew.shift a) (Rew.shift c)) (by unfold cvB; unfold Rewriting.shift; simp) ?_
  have ha1 : Hyp 𝗣𝗔 H1 (EvF Ex.CntE.code (Rew.shift a) (Rew.shift i :> ![Rew.shift x])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s1 ha)
  have hc1 : Hyp 𝗣𝗔 H1 (EvF Ex.CntE.code (Rew.shift c) (‘!!(Rew.shift i) + 1’ :> ![Rew.shift x])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s1 hc)
  unfold brS at hb; unfold cvB
  refine Hyp.orE hb (Hyp.intro_use (fun b => Hyp.orIL (Hyp.andI b.andL ?_))) (Hyp.intro_use (fun b => Hyp.orIR (Hyp.andI b.andL ?_)))
  · have hh : Hyp 𝗣𝗔 _ (EvF cHd ‘1’ ![&0]) := Hyp.conv (by rw [← EvK_zero]) b.andR
    have hn := up2 (fun _ u v => ev_nth3 (a := Rew.shift a) u v) (Hyp.wkAs' hd b) hh
    exact PA_CntE_succ (Hyp.wkAs' ha1 b) (Hyp.wkAs' hc1 b) hn
  · have hh : Hyp 𝗣𝗔 _ (EvF cHd ‘0’ ![&0]) := Hyp.conv (by rw [← EvK_zero]) b.andR
    have hn := up2 (fun _ u v => ev_nth3 (a := Rew.shift a) u v) (Hyp.wkAs' hd b) hh
    exact PA_CntE_succ (Hyp.wkAs' ha1 b) (Hyp.wkAs' hc1 b) hn

theorem cnt_in {x e k i a c : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) (l0 : Hyp 𝗣𝗔 H “!!i < !!e”)
    (ha : Hyp 𝗣𝗔 H (EvF cCnt a (i :> ![x]))) (hc : Hyp 𝗣𝗔 H (EvF cCnt c (‘!!i + 1’ :> ![x]))) : Hyp 𝗣𝗔 H “!!c = !!a + 1” := by
  have h := cnt_core hf (up1 (fun _ u => PA_lt_of_lt_of_le_syn u (PA_le_add_syn e k)) l0) ha hc
  unfold cvB at h
  exact Hyp.orE h (Hyp.intro_use (fun b => b.andR)) (Hyp.intro_use (fun b => Hyp.absurd (Hyp.wkAs' l0 b) b.andL))

theorem cnt_out {x e k i a c : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) (l0 : Hyp 𝗣𝗔 H (∼“!!i < !!e”))
    (l : Hyp 𝗣𝗔 H “!!i < !!e + !!k”)
    (ha : Hyp 𝗣𝗔 H (EvF cCnt a (i :> ![x]))) (hc : Hyp 𝗣𝗔 H (EvF cCnt c (‘!!i + 1’ :> ![x]))) : Hyp 𝗣𝗔 H “!!c = !!a” := by
  have h := cnt_core hf l ha hc
  unfold cvB at h
  refine Hyp.orE h (Hyp.intro_use (fun b => Hyp.absurd b.andL (Hyp.wkAs' l0 b))) (Hyp.intro_use (fun b => ?_))
  exact up1 (fun _ u => PA_eq_trans_syn u (PA_add_zero_syn _)) b.andR

theorem cnt_zero {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (EvF cCnt ‘0’ (‘0’ :> ![x])) := by
  refine totK tot_cCnt (v := ‘0’ :> ![x]) (fun {H1} s1 h => ?_)
  have h' : Hyp 𝗣𝗔 H1 (EvF Ex.CntE.code &0 (‘0’ :> ![Rew.shift x])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) h
  have z := PA_CntE_zero h'
  refine Hyp.conv (φ := EvF cCnt ‘0’ (‘0’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
  exact up2 (fun _ u v => ev_congr cCnt u (fun j => PA_eq_refl_syn _) v) z h'

/-- phase-1 invariant: `n < e+1 → CntE(n, x) = n`. -/
def c1S {l : ℕ} (x e n : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  “!!n < !!e + 1” 🡒 EvK cCnt n (n :> ![x])

@[simp] lemma rew_c1S {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x e n : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ c1S x e n = c1S (ω x) (ω e) (ω n) := by
  unfold c1S; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

/-- phase-2 invariant: `j < k+1 → CntE(e+j, x) = e`. -/
def c2S {l : ℕ} (x e k j : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  “!!j < !!k + 1” 🡒 EvK cCnt e (‘!!e + !!j’ :> ![x])

@[simp] lemma rew_c2S {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x e k j : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ c2S x e k j = c2S (ω x) (ω e) (ω k) (ω j) := by
  unfold c2S; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

end Count

section CountPhases
variable {H : Finset (Proposition ℒₒᵣ)}

theorem not_add_lt (e j : SyntacticTerm ℒₒᵣ) : Hyp PAm H (∼“!!e + !!j < !!e”) :=
  Hyp.notI (Hyp.intro_use (fun l => Hyp.absurd (PA_lt_of_lt_of_le_syn l (PA_le_add_syn e j)) (PA_lt_irrefl_syn _)))

/-- phase 1: `∀ n, n < e+1 → CntE(n, x) = n` (𝗣𝗔 induction on `n`). -/
theorem cnt_phase1 {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (∀¹ c1S (Rew.bShift x) (Rew.bShift e) #0) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := c1S x e ‘0’) (by simp) ?_
    unfold c1S
    exact Hyp.impI (Hyp.conv (by rw [EvK_zero]) (cnt_zero.wk (Finset.subset_insert _ _)))
  · have hf1 : Hyp 𝗣𝗔 (H.image Rewriting.shift) (factsS (Rew.shift x) (Rew.shift e) (Rew.shift k)) :=
      Hyp.conv (by unfold Rewriting.shift; simp) (Hyp.shift hf)
    refine Hyp.allI (Hyp.conv (φ := c1S (Rew.shift x) (Rew.shift e) &0 🡒 c1S (Rew.shift x) (Rew.shift e) ‘&0 + 1’) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
    refine Hyp.impI (Hyp.intro_use (fun ih => ?_))
    unfold c1S at ih ⊢
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have l0 : Hyp 𝗣𝗔 _ “&0 < !!(Rew.shift e)” := up1 (fun _ u => PA_lt_of_succ_le_syn (PA_lt_succ_le_syn u)) l
    have iv : Hyp 𝗣𝗔 _ (EvF cCnt &0 (&0 :> ![Rew.shift x])) :=
      Hyp.conv (by rw [EvK_zero]) ((Hyp.wkAs' ih l).mp (up1 (fun _ u => PA_lt_succ_of_lt_syn u) l0))
    have hf2 := Hyp.wkAs' (Hyp.wkAs' hf1 ih) l
    refine Hyp.conv (φ := EvF cCnt ‘&0 + 1’ (‘&0 + 1’ :> ![Rew.shift x])) (by rw [EvK_zero]) ?_
    refine totK tot_cCnt (v := ‘&0 + 1’ :> ![Rew.shift x]) (fun {H2} s2 hc => ?_)
    have hc' : Hyp 𝗣𝗔 H2 (EvF cCnt &0 (‘&1 + 1’ :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hc
    have hf3 := Hyp.conv (ψ := factsS (Rew.shift (Rew.shift x)) (Rew.shift (Rew.shift e)) (Rew.shift (Rew.shift k))) (by unfold Rewriting.shift; simp) (s2 hf2)
    have l03 := Hyp.conv (ψ := “&1 < !!(Rew.shift (Rew.shift e))”) (by unfold Rewriting.shift; simp) (s2 l0)
    have iv3 : Hyp 𝗣𝗔 H2 (EvF cCnt &1 (&1 :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s2 iv)
    have eq := cnt_in hf3 l03 iv3 hc'
    refine Hyp.conv (φ := EvF cCnt ‘&1 + 1’ (‘&1 + 1’ :> ![Rew.shift (Rew.shift x)])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    exact up2 (fun _ u v => ev_congr cCnt u (fun j => PA_eq_refl_syn _) v) eq hc'

/-- phase 2: `∀ j, j < k+1 → CntE(e+j, x) = e` (𝗣𝗔 induction on `j`). -/
theorem cnt_phase2 {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (∀¹ c2S (Rew.bShift x) (Rew.bShift e) (Rew.bShift k) #0) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := c2S x e k ‘0’) (by simp) ?_
    unfold c2S
    have p := Hyp.conv (ψ := c1S x e e) (by simp) (Hyp.allE (cnt_phase1 hf) e)
    unfold c1S at p
    have v : Hyp 𝗣𝗔 H (EvF cCnt e (e :> ![x])) := Hyp.conv (by rw [EvK_zero]) (p.mp (up (PA_lt_add_pos_syn PA_zero_lt_one_syn)))
    refine Hyp.impI (Hyp.conv (by rw [EvK_zero]) (Hyp.wk ?_ (Finset.subset_insert _ _)))
    refine up1 (fun _ u => ev_congr cCnt (v := e :> ![x]) (v' := ‘!!e + 0’ :> ![x]) (PA_eq_refl_syn _) (fun j => ?_) u) v
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using PA_eq_symm_syn (PA_add_zero_syn e)
    · fin_cases j; simpa using PA_eq_refl_syn _
  · have hf1 : Hyp 𝗣𝗔 (H.image Rewriting.shift) (factsS (Rew.shift x) (Rew.shift e) (Rew.shift k)) :=
      Hyp.conv (by unfold Rewriting.shift; simp) (Hyp.shift hf)
    refine Hyp.allI (Hyp.conv (φ := c2S (Rew.shift x) (Rew.shift e) (Rew.shift k) &0 🡒 c2S (Rew.shift x) (Rew.shift e) (Rew.shift k) ‘&0 + 1’) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
    refine Hyp.impI (Hyp.intro_use (fun ih => ?_))
    unfold c2S at ih ⊢
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have l0 : Hyp 𝗣𝗔 _ “&0 < !!(Rew.shift k)” := up1 (fun _ u => PA_lt_of_succ_le_syn (PA_lt_succ_le_syn u)) l
    have iv : Hyp 𝗣𝗔 _ (EvF cCnt (Rew.shift e) (‘!!(Rew.shift e) + &0’ :> ![Rew.shift x])) :=
      Hyp.conv (by rw [EvK_zero]) ((Hyp.wkAs' ih l).mp (up1 (fun _ u => PA_lt_succ_of_lt_syn u) l0))
    have hf2 := Hyp.wkAs' (Hyp.wkAs' hf1 ih) l
    refine Hyp.conv (φ := EvF cCnt (Rew.shift e) (‘!!(Rew.shift e) + (&0 + 1)’ :> ![Rew.shift x])) (by rw [EvK_zero]) ?_
    refine totK tot_cCnt (v := ‘(!!(Rew.shift e) + &0) + 1’ :> ![Rew.shift x]) (fun {H2} s2 hc => ?_)
    have hc' : Hyp 𝗣𝗔 H2 (EvF cCnt &0 (‘(!!(Rew.shift (Rew.shift e)) + &1) + 1’ :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hc
    have hf3 := Hyp.conv (ψ := factsS (Rew.shift (Rew.shift x)) (Rew.shift (Rew.shift e)) (Rew.shift (Rew.shift k))) (by unfold Rewriting.shift; simp) (s2 hf2)
    have l03 := Hyp.conv (ψ := “&1 < !!(Rew.shift (Rew.shift k))”) (by unfold Rewriting.shift; simp) (s2 l0)
    have iv3 : Hyp 𝗣𝗔 H2 (EvF cCnt (Rew.shift (Rew.shift e)) (‘!!(Rew.shift (Rew.shift e)) + &1’ :> ![Rew.shift (Rew.shift x)])) :=
      Hyp.conv (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s2 iv)
    have eq := cnt_out (i := ‘!!(Rew.shift (Rew.shift e)) + &1’) hf3 (up (not_add_lt _ _)) (up1 (fun _ u => PA_add_lt_add_left_syn _ u) l03) iv3 hc'
    refine Hyp.conv (φ := EvF cCnt (Rew.shift (Rew.shift e)) (‘!!(Rew.shift (Rew.shift e)) + (&1 + 1)’ :> ![Rew.shift (Rew.shift x)])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    refine up2 (fun _ u v => ev_congr cCnt (v := ‘(!!(Rew.shift (Rew.shift e)) + &1) + 1’ :> ![Rew.shift (Rew.shift x)]) (v' := ‘!!(Rew.shift (Rew.shift e)) + (&1 + 1)’ :> ![Rew.shift (Rew.shift x)]) u (fun j => ?_) v) eq hc'
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using PA_eq_symm_syn (idx_cons0 _ _)
    · fin_cases j; simpa using PA_eq_refl_syn _

/-- **the count on `encode(true^e false^k)`**: `CntE(e+k, x) = e`. -/
theorem PA_cnt_facts {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (EvF cCnt e (‘!!e + !!k’ :> ![x])) := by
  have p := Hyp.conv (ψ := c2S x e k k) (by simp) (Hyp.allE (cnt_phase2 hf) k)
  unfold c2S at p
  exact Hyp.conv (by rw [EvK_zero]) (p.mp (up (PA_lt_add_pos_syn PA_zero_lt_one_syn)))

/-- any value of `CntE(e+k, x)` equals `e`. -/
theorem PA_cnt_val {x e k c : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) (hc : Hyp 𝗣𝗔 H (EvF cCnt c (‘!!e + !!k’ :> ![x]))) :
    Hyp 𝗣𝗔 H “!!c = !!e” :=
  up2 (fun _ u v => ev_uniq cCnt (fun j => PA_eq_refl_syn _) u v) hc (PA_cnt_facts hf)

end CountPhases

end PCNPStep2.CU
