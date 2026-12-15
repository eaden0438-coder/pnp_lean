import Audit.PALen

/-! # values of the pinned `AllE`/`OkBoolE`, 0/1-ness of `AccE`, the `inputLen`/`c_poly`/`PolyE` values and the
internal `DiagE` evaluation on the encoded list codes, inside 𝗣𝗔; purely syntactic (LK2 `Hyp` derivations). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)

namespace PCNPStep2.CU
open PCNPStep2.Pin

section Bool
variable {H : Finset (Proposition ℒₒᵣ)}

/-- `c` takes only the values `0, 1` (provably in 𝗣𝗔, at every input). -/
def BoolC {k : ℕ} (c : Code k) : Prop :=
  ∀ (G : Finset (Proposition ℒₒᵣ)) (w : Fin k → SyntacticTerm ℒₒᵣ) (y : SyntacticTerm ℒₒᵣ),
    Hyp 𝗣𝗔 G (EvF c y w) → Hyp 𝗣𝗔 G (“!!y = 0” ⋎ “!!y = 1”)

theorem mul_0l {a b : SyntacticTerm ℒₒᵣ} (q : Hyp PAm H “!!a = 0”) : Hyp PAm H “0 = !!a * !!b” :=
  PA_eq_symm_syn (PA_eq_trans_syn (PA_mul_congr_syn q (PA_eq_refl_syn b)) (PA_zero_mul_syn b))
theorem mul_0r {a b : SyntacticTerm ℒₒᵣ} (q : Hyp PAm H “!!b = 0”) : Hyp PAm H “0 = !!a * !!b” :=
  PA_eq_symm_syn (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn a) q) (PA_mul_zero_syn a))
theorem mul_11 {a b : SyntacticTerm ℒₒᵣ} (qa : Hyp PAm H “!!a = 1”) (qb : Hyp PAm H “!!b = 1”) : Hyp PAm H “1 = !!a * !!b” :=
  PA_eq_symm_syn (PA_eq_trans_syn (PA_mul_congr_syn qa qb) (PA_mul_one_syn ‘1’))

theorem bool_of_eq {y z : SyntacticTerm ℒₒᵣ} (q : Hyp PAm H “!!y = !!z”) (b : Hyp PAm H (“!!z = 0” ⋎ “!!z = 1”)) :
    Hyp PAm H (“!!y = 0” ⋎ “!!y = 1”) :=
  Hyp.orE b (Hyp.intro_use (fun u => Hyp.orIL (PA_eq_trans_syn (Hyp.wkAs' q u) u)))
    (Hyp.intro_use (fun u => Hyp.orIR (PA_eq_trans_syn (Hyp.wkAs' q u) u)))

theorem bool_cEq {k : ℕ} {d e : Code k} (td : TotP d) (te : TotP e) : BoolC (cEq d e) := by
  intro G w y h
  refine totK td (v := w) (fun {G1} s1 ha => ?_)
  refine totK te (v := fun i => Rew.shift (w i)) (fun {G2} s2 hb => ?_)
  have ha2 : Hyp 𝗣𝗔 G2 (EvF d &1 (fun i => Rew.shift (Rew.shift (w i)))) := Hyp.conv (by rw [shift_EvF]; simp) (s2 ha)
  have hb2 : Hyp 𝗣𝗔 G2 (EvF e &0 (fun i => Rew.shift (Rew.shift (w i)))) := hb
  have h2 : Hyp 𝗣𝗔 G2 (EvF (cEq d e) (Rew.shift (Rew.shift y)) (fun i => Rew.shift (Rew.shift (w i)))) :=
    Hyp.conv (by rw [shift_EvF, shift_EvF]) (s2 (s1 h))
  refine Hyp.conv (φ := “!!(Rew.shift (Rew.shift y)) = 0” ⋎ “!!(Rew.shift (Rew.shift y)) = 1”) (by unfold Rewriting.shift; simp) ?_
  refine Hyp.cases “&1 = &0” (Hyp.intro_use (fun q => ?_)) (Hyp.intro_use (fun q => ?_))
  · refine up3 (fun _ a b c => Hyp.orIR (ev_uniq (cEq d e) (fun j => PA_eq_refl_syn _) c (ev_cEq_t a.andL a.andR b)))
      (Hyp.andI (Hyp.wkAs' ha2 q) (Hyp.wkAs' hb2 q)) q (Hyp.wkAs' h2 q)
  · refine up3 (fun _ a b c => Hyp.orIL (ev_uniq (cEq d e) (fun j => PA_eq_refl_syn _) c (ev_cEq_f a.andL a.andR b)))
      (Hyp.andI (Hyp.wkAs' ha2 q) (Hyp.wkAs' hb2 q)) q (Hyp.wkAs' h2 q)

theorem bool_cMul {k : ℕ} {d e : Code k} (td : TotP d) (te : TotP e) (bd : BoolC d) (be : BoolC e) : BoolC (cMul d e) := by
  intro G w y h
  refine totK td (v := w) (fun {G1} s1 ha => ?_)
  refine totK te (v := fun i => Rew.shift (w i)) (fun {G2} s2 hb => ?_)
  have ha2 : Hyp 𝗣𝗔 G2 (EvF d &1 (fun i => Rew.shift (Rew.shift (w i)))) := Hyp.conv (by rw [shift_EvF]; simp) (s2 ha)
  have hb2 : Hyp 𝗣𝗔 G2 (EvF e &0 (fun i => Rew.shift (Rew.shift (w i)))) := hb
  have h2 : Hyp 𝗣𝗔 G2 (EvF (cMul d e) (Rew.shift (Rew.shift y)) (fun i => Rew.shift (Rew.shift (w i)))) :=
    Hyp.conv (by rw [shift_EvF, shift_EvF]) (s2 (s1 h))
  refine Hyp.conv (φ := “!!(Rew.shift (Rew.shift y)) = 0” ⋎ “!!(Rew.shift (Rew.shift y)) = 1”) (by unfold Rewriting.shift; simp) ?_
  have pa := bd _ _ _ ha2
  have pb := be _ _ _ hb2
  have hab := Hyp.andI ha2 (Hyp.andI hb2 h2)
  refine Hyp.orE pa (Hyp.intro_use (fun qa => ?_)) (Hyp.intro_use (fun qa => ?_))
  · exact up2 (fun _ u q => Hyp.orIL (ev_uniq (cMul d e) (fun j => PA_eq_refl_syn _) u.andR.andR (ev_cMul u.andL u.andR.andL (mul_0l q)))) (Hyp.wkAs' hab qa) qa
  · refine Hyp.orE (Hyp.wkAs' pb qa) (Hyp.intro_use (fun qb => ?_)) (Hyp.intro_use (fun qb => ?_))
    · exact up2 (fun _ u q => Hyp.orIL (ev_uniq (cMul d e) (fun j => PA_eq_refl_syn _) u.andR.andR (ev_cMul u.andL u.andR.andL (mul_0r q)))) (Hyp.wkAs' (Hyp.wkAs' hab qa) qb) qb
    · exact up3 (fun _ u q r => Hyp.orIR (ev_uniq (cMul d e) (fun j => PA_eq_refl_syn _) u.andR.andR (ev_cMul u.andL u.andR.andL (mul_11 q r)))) (Hyp.wkAs' (Hyp.wkAs' hab qa) qb) (Hyp.wkAs' qa qb) qb

theorem bool_app1 {n : ℕ} (f : Ex 1) (i : Fin n) (bf : BoolC f.code) : BoolC (Ex.app1 f (Ex.var i)).code := by
  intro G w y h
  refine totK (tot_Ex_code' f) (v := ![w i]) (fun {G1} s1 hf => ?_)
  have hf1 : Hyp 𝗣𝗔 G1 (EvF f.code &0 ![Rew.shift (w i)]) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hf
  have h1 : Hyp 𝗣𝗔 G1 (EvF (Ex.app1 f (Ex.var i)).code (Rew.shift y) (fun j => Rew.shift (w j))) := Hyp.conv (by rw [shift_EvF]) (s1 h)
  have hc : Hyp 𝗣𝗔 G1 (EvF (Ex.app1 f (Ex.var i)).code &0 (fun j => Rew.shift (w j))) := by
    show Hyp 𝗣𝗔 G1 (EvF (Code.comp f.code (fun j => (![Ex.var i] j).code)) &0 _)
    refine up1 (fun _ u => ev_comp _ _ ![Rew.shift (w i)] (fun j => ?_) u) hf1
    refine Fin.cases ?_ (fun j => j.elim0) j
    show Hyp PAm _ (EvF (Code.proj i) (Rew.shift (w i)) (fun j => Rew.shift (w j)))
    exact ev_proj (fun j => Rew.shift (w j)) i
  refine Hyp.conv (φ := “!!(Rew.shift y) = 0” ⋎ “!!(Rew.shift y) = 1”) (by simp) ?_
  have q := up2 (fun _ u v => ev_uniq _ (fun j => PA_eq_refl_syn _) u v) h1 hc
  exact up2 (fun _ u v => bool_of_eq u v) q (bf _ _ _ hf1)

theorem bool_letE {n : ℕ} (body : Ex (n + 1)) (val : Ex n) (bb : BoolC body.code) : BoolC (Ex.letE body val).code := by
  intro G w y h
  refine totK (tot_Ex_code' val) (v := w) (fun {G1} s1 hs => ?_)
  refine totK (tot_Ex_code' body) (v := &0 :> fun j => Rew.shift (w j)) (fun {G2} s2 hb => ?_)
  have hb2 : Hyp 𝗣𝗔 G2 (EvF body.code &0 (&1 :> fun j => Rew.shift (Rew.shift (w j)))) :=
    Hyp.conv (by refine congrArg _ (funext fun i => ?_); refine Fin.cases ?_ (fun j => ?_) i <;> simp) hb
  have hs2 : Hyp 𝗣𝗔 G2 (EvF val.code &1 (fun j => Rew.shift (Rew.shift (w j)))) := Hyp.conv (by rw [shift_EvF]; simp) (s2 hs)
  have h2 : Hyp 𝗣𝗔 G2 (EvF (Ex.letE body val).code (Rew.shift (Rew.shift y)) (fun i => Rew.shift (Rew.shift (w i)))) :=
    Hyp.conv (by rw [shift_EvF, shift_EvF]) (s2 (s1 h))
  have hc : Hyp 𝗣𝗔 G2 (EvF (Ex.letE body val).code &0 (fun i => Rew.shift (Rew.shift (w i)))) := by
    show Hyp 𝗣𝗔 G2 (EvF (Code.comp body.code (fun i => ((Matrix.vecCons val fun j => Ex.var j : Fin (n + 1) → Ex n) i).code)) &0 _)
    refine up2 (fun _ u v => ev_comp _ _ (&1 :> fun j => Rew.shift (Rew.shift (w j))) (fun i => ?_) v) hs2 hb2
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using u
    · show Hyp PAm _ (EvF (Code.proj j) (Rew.shift (Rew.shift (w j))) (fun i => Rew.shift (Rew.shift (w i))))
      exact ev_proj (fun i => Rew.shift (Rew.shift (w i))) j
  refine Hyp.conv (φ := “!!(Rew.shift (Rew.shift y)) = 0” ⋎ “!!(Rew.shift (Rew.shift y)) = 1”) (by unfold Rewriting.shift; simp) ?_
  have q := up2 (fun _ u v => ev_uniq _ (fun j => PA_eq_refl_syn _) u v) h2 hc
  exact up2 (fun _ u v => bool_of_eq u v) q (bb _ _ _ hb2)

theorem bool_AllE {n : ℕ} (p : Ex (n + 1)) (L : Ex n) : BoolC (Ex.AllE p L).code :=
  bool_cEq (tot_Ex_code' _) (tot_Ex_code' _)

theorem bool_ValidDescE : BoolC Ex.ValidDescE.code := bool_AllE _ _
theorem bool_OkBoolE : BoolC Ex.OkBoolE.code := bool_AllE _ _

/-- **`AccE` is 0/1-valued in 𝗣𝗔.** -/
theorem bool_AccE : BoolC Ex.AccE.code :=
  bool_cMul (tot_Ex_code' _) (tot_Ex_code' _)
    (bool_cMul (tot_Ex_code' _) (tot_Ex_code' _) (bool_app1 _ 0 bool_ValidDescE) (bool_app1 _ 1 bool_OkBoolE))
    (bool_letE _ _ (bool_cMul (tot_Ex_code' _) (tot_Ex_code' _) (bool_cEq (tot_Ex_code' _) (tot_Ex_code' _))
      (bool_cEq (tot_Ex_code' _) (tot_Ex_code' _))))

end Bool

section LowBit
variable {H : Finset (Proposition ℒₒᵣ)}

theorem up4 {a b c d e : Proposition ℒₒᵣ}
    (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp PAm G a → Hyp PAm G b → Hyp PAm G c → Hyp PAm G d → Hyp PAm G e)
    (ha : Hyp 𝗣𝗔 H a) (hb : Hyp 𝗣𝗔 H b) (hc : Hyp 𝗣𝗔 H c) (hd : Hyp 𝗣𝗔 H d) : Hyp 𝗣𝗔 H e :=
  up3 (fun G u v w => f G u.andL u.andR v w) (Hyp.andI ha hb) hc hd

theorem ev_cst2 {n : ℕ} (v : Fin n → SyntacticTerm ℒₒᵣ) : Hyp PAm H (EvF (Ex.cst 2 : Ex n).code (nm 2) v) := by
  show Hyp PAm H (EvF (cAdd (cAdd (Code.zero n) (Code.one n)) (Code.one n)) (nm 2) v)
  refine ev_cAdd (a := nm 1) (ev_cAdd (a := ‘0’) (ev_zero _) (ev_one _) ?_) (ev_one _) (PA_eq_symm_syn (PA_num_succ_syn 1))
  simpa [nm_zero] using PA_eq_symm_syn (PA_num_succ_syn (H := H) 0)

/-- the low component of `d − 1` is the head bit: `0 < d, hd d = b ⇒ unp1(a − 1) = b` where `a ↦ d`. -/
theorem lowbitE {n : ℕ} (a : Ex n) {v : Fin n → SyntacticTerm ℒₒᵣ} {d b : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (EvF a.code d v))
    (hpos : Hyp 𝗣𝗔 H “0 < !!d”) (hb : Hyp 𝗣𝗔 H (EvF cHd b ![d])) :
    Hyp 𝗣𝗔 H (EvF (Ex.unp1 (Ex.sub a Ex.one)).code b v) := by
  refine Hyp.exK (up1 (fun _ u => PA_pred_ex_syn u) hpos) (fun {H1} s1 hP => ?_)
  have hP1 := Hyp.conv (ψ := “&0 + 1 = !!(Rew.shift d)”) (by simp) hP
  refine Hyp.conv (φ := EvF (Ex.unp1 (Ex.sub a Ex.one)).code (Rew.shift b) (fun i => Rew.shift (v i))) (by rw [shift_EvF]) ?_
  refine Hyp.exK (PA_pairS_surj (H := H1) &0) (fun {H2} s2 h2 => ?_)
  have h2' := Hyp.conv (ψ := ∃¹ pairS &1 &0 #0) (by simp [pairS]) h2
  refine Hyp.conv (φ := EvF (Ex.unp1 (Ex.sub a Ex.one)).code (Rew.shift (Rew.shift b)) (fun i => Rew.shift (Rew.shift (v i)))) (by rw [shift_EvF]) ?_
  refine Hyp.exK h2' (fun {H3} s3 hp3 => ?_)
  have hp' := Hyp.conv (ψ := pairS &2 &1 &0) (by simp [pairS]) hp3
  refine Hyp.conv (φ := EvF (Ex.unp1 (Ex.sub a Ex.one)).code (Rew.shift (Rew.shift (Rew.shift b))) (fun i => Rew.shift (Rew.shift (Rew.shift (v i))))) (by rw [shift_EvF]) ?_
  have hP3 := Hyp.conv (ψ := “&2 + 1 = !!(Rew.shift (Rew.shift (Rew.shift d)))”) (by unfold Rewriting.shift; simp) (s3 (s2 hP1))
  have ha3 : Hyp 𝗣𝗔 H3 (EvF a.code (Rew.shift (Rew.shift (Rew.shift d))) (fun i => Rew.shift (Rew.shift (Rew.shift (v i))))) :=
    Hyp.conv (by rw [shift_EvF, shift_EvF, shift_EvF]) (s3 (s2 (s1 ha)))
  have hb3 : Hyp 𝗣𝗔 H3 (EvF cHd (Rew.shift (Rew.shift (Rew.shift b))) ![Rew.shift (Rew.shift (Rew.shift d))]) :=
    Hyp.conv (by rw [shift_EvF, shift_EvF, shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j; simp) (s3 (s2 (s1 hb)))
  show Hyp 𝗣𝗔 H3 (EvF (Code.comp (cUnpair1 (Code.proj 0)) (fun i => (![Ex.sub a Ex.one] i).code)) _ _)
  refine up4 (fun _ u w z r => ?_) hp' hP3 ha3 hb3
  have hd := ev_hd_cons u (PA_eq_symm_syn w)
  have q := ev_uniq cHd (fun j => PA_eq_refl_syn _) hd r
  refine ev_comp _ _ ![&2] (fun i => ?_) ?_
  · refine Fin.cases ?_ (fun j => j.elim0) i
    show Hyp PAm _ (EvF (cSub a.code (Code.one n)) &2 _)
    exact ev_cSub z (ev_one _) (PA_eq_symm_syn w)
  · have hu := (unp_of_pairS (by simpa using ev_proj (H := _) ![&2] 0) u).andL
    exact ev_congr _ q (fun j => PA_eq_refl_syn _) hu

end LowBit

section OkBool
variable {H : Finset (Proposition ℒₒᵣ)}

/-- the validity test of `OkBoolE` at `(i, x)`: `unp1(drop(i,x) − 1) < 2`. -/
abbrev pOk : Ex 2 := Ex.lt (Ex.unp1 (Ex.sub (Ex.drop (Ex.var 1) (Ex.var 0)) Ex.one)) (Ex.cst 2)

theorem ev_dropE {i x d : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (EvF cDr d (i :> ![x]))) :
    Hyp PAm H (EvF (Ex.drop (Ex.var 1) (Ex.var 0) : Ex 2).code d (i :> ![x])) := by
  show Hyp PAm H (EvF (Code.comp cDr (fun j => (![(Ex.var 0 : Ex 2), Ex.var 1] j).code)) d _)
  refine ev_comp _ _ ![i, x] (fun j => ?_) (Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) h)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j
  · show Hyp PAm H (EvF (Code.proj 0) i (i :> ![x])); simpa using ev_proj (H := H) (i :> ![x]) 0
  · show Hyp PAm H (EvF (Code.proj 1) x (i :> ![x])); simpa using ev_proj (H := H) (i :> ![x]) 1

/-- every position below `e + k` passes the `OkBoolE` test. -/
theorem pOk_val {x e k i : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) (l : Hyp 𝗣𝗔 H “!!i < !!e + !!k”) :
    Hyp 𝗣𝗔 H (EvF pOk.code ‘1’ (i :> ![x])) := by
  refine dfS_elim (factsS_at hf l) (fun {H1} s1 hd hp hb => ?_)
  refine Hyp.conv (φ := EvF pOk.code ‘1’ (Rew.shift i :> ![Rew.shift x])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
  have hD := up1 (fun _ u => ev_dropE u) hd
  unfold brS at hb
  show Hyp 𝗣𝗔 H1 (EvF (cLt (Ex.unp1 (Ex.sub (Ex.drop (Ex.var 1) (Ex.var 0)) Ex.one)).code (Ex.cst 2 : Ex 2).code) ‘1’ _)
  refine Hyp.orE hb (Hyp.intro_use (fun b => ?_)) (Hyp.intro_use (fun b => ?_))
  · have hh : Hyp 𝗣𝗔 _ (EvF cHd ‘1’ ![&0]) := Hyp.conv (by rw [← EvK_zero]) b.andR
    have lb := lowbitE _ (Hyp.wkAs' hD b) (Hyp.wkAs' hp b) hh
    exact up1 (fun _ u => ev_cLt_t u (ev_cst2 _) (by simpa [nm_one] using PA_num_lt_syn (H := _) (show 1 < 2 by omega))) lb
  · have hh : Hyp 𝗣𝗔 _ (EvF cHd ‘0’ ![&0]) := Hyp.conv (by rw [← EvK_zero]) b.andR
    have lb := lowbitE _ (Hyp.wkAs' hD b) (Hyp.wkAs' hp b) hh
    exact up1 (fun _ u => ev_cLt_t u (ev_cst2 _) (by simpa [nm_zero] using PA_num_lt_syn (H := _) (show 0 < 2 by omega))) lb

/-! generic bounded minimisation `BminE p` (arity 2) -/

abbrev cBmP (p : Ex 2) : Code 2 := (Ex.BminE p).code
abbrev cBpP (p : Ex 2) : Code 3 := (Ex.subst0 p (Ex.var 0) (fun j => Ex.var j.succ.succ) : Ex 3).code
abbrev cBiP (p : Ex 2) : Code 3 := (Ex.ifz (Ex.subst0 p (Ex.var 0) (fun j => Ex.var j.succ.succ)) (Ex.var 0) (Ex.add (Ex.var 0) Ex.one) : Ex 3).code
abbrev cBgP (p : Ex 2) : Code 3 := (Ex.ifz (Ex.eq (Ex.var 1) (Ex.var 0)) (Ex.var 1)
  (Ex.ifz (Ex.subst0 p (Ex.var 0) (fun j => Ex.var j.succ.succ)) (Ex.var 0) (Ex.add (Ex.var 0) Ex.one)) : Ex 3).code

lemma cBmP_eq (p : Ex 2) : cBmP p = cPrec (Code.zero 1) (cBgP p) := rfl
lemma cBgP_eq (p : Ex 2) : cBgP p = cIfz (cEq (Code.proj 1) (Code.proj 0)) (Code.proj 1) (cBiP p) := rfl
lemma cBiP_eq (p : Ex 2) : cBiP p = cIfz (cBpP p) (Code.proj 0) (cAdd (Code.proj 0) (Code.one 3)) := rfl
lemma cBpP_eq (p : Ex 2) : cBpP p = Code.comp p.code (fun i => ((Matrix.vecCons (Ex.var 0) (fun j => Ex.var j.succ.succ) : Fin 2 → Ex 3) i).code) := rfl

theorem ev_BpP (p : Ex 2) {i a x d : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (EvF p.code d (i :> ![x]))) :
    Hyp PAm H (EvF (cBpP p) d (i :> a :> ![x])) := by
  rw [cBpP_eq]
  refine ev_comp _ _ ![i, x] (fun t => ?_) (Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) h)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) t
  · exact pj3 i a x 0
  · exact pj3 i a x 2

theorem bgP_step (p : Ex 2) {i a x d : SyntacticTerm ℒₒᵣ} (he : Hyp 𝗣𝗔 H “!!a = !!i”) (hd : Hyp 𝗣𝗔 H (EvF p.code d (i :> ![x])))
    (hp : Hyp 𝗣𝗔 H “0 < !!d”) : Hyp 𝗣𝗔 H (EvF (cBgP p) ‘!!i + 1’ (i :> a :> ![x])) := by
  rw [cBgP_eq]
  refine ev_cIfz_p' (tot_proj 1) (up1 (fun _ u => ev_cEq_t (pj3 i a x 1) (pj3 i a x 0) u) he) (up PA_zero_lt_one_syn) ?_
  rw [cBiP_eq]
  refine ev_cIfz_p' (tot_proj 0) (up1 (fun _ u => ev_BpP p u) hd) hp ?_
  exact up (ev_cAdd (pj3 i a x 0) (ev_one _) (PA_eq_refl_syn _))

theorem bmP_zero (p : Ex 2) {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (EvF (cBmP p) ‘0’ (‘0’ :> ![x])) := by
  refine totK (tot_Ex_code' (Ex.BminE p)) (v := ‘0’ :> ![x]) (fun {H1} s1 h => ?_)
  have h' : Hyp 𝗣𝗔 H1 (EvF (cPrec (Code.zero 1) (cBgP p)) &0 (‘0’ :> ![Rew.shift x])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) h
  have z := ev_cPrec_zero (cf := Code.zero 1) (cg := cBgP p) (a := &0) (w := ![Rew.shift x]) (tot_zero 1) (tot_Ex_code' _) h'
  have e0 := up1 (fun _ u => ev_uniq (Code.zero 1) (fun j => PA_eq_refl_syn _) u (ev_zero _)) z
  refine Hyp.conv (φ := EvF (cBmP p) ‘0’ (‘0’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
  exact up2 (fun _ u v => ev_congr (cBmP p) u (fun j => PA_eq_refl_syn _) v) e0 h'

theorem bmP_succ (p : Ex 2) {i a c x : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (EvF (cBmP p) a (i :> ![x])))
    (hc : Hyp 𝗣𝗔 H (EvF (cBmP p) c (‘!!i + 1’ :> ![x]))) : Hyp 𝗣𝗔 H (EvF (cBgP p) c (i :> a :> ![x])) :=
  ev_cPrec_succ (cf := Code.zero 1) (cg := cBgP p) (a := a) (b := c) (y := i) (w := ![x]) (tot_zero 1) (tot_Ex_code' _) ha hc

def b1P {l : ℕ} (p : Ex 2) (x s n : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l := “!!n < !!s + 1” 🡒 EvK (cBmP p) n (n :> ![x])

@[simp] lemma rew_b1P {l l' : ℕ} (p : Ex 2) (ω : Rew ℒₒᵣ ℕ l ℕ l') (x s n : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ b1P p x s n = b1P p (ω x) (ω s) (ω n) := by
  unfold b1P; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

/-- `BminE p` runs through every position below `e + k` where `p = 1`. -/
theorem bmP_phase1 (p : Ex 2)
    (hpv : ∀ {G : Finset (Proposition ℒₒᵣ)} {x e k i : SyntacticTerm ℒₒᵣ}, Hyp 𝗣𝗔 G (factsS x e k) → Hyp 𝗣𝗔 G “!!i < !!e + !!k” →
      Hyp 𝗣𝗔 G (EvF p.code ‘1’ (i :> ![x])))
    {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (∀¹ b1P p (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := b1P p x ‘!!e + !!k’ ‘0’) (by simp) ?_
    unfold b1P
    exact Hyp.impI (Hyp.conv (by rw [EvK_zero]) ((bmP_zero p).wk (Finset.subset_insert _ _)))
  · have hf1 : Hyp 𝗣𝗔 (H.image Rewriting.shift) (factsS (Rew.shift x) (Rew.shift e) (Rew.shift k)) :=
      Hyp.conv (by unfold Rewriting.shift; simp) (Hyp.shift hf)
    refine Hyp.allI (Hyp.conv (φ := b1P p (Rew.shift x) ‘!!(Rew.shift e) + !!(Rew.shift k)’ &0 🡒 b1P p (Rew.shift x) ‘!!(Rew.shift e) + !!(Rew.shift k)’ ‘&0 + 1’) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
    refine Hyp.impI (Hyp.intro_use (fun ih => ?_))
    unfold b1P at ih ⊢
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have l0 : Hyp 𝗣𝗔 _ “&0 < !!(Rew.shift e) + !!(Rew.shift k)” := up1 (fun _ u => PA_lt_of_succ_le_syn (PA_lt_succ_le_syn u)) l
    have iv : Hyp 𝗣𝗔 _ (EvF (cBmP p) &0 (&0 :> ![Rew.shift x])) :=
      Hyp.conv (by rw [EvK_zero]) ((Hyp.wkAs' ih l).mp (up1 (fun _ u => PA_lt_succ_of_lt_syn u) l0))
    have pv := hpv (Hyp.wkAs' (Hyp.wkAs' hf1 ih) l) l0
    refine Hyp.conv (φ := EvF (cBmP p) ‘&0 + 1’ (‘&0 + 1’ :> ![Rew.shift x])) (by rw [EvK_zero]) ?_
    refine totK (tot_Ex_code' (Ex.BminE p)) (v := ‘&0 + 1’ :> ![Rew.shift x]) (fun {H2} s2 hc => ?_)
    have hc2 : Hyp 𝗣𝗔 H2 (EvF (cBmP p) &0 (‘&1 + 1’ :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hc
    have iv2 : Hyp 𝗣𝗔 H2 (EvF (cBmP p) &1 (&1 :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s2 iv)
    have pv2 : Hyp 𝗣𝗔 H2 (EvF p.code ‘1’ (&1 :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s2 pv)
    have g1 := bmP_succ p iv2 hc2
    have g2 := bgP_step p (a := &1) (up (PA_eq_refl_syn _)) pv2 (up PA_zero_lt_one_syn)
    have eq := up2 (fun _ u v => ev_uniq (cBgP p) (fun j => PA_eq_refl_syn _) u v) g1 g2
    refine Hyp.conv (φ := EvF (cBmP p) ‘&1 + 1’ (‘&1 + 1’ :> ![Rew.shift (Rew.shift x)])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    exact up2 (fun _ u v => ev_congr (cBmP p) u (fun j => PA_eq_refl_syn _) v) eq hc2

theorem bmP_at (p : Ex 2)
    (hpv : ∀ {G : Finset (Proposition ℒₒᵣ)} {x e k i : SyntacticTerm ℒₒᵣ}, Hyp 𝗣𝗔 G (factsS x e k) → Hyp 𝗣𝗔 G “!!i < !!e + !!k” →
      Hyp 𝗣𝗔 G (EvF p.code ‘1’ (i :> ![x])))
    {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (EvF (cBmP p) ‘!!e + !!k’ (‘!!e + !!k’ :> ![x])) := by
  have q := Hyp.conv (ψ := b1P p x ‘!!e + !!k’ ‘!!e + !!k’) (by simp) (Hyp.allE (bmP_phase1 p hpv hf) ‘!!e + !!k’)
  unfold b1P at q
  exact Hyp.conv (by rw [EvK_zero]) (q.mp (up (PA_lt_add_pos_syn PA_zero_lt_one_syn)))

/-- `len (var 0)` at `![x]`. -/
theorem PA_len0 {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (EvF (Ex.len (Ex.var 0) : Ex 1).code ‘!!e + !!k’ ![x]) := by
  show Hyp 𝗣𝗔 H (EvF (Code.comp cLenX (fun i => (![(Ex.var 0 : Ex 1)] i).code)) _ _)
  refine up1 (fun G u => ev_comp _ _ ![x] (fun i => ?_) u) (PA_len_facts hf)
  refine Fin.cases ?_ (fun j => j.elim0) i
  show Hyp PAm G (EvF (Code.proj 0) x ![x]); simpa using ev_proj (H := G) ![x] 0

/-- **`OkBoolE(x) = 1`** on the encoded list code. -/
theorem PA_okBool {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) : Hyp 𝗣𝗔 H (EvF Ex.OkBoolE.code ‘1’ ![x]) := by
  have hb := bmP_at pOk (fun hf l => pOk_val hf l) hf
  show Hyp 𝗣𝗔 H (EvF (cEq (Code.comp (cBmP pOk) (fun i => ((Matrix.vecCons (Ex.len (Ex.var 0)) fun j => Ex.var j : Fin 2 → Ex 1) i).code))
    (Ex.len (Ex.var 0) : Ex 1).code) ‘1’ ![x])
  refine up2 (fun G u v => ev_cEq_t (ev_comp _ _ ![‘!!e + !!k’, x] (fun i => ?_) (Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) v)) u (PA_eq_refl_syn _)) (PA_len0 hf) hb
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i
  · simpa using u
  · show Hyp PAm G (EvF (Code.proj 0) x ![x]); simpa using ev_proj (H := G) ![x] 0

end OkBool

section CurDrop
variable {H : Finset (Proposition ℒₒᵣ)}

/-- `stepf a = tl a`, forward at `(i, a, w)`. -/
theorem step_tl {i a t : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ} (ht : Hyp 𝗣𝗔 H (EvF cTl t ![a])) :
    Hyp 𝗣𝗔 H (EvF cSt t (i :> a :> w)) := by
  refine Hyp.orE (up (PA_zero_le_syn a)) (Hyp.intro_use (fun e0 => ?_)) (Hyp.intro_use (fun p => ?_))
  · have z1 : Hyp 𝗣𝗔 (insert (“0 = !!a”) H) (EvF cTl ‘0’ ![a]) := by
      rw [cTl_eq]
      refine ev_cIfz_z' (tot_comp _ _ (tot_cUnpair2 (tot_proj 0)) (fun i => by refine Fin.cases ?_ (fun j => j.elim0) i; exact tot_Ex_code' _))
        (up1 (fun G u => ev_congr (Code.proj 0) (PA_eq_symm_syn u) (fun j => PA_eq_refl_syn _) (by simpa using ev_proj (H := G) ![a] 0)) e0) (up (ev_zero _))
    have q := up2 (fun _ u v => ev_uniq cTl (fun j => PA_eq_refl_syn _) u v) (Hyp.wkAs' ht e0) z1
    have s0 : Hyp 𝗣𝗔 (insert (“0 = !!a”) H) (EvF cSt ‘0’ (i :> a :> w)) := by
      unfold cSt cStep
      exact ev_cIfz_z' tot_cStepTail (up1 (fun G u => ev_congr (Code.proj 1) (PA_eq_symm_syn u) (fun j => PA_eq_refl_syn _) (by simpa using ev_proj (H := G) (i :> a :> w) 1)) e0) (up (ev_zero _))
    exact up2 (fun _ u v => ev_congr cSt (PA_eq_symm_syn u) (fun j => PA_eq_refl_syn _) v) q s0
  · refine Hyp.exK (up1 (fun _ u => PA_pred_ex_syn u) p) (fun {H1} s1 e1 => ?_)
    have e1' := Hyp.conv (ψ := “&0 + 1 = !!(Rew.shift a)”) (by simp) e1
    refine Hyp.conv (φ := EvF cSt (Rew.shift t) (Rew.shift i :> Rew.shift a :> fun j => Rew.shift (w j))) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> simp) ?_
    refine Hyp.exK (PA_pairS_surj (H := H1) &0) (fun {H2} s2 h2 => ?_)
    have h2' := Hyp.conv (ψ := ∃¹ pairS &1 &0 #0) (by simp [pairS]) h2
    refine Hyp.conv (φ := EvF cSt (Rew.shift (Rew.shift t)) (Rew.shift (Rew.shift i) :> Rew.shift (Rew.shift a) :> fun j => Rew.shift (Rew.shift (w j)))) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> simp) ?_
    refine Hyp.exK h2' (fun {H3} s3 hp => ?_)
    have hp3 := Hyp.conv (ψ := pairS &2 &1 &0) (by simp [pairS]) hp
    refine Hyp.conv (φ := EvF cSt (Rew.shift (Rew.shift (Rew.shift t))) (Rew.shift (Rew.shift (Rew.shift i)) :> Rew.shift (Rew.shift (Rew.shift a)) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> simp) ?_
    have e3 := Hyp.conv (ψ := “&2 + 1 = !!(Rew.shift (Rew.shift (Rew.shift a)))”) (by unfold Rewriting.shift; simp) (s3 (s2 e1'))
    have hc3 := Hyp.conv (ψ := “0 < !!(Rew.shift (Rew.shift (Rew.shift a)))”) (by unfold Rewriting.shift; simp) (s3 (s2 (s1 p)))
    have ht3 : Hyp 𝗣𝗔 H3 (EvF cTl (Rew.shift (Rew.shift (Rew.shift t))) ![Rew.shift (Rew.shift (Rew.shift a))]) :=
      Hyp.conv (by rw [shift_EvF, shift_EvF, shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s3 (s2 (s1 (Hyp.wkAs' ht p))))
    have hsub : Hyp 𝗣𝗔 H3 (EvF (cSub (Code.proj 1 : Code 3) (Code.one 3)) &2 (Rew.shift (Rew.shift (Rew.shift i)) :> Rew.shift (Rew.shift (Rew.shift a)) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) := up1 (fun G u =>
      ev_cSub (by simpa using ev_proj (H := G) (Rew.shift (Rew.shift (Rew.shift i)) :> Rew.shift (Rew.shift (Rew.shift a)) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j)))) 1) (ev_one _) (PA_eq_symm_syn u)) e3
    have u := up2 (fun _ u1 u2 => unp_of_pairS u1 u2) hsub hp3
    have ev : Hyp 𝗣𝗔 H3 (EvF cSt &0 (Rew.shift (Rew.shift (Rew.shift i)) :> Rew.shift (Rew.shift (Rew.shift a)) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) := up2 (fun G u1 u2 => by
      unfold cSt cStep
      exact ev_cIfz_p (by simpa using ev_proj (H := G) (Rew.shift (Rew.shift (Rew.shift i)) :> Rew.shift (Rew.shift (Rew.shift a)) :> fun j => Rew.shift (Rew.shift (Rew.shift (w j)))) 1) u2 (ev_zero _) u1) u.andR hc3
    have htl := up2 (fun _ u v => ev_tl_cons u (PA_eq_symm_syn v)) hp3 e3
    have q := up2 (fun _ u v => ev_uniq cTl (fun j => PA_eq_refl_syn _) u v) ht3 htl
    exact up2 (fun _ u v => ev_congr cSt (PA_eq_symm_syn u) (fun j => PA_eq_refl_syn _) v) q ev

/-- `cur(0, x) = x`. -/
theorem cur_zero {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (EvF cCur x (‘0’ :> ![x])) := by
  refine totK tot_cCur' (v := ‘0’ :> ![x]) (fun {H1} s1 ha => ?_)
  have ha' : Hyp 𝗣𝗔 H1 (EvF cCur &0 (‘0’ :> ![Rew.shift x])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ha
  have ha'' : Hyp 𝗣𝗔 H1 (EvF (cPrec (Code.proj 0) cSt) &0 (‘0’ :> ![Rew.shift x])) := ha'
  have hf := ev_cPrec_zero (cf := Code.proj 0) (cg := cSt) (a := &0) (w := ![Rew.shift x]) (tot_proj 0) tot_cSt ha''
  have e : Hyp 𝗣𝗔 H1 “&0 = !!(Rew.shift x)” :=
    up1 (fun G u => by have h := ev_uniq (Code.proj 0) (fun j => PA_eq_refl_syn _) u (ev_proj (H := G) ![Rew.shift x] 0); simpa using h) hf
  refine Hyp.conv (φ := EvF cCur (Rew.shift x) (‘0’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ?_
  exact up2 (fun _ u v => ev_congr cCur u (fun j => PA_eq_refl_syn _) v) e ha'

/-- `cur(i+1, x) = tl(cur(i, x))`, forward form. -/
theorem cur_succ {i a t x : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (EvF cCur a (i :> ![x]))) (ht : Hyp 𝗣𝗔 H (EvF cTl t ![a])) :
    Hyp 𝗣𝗔 H (EvF cCur t (‘!!i + 1’ :> ![x])) := by
  refine totK tot_cCur' (v := ‘!!i + 1’ :> ![x]) (fun {H1} s1 hb => ?_)
  have hb' : Hyp 𝗣𝗔 H1 (EvF cCur &0 (‘!!(Rew.shift i) + 1’ :> ![Rew.shift x])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hb
  have hb2 : Hyp 𝗣𝗔 H1 (EvF (cPrec (Code.proj 0) cSt) &0 (‘!!(Rew.shift i) + 1’ :> ![Rew.shift x])) := hb'
  have ha1 : Hyp 𝗣𝗔 H1 (EvF (cPrec (Code.proj 0) cSt) (Rew.shift a) (Rew.shift i :> ![Rew.shift x])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s1 ha)
  have ht1 : Hyp 𝗣𝗔 H1 (EvF cTl (Rew.shift t) ![Rew.shift a]) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s1 ht)
  have st := ev_cPrec_succ (cf := Code.proj 0) (cg := cSt) (a := Rew.shift a) (b := &0) (y := Rew.shift i) (w := ![Rew.shift x]) (tot_proj 0) tot_cSt ha1 hb2
  have g := step_tl (i := Rew.shift i) (w := ![Rew.shift x]) ht1
  have e := up2 (fun _ u v => ev_uniq cSt (fun j => PA_eq_refl_syn _) u v) st g
  refine Hyp.conv (φ := EvF cCur (Rew.shift t) (‘!!(Rew.shift i) + 1’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ?_
  exact up2 (fun _ u v => ev_congr cCur u (fun j => PA_eq_refl_syn _) v) e hb'

/-- `∃ d, cur(i, x) = d ∧ drop(i, x) = d`. -/
def cdI {l : ℕ} (x i : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  ∃¹ (EvK cCur #0 (Rew.bShift i :> ![Rew.bShift x]) ⋏ EvK cDr #0 (Rew.bShift i :> ![Rew.bShift x]))

@[simp] lemma rew_cdI {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x i : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ cdI x i = cdI (ω x) (ω i) := by
  unfold cdI; simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; constructor <;> (refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift])

theorem cdI_intro {T : ArithmeticTheory} {x i d : SyntacticTerm ℒₒᵣ}
    (h1 : Hyp T H (EvF cCur d (i :> ![x]))) (h2 : Hyp T H (EvF cDr d (i :> ![x]))) : Hyp T H (cdI x i) := by
  unfold cdI
  refine Hyp.exI d (Hyp.conv ?_ (Hyp.andI h1 h2))
  simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rw [← EvK_zero, ← EvK_zero]; constructor <;> (refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift])

theorem cdI_elim {T : ArithmeticTheory} {x i : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (h : Hyp T H (cdI x i))
    (k : ∀ {H'}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) →
      Hyp T H' (EvF cCur &0 (Rew.shift i :> ![Rew.shift x])) → Hyp T H' (EvF cDr &0 (Rew.shift i :> ![Rew.shift x])) →
      Hyp T H' (Rewriting.shift χ)) : Hyp T H χ := by
  unfold cdI at h
  refine Hyp.exK h (fun {H1} s1 h1 => ?_)
  have h1' := Hyp.conv (ψ := EvK cCur &0 (Rew.shift i :> ![Rew.shift x]) ⋏ EvK cDr &0 (Rew.shift i :> ![Rew.shift x]))
    (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; constructor <;> (refine congrArg _ (funext fun j => ?_); refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift])) h1
  exact k s1 h1'.andL h1'.andR

/-- **`cur = drop`**: `∀ i, cur(i, x) = drop(i, x)` (𝗣𝗔 induction on `i`). -/
theorem PA_cur_drop {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (∀¹ cdI (Rew.bShift x) #0) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := cdI x ‘0’) (by simp) ?_
    exact cdI_intro cur_zero drop_zero
  · refine Hyp.allI (Hyp.conv (φ := cdI (Rew.shift x) &0 🡒 cdI (Rew.shift x) ‘&0 + 1’) (by simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) ?_)
    refine Hyp.impI (cdI_elim (Hyp.hyp (Finset.mem_insert_self _ _)) (fun {H1} s1 h1 h2 => ?_))
    refine Hyp.conv (φ := cdI (Rew.shift (Rew.shift x)) ‘&1 + 1’) (by unfold Rewriting.shift; simp) ?_
    refine totK tot_cTl (v := ![&0]) (fun {H2} s2 ht => ?_)
    have ht' : Hyp 𝗣𝗔 H2 (EvF cTl &0 ![&1]) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ht
    have h1' : Hyp 𝗣𝗔 H2 (EvF cCur &1 (&2 :> ![Rew.shift (Rew.shift (Rew.shift x))])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s2 h1)
    have h2' : Hyp 𝗣𝗔 H2 (EvF cDr &1 (&2 :> ![Rew.shift (Rew.shift (Rew.shift x))])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s2 h2)
    refine Hyp.conv (φ := cdI (Rew.shift (Rew.shift (Rew.shift x))) ‘&2 + 1’) (by unfold Rewriting.shift; simp) ?_
    exact cdI_intro (cur_succ h1' ht') (drop_succ h2' ht')

theorem cur_of_drop {i d x : SyntacticTerm ℒₒᵣ} (h : Hyp 𝗣𝗔 H (EvF cDr d (i :> ![x]))) : Hyp 𝗣𝗔 H (EvF cCur d (i :> ![x])) := by
  have q := Hyp.conv (ψ := cdI x i) (by simp) (Hyp.allE (PA_cur_drop (H := H) (x := x)) i)
  refine cdI_elim q (fun {H1} s1 h1 h2 => ?_)
  have hd : Hyp 𝗣𝗔 H1 (EvF cDr (Rew.shift d) (Rew.shift i :> ![Rew.shift x])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s1 h)
  have e := up2 (fun _ u v => ev_uniq cDr (fun j => PA_eq_refl_syn _) u v) h2 hd
  refine Hyp.conv (φ := EvF cCur (Rew.shift d) (Rew.shift i :> ![Rew.shift x])) (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ?_
  exact up2 (fun _ u v => ev_congr cCur u (fun j => PA_eq_refl_syn _) v) e h1

end CurDrop

section InputLen
variable {H : Finset (Proposition ℒₒᵣ)}

lemma nzB_shiftE {k : ℕ} (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (∃¹ (∼“#0 = 0” ⋏ evB c v) : Proposition ℒₒᵣ) = ∃¹ (∼“#0 = 0” ⋏ evB c (fun i => Rew.shift (v i))) := by
  unfold Rewriting.shift; rw [Rewriting.app_exs]
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg]
  rw [evB_shiftq]; simp

theorem ne_zero_of_pos {d : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H “0 < !!d”) : Hyp PAm H (∼“!!d = 0”) := by
  refine Hyp.notI (Hyp.intro_use (fun e => ?_))
  exact Hyp.absurd (PA_lt_congr_syn (PA_eq_refl_syn _) e (Hyp.wkAs' h e)) (PA_lt_irrefl_syn _)

theorem nz_exI {k : ℕ} {c : Code (k + 1)} {v : Fin k → SyntacticTerm ℒₒᵣ} {T : ArithmeticTheory} (i d : SyntacticTerm ℒₒᵣ)
    (hn : Hyp T H (∼“!!d = 0”)) (h : Hyp T H (EvF c d (i :> v))) : Hyp T H (∃¹ (∼“#0 = 0” ⋏ evB c (i :> v))) := by
  refine Hyp.exI d (Hyp.conv ?_ (Hyp.andI hn h))
  simp [evB_subst]

theorem ev_cConst2 {n : ℕ} (v : Fin n → SyntacticTerm ℒₒᵣ) : Hyp PAm H (EvF (cConst n 2) (nm 2) v) := ev_cst2 v

/-- the low component of `c − 1`, code form. -/
theorem lowbitC {n : ℕ} {c : Code n} {v : Fin n → SyntacticTerm ℒₒᵣ} {d b : SyntacticTerm ℒₒᵣ} (hc : Hyp 𝗣𝗔 H (EvF c d v))
    (hpos : Hyp 𝗣𝗔 H “0 < !!d”) (hb : Hyp 𝗣𝗔 H (EvF cHd b ![d])) :
    Hyp 𝗣𝗔 H (EvF (cUnpair1 (cSub c (Code.one n))) b v) := by
  refine Hyp.exK (up1 (fun _ u => PA_pred_ex_syn u) hpos) (fun {H1} s1 hP => ?_)
  have hP1 := Hyp.conv (ψ := “&0 + 1 = !!(Rew.shift d)”) (by simp) hP
  refine Hyp.conv (φ := EvF (cUnpair1 (cSub c (Code.one n))) (Rew.shift b) (fun i => Rew.shift (v i))) (by rw [shift_EvF]) ?_
  refine Hyp.exK (PA_pairS_surj (H := H1) &0) (fun {H2} s2 h2 => ?_)
  have h2' := Hyp.conv (ψ := ∃¹ pairS &1 &0 #0) (by simp [pairS]) h2
  refine Hyp.conv (φ := EvF (cUnpair1 (cSub c (Code.one n))) (Rew.shift (Rew.shift b)) (fun i => Rew.shift (Rew.shift (v i)))) (by rw [shift_EvF]) ?_
  refine Hyp.exK h2' (fun {H3} s3 hp3 => ?_)
  have hp' := Hyp.conv (ψ := pairS &2 &1 &0) (by simp [pairS]) hp3
  refine Hyp.conv (φ := EvF (cUnpair1 (cSub c (Code.one n))) (Rew.shift (Rew.shift (Rew.shift b))) (fun i => Rew.shift (Rew.shift (Rew.shift (v i))))) (by rw [shift_EvF]) ?_
  have hP3 := Hyp.conv (ψ := “&2 + 1 = !!(Rew.shift (Rew.shift (Rew.shift d)))”) (by unfold Rewriting.shift; simp) (s3 (s2 hP1))
  have hc3 : Hyp 𝗣𝗔 H3 (EvF c (Rew.shift (Rew.shift (Rew.shift d))) (fun i => Rew.shift (Rew.shift (Rew.shift (v i))))) :=
    Hyp.conv (by rw [shift_EvF, shift_EvF, shift_EvF]) (s3 (s2 (s1 hc)))
  have hb3 : Hyp 𝗣𝗔 H3 (EvF cHd (Rew.shift (Rew.shift (Rew.shift b))) ![Rew.shift (Rew.shift (Rew.shift d))]) :=
    Hyp.conv (by rw [shift_EvF, shift_EvF, shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j; simp) (s3 (s2 (s1 hb)))
  refine up4 (fun _ u w z r => ?_) hp' hP3 hc3 hb3
  have hd := ev_hd_cons u (PA_eq_symm_syn w)
  have q := ev_uniq cHd (fun j => PA_eq_refl_syn _) hd r
  have hu := (unp_of_pairS (ev_cSub z (ev_one _) (PA_eq_symm_syn w)) u).andL
  exact ev_congr _ q (fun j => PA_eq_refl_syn _) hu

/-- **`Lf x = e + k`** on the encoded list code (first zero of `cur`). -/
theorem PA_Lf {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) : Hyp 𝗣𝗔 H (EvF cLf ‘!!e + !!k’ ![x]) := by
  show Hyp 𝗣𝗔 H (EvF (Code.rfind cCur) _ _)
  refine evT_rfind cCur (cur_of_drop (factsS_end hf)) ?_
  have hf1 : Hyp 𝗣𝗔 (H.image Rewriting.shift) (factsS (Rew.shift x) (Rew.shift e) (Rew.shift k)) :=
    Hyp.conv (by unfold Rewriting.shift; simp) (Hyp.shift hf)
  refine Hyp.impI (Hyp.intro_use (fun l => ?_))
  have l' : Hyp 𝗣𝗔 _ “&0 < !!(Rew.shift e) + !!(Rew.shift k)” := Hyp.conv (by simp) l
  refine Hyp.conv (φ := ∃¹ (∼“#0 = 0” ⋏ evB cCur (&0 :> ![Rew.shift x]))) (by congr 3; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ?_
  refine dfS_elim (factsS_at (Hyp.wkAs' hf1 l) l') (fun {H1} s1 hd hp _ => ?_)
  rw [nzB_shiftE]
  have hd' : Hyp 𝗣𝗔 H1 (EvF cDr &0 (&1 :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hd
  have hn := up1 (fun _ u => ne_zero_of_pos u) hp
  refine Hyp.conv (φ := ∃¹ (∼“#0 = 0” ⋏ evB cCur (&1 :> ![Rew.shift (Rew.shift x)]))) (by congr 3; funext j; fin_cases j <;> simp) ?_
  exact nz_exI &1 &0 hn (cur_of_drop hd')

/-- **`okSearch` finds `e + k`** on the encoded list code. -/
theorem PA_okS {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (EvF (Code.rfind cOkSearch) ‘!!e + !!k’ ![x]) := by
  have hL := PA_Lf hf
  refine evT_rfind cOkSearch ?_ ?_
  · refine totK (tot_cLt (tot_cUnpair1 (tot_cSub tot_cCur' (tot_one 2))) (tot_cConst' (k := 2) 2)) (v := ‘!!e + !!k’ :> ![x]) (fun {H1} s1 hB => ?_)
    have hL1 := Hyp.conv (ψ := EvF cLf ‘!!(Rew.shift e) + !!(Rew.shift k)’ ![Rew.shift x]) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s1 hL)
    have hB1 : Hyp 𝗣𝗔 H1 (EvF (cLt (cUnpair1 (cSub cCur (Code.one 2))) (cConst 2 2)) &0 (‘!!(Rew.shift e) + !!(Rew.shift k)’ :> ![Rew.shift x])) :=
      Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hB
    refine Hyp.conv (φ := EvF cOkSearch ‘0’ (‘!!(Rew.shift e) + !!(Rew.shift k)’ :> ![Rew.shift x])) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    refine up2 (fun G a b => ?_) hL1 hB1
    unfold cOkSearch
    refine ev_cMul (a := ‘0’) (b := &0) ?_ b (PA_eq_symm_syn (PA_zero_mul_syn _))
    exact ev_cLt_f (by simpa using ev_proj (H := G) (‘!!(Rew.shift e) + !!(Rew.shift k)’ :> ![Rew.shift x]) 0) (ev_lift a) (PA_lt_irrefl_syn _)
  · have hf1 : Hyp 𝗣𝗔 (H.image Rewriting.shift) (factsS (Rew.shift x) (Rew.shift e) (Rew.shift k)) :=
      Hyp.conv (by unfold Rewriting.shift; simp) (Hyp.shift hf)
    have hL1 : Hyp 𝗣𝗔 (H.image Rewriting.shift) (EvF cLf ‘!!(Rew.shift e) + !!(Rew.shift k)’ ![Rew.shift x]) :=
      Hyp.conv (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (Hyp.shift hL)
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have l' : Hyp 𝗣𝗔 _ “&0 < !!(Rew.shift e) + !!(Rew.shift k)” := Hyp.conv (by simp) l
    refine Hyp.conv (φ := ∃¹ (∼“#0 = 0” ⋏ evB cOkSearch (&0 :> ![Rew.shift x]))) (by congr 3; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ?_
    have hL2 := Hyp.wkAs' hL1 l
    refine dfS_elim (factsS_at (Hyp.wkAs' hf1 l) l') (fun {H1} s1 hd hp hb => ?_)
    rw [nzB_shiftE]
    have hd' : Hyp 𝗣𝗔 H1 (EvF cDr &0 (&1 :> ![Rew.shift (Rew.shift x)])) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hd
    have hc := cur_of_drop hd'
    have l1 : Hyp 𝗣𝗔 H1 “&1 < !!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))” := Hyp.conv (by simp) (s1 l')
    have hL3 : Hyp 𝗣𝗔 H1 (EvF cLf ‘!!(Rew.shift (Rew.shift e)) + !!(Rew.shift (Rew.shift k))’ ![Rew.shift (Rew.shift x)]) :=
      Hyp.conv (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s1 hL2)
    have hb' : Hyp 𝗣𝗔 H1 (brS (Rew.shift (Rew.shift e)) &1 &0) := Hyp.conv (by simp) hb
    unfold brS at hb'
    have one : Hyp 𝗣𝗔 H1 (EvF cOkSearch ‘1’ (&1 :> ![Rew.shift (Rew.shift x)])) := by
      have f1 : Hyp 𝗣𝗔 H1 (EvF (cLt (Code.proj 0) (lift cLf)) ‘1’ (&1 :> ![Rew.shift (Rew.shift x)])) :=
        up2 (fun G a b => ev_cLt_t (by simpa using ev_proj (H := G) (&1 :> ![Rew.shift (Rew.shift x)]) 0) (ev_lift a) b) hL3 l1
      have f2 : Hyp 𝗣𝗔 H1 (EvF (cLt (cUnpair1 (cSub cCur (Code.one 2))) (cConst 2 2)) ‘1’ (&1 :> ![Rew.shift (Rew.shift x)])) := by
        refine Hyp.orE hb' (Hyp.intro_use (fun b => ?_)) (Hyp.intro_use (fun b => ?_))
        · have hh : Hyp 𝗣𝗔 _ (EvF cHd ‘1’ ![&0]) := Hyp.conv (by rw [← EvK_zero]) b.andR
          have lb := lowbitC (Hyp.wkAs' hc b) (Hyp.wkAs' hp b) hh
          exact up1 (fun _ u => ev_cLt_t u (ev_cConst2 _) (by simpa [nm_one] using PA_num_lt_syn (H := _) (show 1 < 2 by omega))) lb
        · have hh : Hyp 𝗣𝗔 _ (EvF cHd ‘0’ ![&0]) := Hyp.conv (by rw [← EvK_zero]) b.andR
          have lb := lowbitC (Hyp.wkAs' hc b) (Hyp.wkAs' hp b) hh
          exact up1 (fun _ u => ev_cLt_t u (ev_cConst2 _) (by simpa [nm_zero] using PA_num_lt_syn (H := _) (show 0 < 2 by omega))) lb
      unfold cOkSearch
      exact up2 (fun _ u v => ev_cMul u v (PA_eq_symm_syn (PA_one_mul_syn _))) f1 f2
    have hn : Hyp 𝗣𝗔 H1 (∼“1 = 0”) := up (ne_zero_of_pos PA_zero_lt_one_syn)
    refine Hyp.conv (φ := ∃¹ (∼“#0 = 0” ⋏ evB cOkSearch (&1 :> ![Rew.shift (Rew.shift x)]))) (by congr 3; funext j; fin_cases j <;> simp) ?_
    exact nz_exI &1 ‘1’ hn one

/-- **`inputLen x = e + k`** on the encoded list code. -/
theorem PA_inputLen {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) : Hyp 𝗣𝗔 H (EvF cInputLen ‘!!e + !!k’ ![x]) := by
  unfold cInputLen
  exact up2 (fun _ u v => ev_cMul (ev_cEq_t u v (PA_eq_refl_syn _)) v (PA_eq_symm_syn (PA_one_mul_syn _))) (PA_okS hf) (PA_Lf hf)

end InputLen

section DiagEval
variable {H : Finset (Proposition ℒₒᵣ)}

/-- the `PolyE` argument of `DiagE` (arity 2, at `(c, x)`). -/
abbrev PolD : Ex 2 := Ex.PolyE (Ex.var 1) (Ex.sub (Ex.len (Ex.var 1)) (Ex.var 0))

/-- `c_poly(x, k) = PowE(k, e+k) + k` on the encoded list code. -/
theorem PA_cpoly_val {x e k w : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k))
    (hw : Hyp 𝗣𝗔 H (EvF Ex.PowE.code w ![k, ‘!!e + !!k’])) : Hyp 𝗣𝗔 H (EvF c_poly ‘!!w + !!k’ (x :> ![k])) := by
  unfold c_poly
  refine up2 (fun G u v => ?_) (PA_inputLen hf) hw
  refine ev_cAdd (a := w) (b := k) ?_ (by simpa using ev_proj (H := G) (x :> ![k]) 1) (PA_eq_refl_syn _)
  refine ev_comp2 cPow _ _ (a := k) (b := ‘!!e + !!k’) (by simpa using ev_proj (H := G) (x :> ![k]) 1) ?_ v
  unfold comp1
  refine ev_comp _ _ ![x] (fun i => ?_) u
  refine Fin.cases ?_ (fun j => j.elim0) i
  simpa using ev_proj (H := G) (x :> ![k]) 0

/-- `PolD(e, x) = PowE(k, e+k) + k` on the encoded list code. -/
theorem PA_polD_val {x e k w : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k))
    (hw : Hyp 𝗣𝗔 H (EvF Ex.PowE.code w ![k, ‘!!e + !!k’])) : Hyp 𝗣𝗔 H (EvF PolD.code ‘!!w + !!k’ (e :> ![x])) := by
  have hO := PA_okBool hf
  have hL := PA_len_facts hf
  have hK := PA_lmc_facts hf
  show Hyp 𝗣𝗔 H (EvF (cAdd (Code.comp Ex.PowE.code (fun i => (![Ex.sub (Ex.len (Ex.var 1)) (Ex.var 0),
    Ex.mul (Ex.app1 Ex.OkBoolE (Ex.var 1)) (Ex.len (Ex.var 1))] i).code)) cLmC) _ _)
  refine up4 (fun G u1 u2 u3 u4 => ?_) hO hL hK hw
  refine ev_cAdd (a := w) (b := k) ?_ u3 (PA_eq_refl_syn _)
  refine ev_comp _ _ ![k, ‘!!e + !!k’] (fun i => ?_) u4
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i
  · exact u3
  · show Hyp PAm G (EvF (cMul (Code.comp Ex.OkBoolE.code (fun i => (![(Ex.var 1 : Ex 2)] i).code))
      (Code.comp cLenX (fun i => (![(Ex.var 1 : Ex 2)] i).code))) ‘!!e + !!k’ (e :> ![x]))
    refine ev_cMul (a := ‘1’) (b := ‘!!e + !!k’) ?_ ?_ (PA_eq_symm_syn (PA_one_mul_syn _))
    · refine ev_comp _ _ ![x] (fun i => ?_) u1
      refine Fin.cases ?_ (fun j => j.elim0) i
      show Hyp PAm G (EvF (Code.proj 1) _ _); simpa using ev_proj (H := G) (e :> ![x]) 1
    · refine ev_comp _ _ ![x] (fun i => ?_) u2
      refine Fin.cases ?_ (fun j => j.elim0) i
      show Hyp PAm G (EvF (Code.proj 1) _ _); simpa using ev_proj (H := G) (e :> ![x]) 1

/-- the value of `DiagE` on the encoded list code: `s` with `1 = s + AccE(e, x, t)`. -/
theorem diag_val {x e k t a s : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k))
    (hpol : Hyp 𝗣𝗔 H (EvF PolD.code t (e :> ![x]))) (hacc : Hyp 𝗣𝗔 H (EvF Ex.AccE.code a ![e, x, t]))
    (q : Hyp 𝗣𝗔 H “1 = !!s + !!a”) : Hyp 𝗣𝗔 H (EvF Ex.DiagE.code s ![x]) := by
  have hO := PA_okBool hf
  have hV := PA_cntL_facts hf
  show Hyp 𝗣𝗔 H (EvF (cMul (Code.comp Ex.OkBoolE.code (fun i => (![(Ex.var 0 : Ex 1)] i).code))
    (Code.comp (cSub (Code.one 2) (Code.comp Ex.AccE.code (fun i => (![(Ex.var 0 : Ex 2), Ex.var 1, PolD] i).code)))
      (fun i => ((Matrix.vecCons (Ex.app2 Ex.CntE (Ex.len (Ex.var 0)) (Ex.var 0)) (fun j => Ex.var j) : Fin 2 → Ex 1) i).code))) s ![x])
  refine up4 (fun G u1 u2 u3 u4 => ?_) hpol hacc hV (Hyp.andI hO q)
  refine ev_cMul (a := ‘1’) (b := s) ?_ ?_ (PA_eq_symm_syn (PA_one_mul_syn _))
  · refine ev_comp _ _ ![x] (fun i => ?_) u4.andL
    refine Fin.cases ?_ (fun j => j.elim0) i
    show Hyp PAm G (EvF (Code.proj 0) _ _); simpa using ev_proj (H := G) ![x] 0
  · refine ev_comp _ _ (e :> ![x]) (fun i => ?_) ?_
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i
      · exact u3
      · show Hyp PAm G (EvF (Code.proj 0) x ![x]); simpa using ev_proj (H := G) ![x] 0
    · refine ev_cSub (A := ‘1’) (B := a) (ev_one _) ?_ u4.andR
      refine ev_comp _ _ ![e, x, t] (fun i => ?_) u2
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) i
      show Hyp PAm G (EvF (Code.proj 0) _ _); · simpa using ev_proj (H := G) (e :> ![x]) 0
      show Hyp PAm G (EvF (Code.proj 1) _ _); · simpa using ev_proj (H := G) (e :> ![x]) 1
      · exact u1

theorem absurd10 {G : Finset (Proposition ℒₒᵣ)} {ψ : Proposition ℒₒᵣ} (u : Hyp PAm G “1 = 0”) : Hyp PAm G ψ :=
  Hyp.absurd u (ne_zero_of_pos PA_zero_lt_one_syn)

/-- **internal diagonal evaluation** with a fixed power value `w = PowE(k, e+k)`. -/
theorem diag_core_w {x e k t w : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k))
    (hw : Hyp 𝗣𝗔 H (EvF Ex.PowE.code w ![k, ‘!!e + !!k’])) :
    Hyp 𝗣𝗔 H (EvF c_poly t (x :> ![k]) 🡒 (EvF c_diagTH ‘1’ ![x] 🡘 ∼EvF c_acc ‘1’ ![e, x, t])) := by
  refine Hyp.impI (Hyp.intro_use (fun ht => ?_))
  have hf' := Hyp.wkAs' hf ht
  have hw' := Hyp.wkAs' hw ht
  have qt := up2 (fun _ u v => ev_uniq c_poly (fun j => PA_eq_refl_syn _) u v) ht (PA_cpoly_val hf' hw')
  have hpol : Hyp 𝗣𝗔 _ (EvF PolD.code t (e :> ![x])) :=
    up2 (fun _ u v => ev_congr PolD.code (PA_eq_symm_syn u) (fun j => PA_eq_refl_syn _) v) qt (PA_polD_val hf' hw')
  refine Hyp.cases (EvF c_acc ‘1’ ![e, x, t]) (Hyp.intro_use (fun h1 => ?_)) (Hyp.intro_use (fun h2 => ?_))
  · have hd0 : Hyp 𝗣𝗔 _ (EvF c_diagTH ‘0’ ![x]) :=
      diag_val (Hyp.wkAs' hf' h1) (Hyp.wkAs' hpol h1) h1 (up (PA_eq_symm_syn (PA_zero_add_syn _)))
    refine Hyp.andI (Hyp.impI (Hyp.intro_use (fun r => ?_))) (Hyp.impI (Hyp.intro_use (fun n => Hyp.absurd (Hyp.wkAs' h1 n) n)))
    exact up2 (fun _ u v => absurd10 (ev_uniq Ex.DiagE.code (fun j => PA_eq_refl_syn _) u v)) r (Hyp.wkAs' hd0 r)
  · refine Hyp.andI (Hyp.impI (Hyp.intro_use (fun r => Hyp.wkAs' h2 r))) (Hyp.impI (Hyp.intro_use (fun n => ?_)))
    have hf2 := Hyp.wkAs' (Hyp.wkAs' hf' h2) n
    have hpol2 := Hyp.wkAs' (Hyp.wkAs' hpol h2) n
    have h22 := Hyp.wkAs' h2 n
    refine totK (tot_Ex_code' Ex.AccE) (v := ![e, x, t]) (fun {H1} s1 ha => ?_)
    have ha' : Hyp 𝗣𝗔 H1 (EvF Ex.AccE.code &0 ![Rew.shift e, Rew.shift x, Rew.shift t]) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) ha
    have hf3 : Hyp 𝗣𝗔 H1 (factsS (Rew.shift x) (Rew.shift e) (Rew.shift k)) := Hyp.conv (by simp) (s1 hf2)
    have hpol3 : Hyp 𝗣𝗔 H1 (EvF PolD.code (Rew.shift t) (Rew.shift e :> ![Rew.shift x])) := Hyp.conv (by rw [shift_EvF]; refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) (s1 hpol2)
    have h23 : Hyp 𝗣𝗔 H1 (∼EvF c_acc ‘1’ ![Rew.shift e, Rew.shift x, Rew.shift t]) := Hyp.conv (by rw [LogicalConnective.HomClass.map_neg, shift_EvF]; congr 1; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) (s1 h22)
    refine Hyp.conv (φ := EvF c_diagTH ‘1’ ![Rew.shift x]) (by rw [shift_EvF]; refine congr (congrArg _ (by simp)) (funext fun j => ?_); fin_cases j <;> simp) ?_
    refine Hyp.orE (bool_AccE H1 _ _ ha') (Hyp.intro_use (fun z => ?_)) (Hyp.intro_use (fun o => ?_))
    · have ha0 : Hyp 𝗣𝗔 _ (EvF Ex.AccE.code ‘0’ ![Rew.shift e, Rew.shift x, Rew.shift t]) :=
        up2 (fun _ u v => ev_congr _ u (fun j => PA_eq_refl_syn _) v) z (Hyp.wkAs' ha' z)
      exact diag_val (Hyp.wkAs' hf3 z) (Hyp.wkAs' hpol3 z) ha0 (up (PA_eq_symm_syn (PA_add_zero_syn _)))
    · have ha1 : Hyp 𝗣𝗔 _ (EvF c_acc ‘1’ ![Rew.shift e, Rew.shift x, Rew.shift t]) :=
        up2 (fun _ u v => ev_congr _ u (fun j => PA_eq_refl_syn _) v) o (Hyp.wkAs' ha' o)
      exact Hyp.absurd ha1 (Hyp.wkAs' h23 o)

/-- **`DiagE_eval` (internal)**: on the encoded list code `x` of `trueᵉ falseᵏ`, for every `t`,
`𝗣𝗔 ⊢ PB(t, x, k) → (ρDiagTH(x) ↔ ¬Acc(e, x, t))` in `EvF` form. -/
theorem PA_diag_core {x e k t : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (factsS x e k)) :
    Hyp 𝗣𝗔 H (EvF c_poly t (x :> ![k]) 🡒 (EvF c_diagTH ‘1’ ![x] 🡘 ∼EvF c_acc ‘1’ ![e, x, t])) := by
  refine totK (tot_Ex_code' Ex.PowE) (v := ![k, ‘!!e + !!k’]) (fun {H1} s1 hw => ?_)
  have hw' : Hyp 𝗣𝗔 H1 (EvF Ex.PowE.code &0 ![Rew.shift k, ‘!!(Rew.shift e) + !!(Rew.shift k)’]) := Hyp.conv (by refine congrArg _ (funext fun j => ?_); fin_cases j <;> simp) hw
  have hf1 : Hyp 𝗣𝗔 H1 (factsS (Rew.shift x) (Rew.shift e) (Rew.shift k)) := Hyp.conv (by simp) (s1 hf)
  refine Hyp.conv ?_ (diag_core_w (t := Rew.shift t) hf1 hw')
  simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg, shift_EvF]
  congr 1 <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> (first | (funext j; fin_cases j <;> simp) | simp)

end DiagEval

end PCNPStep2.CU
