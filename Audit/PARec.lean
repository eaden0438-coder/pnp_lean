import Audit.PABetaP
import Audit.PAPrec

/-! # towards `RecCodeP` — level-generic code graphs and the verification `G(Z) = 1`. -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)

namespace PCNPStep2.CU
open PCNPStep2.Pin

section EvK
variable {k : ℕ}

/-- level-generic code graph `code c (y; v)` at depth `l`. -/
def EvK {l : ℕ} (c : Code k) (y : Semiterm ℒₒᵣ ℕ l) (v : Fin k → Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  Rew.bind ![] (y :> v) ▹ codeAux c

@[simp] lemma rew_EvK {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (c : Code k) (y : Semiterm ℒₒᵣ ℕ l)
    (v : Fin k → Semiterm ℒₒᵣ ℕ l) : ω ▹ EvK c y v = EvK c (ω y) (fun i => ω (v i)) := by
  unfold EvK; rw [rew_bind0]
  congr 3; funext x; cases x using Fin.cases <;> simp

@[simp] lemma rewAux_EvK {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (c : Code k) (y : Semiterm ℒₒᵣ ℕ l)
    (v : Fin k → Semiterm ℒₒᵣ ℕ l) : Semiformula.rewAux ω (EvK c y v) = EvK c (ω y) (fun i => ω (v i)) :=
  rew_EvK ω c y v

lemma EvK_zero (c : Code k) (y : SyntacticTerm ℒₒᵣ) (v : Fin k → SyntacticTerm ℒₒᵣ) : EvK c y v = EvF c y v := rfl

/-- `Z = pair(U1, U2)` (Cantor-style, as in `PairE`). -/
def pairS {l : ℕ} (Z U1 U2 : Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  (“!!U1 < !!U2” ⋏ “!!Z = !!U2 * !!U2 + !!U1”) ⋎ (∼“!!U1 < !!U2” ⋏ “!!Z = (!!U1 * !!U1 + !!U1) + !!U2”)

@[simp] lemma rew_pairS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (Z U1 U2 : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ pairS Z U1 U2 = pairS (ω Z) (ω U1) (ω U2) := by simp [pairS]

end EvK

section GOne
variable {n : ℕ} {H : Finset (Proposition ℒₒᵣ)}

theorem unp_of_pairS {k : ℕ} {c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {Z U1 U2 : SyntacticTerm ℒₒᵣ}
    (hc : Hyp PAm H (EvF c Z v)) (hp : Hyp PAm H (pairS Z U1 U2)) :
    Hyp PAm H (EvF (cUnpair1 c) U1 v ⋏ EvF (cUnpair2 c) U2 v) := by
  refine Hyp.orE hp ?_ ?_
  · refine Hyp.intro_use (fun h => ?_)
    obtain ⟨a, b⟩ := ev_cUnpair_lt (Hyp.wkAs' hc h) h.andR h.andL
    exact Hyp.andI a b
  · refine Hyp.intro_use (fun h => ?_)
    obtain ⟨a, b⟩ := ev_cUnpair_ge (Hyp.wkAs' hc h) h.andR h.andL
    exact Hyp.andI a b

/-- the first factor of `G`: `β(Z, 0) = f(w)`. -/
theorem ev_G_first {cf : Code n} {Z y U1 U2 s : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hp : Hyp PAm H (pairS Z U1 U2)) (h0r : Hyp PAm H (remS U1 (βmod U2 ‘0’) s)) (h0f : Hyp PAm H (EvF cf s w)) :
    Hyp PAm H (EvF (cEq (cBeta (Code.proj 0) (Code.zero _)) (cf.comp fun j => Code.proj j.succ.succ)) ‘1’ (Z :> y :> w)) := by
  have u := unp_of_pairS (by simpa using ev_proj (H := H) (Z :> y :> w) 0) hp
  have b0 := ev_cBeta_rem u.andL u.andR (ev_zero _) h0r
  have cfc := ev_comp cf (fun j => Code.proj j.succ.succ) w (fun j => by simpa using ev_proj (H := H) (Z :> y :> w) j.succ.succ) h0f
  exact ev_cEq_t b0 cfc (PA_eq_refl_syn _)

/-- a mismatch test returning `1` below `y`. -/
theorem ev_bad_one {cg : Code (n + 2)} {i Z y U1 U2 s0 s1 : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (l : Hyp PAm H “!!i < !!y”) (hp : Hyp PAm H (pairS Z U1 U2))
    (r0 : Hyp PAm H (remS U1 (βmod U2 i) s0)) (r1 : Hyp PAm H (remS U1 (βmod U2 ‘!!i + 1’) s1))
    (hg : Hyp PAm H (EvF cg s1 (i :> s0 :> w))) :
    Hyp PAm H (EvF (cBad cg) ‘1’ (i :> Z :> y :> w)) := by
  unfold cBad
  have p0 : Hyp PAm H (EvF (Code.proj 0) i (i :> Z :> y :> w)) := by simpa using ev_proj (i :> Z :> y :> w) 0
  have p2 : Hyp PAm H (EvF (Code.proj 2) y (i :> Z :> y :> w)) := by simpa using ev_proj (i :> Z :> y :> w) 2
  have u := unp_of_pairS (by simpa using ev_proj (H := H) (i :> Z :> y :> w) 1) hp
  have b1 := ev_cBeta_rem u.andL u.andR (ev_cAdd p0 (ev_one _) (PA_eq_refl_syn _)) r1
  have b0 := ev_cBeta_rem u.andL u.andR p0 r0
  have cc := ev_comp cg (Matrix.vecCons (Code.proj 0) (Matrix.vecCons (cBeta (Code.proj 1) (Code.proj 0))
      (fun j => Code.proj j.succ.succ.succ))) (i :> s0 :> w) (fun j => by
        cases j using Fin.cases with
        | zero => simpa using p0
        | succ j =>
          cases j using Fin.cases with
          | zero => simpa using b0
          | succ j => simpa using ev_proj (H := H) (i :> Z :> y :> w) j.succ.succ.succ) hg
  exact ev_cMul (ev_cLt_t p0 p2 l) (ev_cEq_t b1 cc (PA_eq_refl_syn _)) (PA_eq_symm_syn (PA_mul_one_syn ‘1’))

/-- the step facts below `y` of a β-coded candidate `(z, m)`:
`∀ i < y, ∃ s0 s1, rem(z, βmod m i) = s0 ∧ rem(z, βmod m (i+1)) = s1 ∧ g(i, s0, w) = s1`. -/
def recS {l : ℕ} (cg : Code (n + 2)) (z m y : Semiterm ℒₒᵣ ℕ l) (w : Fin n → Semiterm ℒₒᵣ ℕ l) : Semiformula ℒₒᵣ ℕ l :=
  ∀¹ (“#0 < !!(Rew.bShift y)” 🡒 ∃¹ ∃¹ (remS (Rew.bShift (Rew.bShift (Rew.bShift z))) (βmod (Rew.bShift (Rew.bShift (Rew.bShift m))) #2) #1 ⋏
    (remS (Rew.bShift (Rew.bShift (Rew.bShift z))) (βmod (Rew.bShift (Rew.bShift (Rew.bShift m))) ‘#2 + 1’) #0 ⋏
      EvK cg #0 (#2 :> #1 :> fun j => Rew.bShift (Rew.bShift (Rew.bShift (w j)))))))

@[simp] lemma rew_recS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (cg : Code (n + 2)) (z m y : Semiterm ℒₒᵣ ℕ l)
    (w : Fin n → Semiterm ℒₒᵣ ℕ l) : ω ▹ recS cg z m y w = recS cg (ω z) (ω m) (ω y) (fun j => ω (w j)) := by
  unfold recS
  simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
  congr 1; funext x
  cases x using Fin.cases with
  | zero => simp
  | succ x => cases x using Fin.cases <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem tot_cBadX {cg : Code (n + 2)} (hg : TotP cg) :
    TotP (cEq (cBeta (Code.proj 1) (cAdd (Code.proj 0) (Code.one _)))
      (cg.comp (Matrix.vecCons (Code.proj 0) (Matrix.vecCons (cBeta (Code.proj 1) (Code.proj 0))
        (fun j => Code.proj (n := n + 3) j.succ.succ.succ))))) := by
  refine tot_cEq (tot_cBeta (tot_proj 1) (tot_cAdd (tot_proj 0) (tot_one _))) (tot_comp _ _ hg (fun i => ?_))
  cases i using Fin.cases with
  | zero => simpa using tot_proj 0
  | succ i =>
    cases i using Fin.cases with
    | zero => simpa using tot_cBeta (tot_proj 1) (tot_proj 0)
    | succ j => simpa using tot_proj j.succ.succ.succ

/-- `bad(y) = 0` at the top index (𝗣𝗔, by totality of `g`). -/
theorem PA_bad_zero {cg : Code (n + 2)} (hg : TotP cg) {v : Fin (n + 2) → SyntacticTerm ℒₒᵣ} :
    Hyp 𝗣𝗔 H (EvF (cBad cg) ‘0’ (v 1 :> v)) := by
  refine totK (tot_cBadX hg) (v := v 1 :> v) (fun s hx => ?_)
  rw [shift_cons0] at hx
  rw [shift_EvF, shift_cons0]
  exact up1 (fun _ x => Hyp.conv (by simp) (zero_cBad (v := fun i => Rew.shift (v i)) x)) hx

/-- one step fact at a free index `t`. -/
def stepS (cg : Code (n + 2)) (z m t : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ :=
  ∃¹ ∃¹ (remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) (Rew.bShift (Rew.bShift t))) #1 ⋏
    (remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) ‘!!(Rew.bShift (Rew.bShift t)) + 1’) #0 ⋏
      EvK cg #0 (Rew.bShift (Rew.bShift t) :> #1 :> fun j => Rew.bShift (Rew.bShift (w j)))))

theorem recS_allE {T : ArithmeticTheory} {cg : Code (n + 2)} {z m y t : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp T H (recS cg z m y w)) : Hyp T H (“!!t < !!y” 🡒 stepS cg z m t w) := by
  refine Hyp.conv ?_ (Hyp.allE h t)
  simp [stepS, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
  congr 1; funext x
  cases x using Fin.cases with
  | zero => simp [Rew.q_bvar_succ]
  | succ x => cases x using Fin.cases <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

theorem bad_of_step {cg : Code (n + 2)} {Z z m y t : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (l : Hyp PAm H “!!t < !!y”) (hp : Hyp PAm H (pairS Z z m)) (hs : Hyp PAm H (stepS cg z m t w)) :
    Hyp PAm H (EvF (cBad cg) ‘1’ (t :> Z :> y :> w)) := by
  refine Hyp.exK hs (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := ∃¹ (remS (Rew.bShift (Rew.shift z)) (βmod (Rew.bShift (Rew.shift m)) (Rew.bShift (Rew.shift t))) (Rew.bShift &0) ⋏
    (remS (Rew.bShift (Rew.shift z)) (βmod (Rew.bShift (Rew.shift m)) ‘!!(Rew.bShift (Rew.shift t)) + 1’) #0 ⋏
      EvK cg #0 (Rew.bShift (Rew.shift t) :> Rew.bShift &0 :> fun j => Rew.bShift (Rew.shift (w j))))))
    (by simp [stepS, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) a
  refine Hyp.exK a' (fun {H2} s2 b => ?_)
  have b' := Hyp.conv (ψ := remS (Rew.shift (Rew.shift z)) (βmod (Rew.shift (Rew.shift m)) (Rew.shift (Rew.shift t))) (Rew.shift &0) ⋏
    (remS (Rew.shift (Rew.shift z)) (βmod (Rew.shift (Rew.shift m)) ‘!!(Rew.shift (Rew.shift t)) + 1’) &0 ⋏
      EvF cg &0 (Rew.shift (Rew.shift t) :> Rew.shift &0 :> fun j => Rew.shift (Rew.shift (w j)))))
    (by simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rw [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) b
  have r := ev_bad_one (Z := Rew.shift (Rew.shift Z)) (y := Rew.shift (Rew.shift y)) (Hyp.conv (by simp) (s2 (s1 l)))
    (Hyp.conv (by simp) (s2 (s1 hp))) b'.andL b'.andR.andL b'.andR.andR
  rw [shift_EvF, shift_EvF]
  refine Hyp.conv ?_ r
  simp
  refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp

/-- **(b1)** a β-coded candidate `(z, m)`, paired into `Z`, passing the base check and the step checks
below `y`, makes `G = 1`, i.e. `cNot G (Z, y, w) = 0`. -/
theorem PA_G_one {cf : Code n} {cg : Code (n + 2)} (hg : TotP cg) {Z z m y s : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hp : Hyp 𝗣𝗔 H (pairS Z z m)) (h0r : Hyp 𝗣𝗔 H (remS z (βmod m ‘0’) s)) (h0f : Hyp 𝗣𝗔 H (EvF cf s w))
    (hrec : Hyp 𝗣𝗔 H (recS cg z m y w)) :
    Hyp 𝗣𝗔 H (EvF (cNot (cG cf cg)) ‘0’ (Z :> y :> w)) := by
  have e1 := up3 (fun _ a b c => ev_G_first (y := y) a b c) hp h0r h0f
  have hb0 : Hyp 𝗣𝗔 H (EvF (cBad cg) ‘0’ (y :> Z :> y :> w)) := PA_bad_zero (v := Z :> y :> w) hg
  have rf : Hyp 𝗣𝗔 H (EvF (cBad cg).rfind y (Z :> y :> w)) := by
    refine evT_rfind (cBad cg) hb0 ?_
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have hrec1 := Hyp.conv (ψ := recS cg (Rew.shift z) (Rew.shift m) (Rew.shift y) (fun j => Rew.shift (w j)))
      (by unfold Rewriting.shift; simp) (Hyp.wkAs' (Hyp.shift hrec) l)
    have hp1 := Hyp.conv (ψ := pairS (Rew.shift Z) (Rew.shift z) (Rew.shift m))
      (by unfold Rewriting.shift; simp) (Hyp.wkAs' (Hyp.shift hp) l)
    have st := (recS_allE (t := &0) hrec1).mp l
    have bad1 := up3 (fun _ a b c => bad_of_step a b c) l hp1 st
    refine Hyp.exI ‘1’ (Hyp.conv ?_ (Hyp.andI (up PA_ne_one_zero) bad1))
    rw [← evB_subst, shift_cons0, shift_cons0]; simp
  have e2 := up2 (fun _ a b => ev_cEq_t a b (PA_eq_refl_syn _)) rf (up (by simpa using ev_proj (H := H) (Z :> y :> w) 1))
  have g : Hyp 𝗣𝗔 H (EvF (cG cf cg) ‘1’ (Z :> y :> w)) := by
    unfold cG; exact up2 (fun _ a b => ev_cMul a b (PA_eq_symm_syn (PA_mul_one_syn ‘1’))) e1 e2
  unfold cNot
  exact up1 (fun _ a => ev_cEq_f a (ev_zero _) PA_ne_one_zero) g

end GOne

section Inv
variable {n : ℕ} {H : Finset (Proposition ℒₒᵣ)}

/-- the positive recursion invariant at `y`: some `(z, m)` with `rem(z, βmod m 0) = f(w)` and the
step checks below `y`. -/
def invB {l : ℕ} (cf : Code n) (cg : Code (n + 2)) (y : Semiterm ℒₒᵣ ℕ l) (w : Fin n → Semiterm ℒₒᵣ ℕ l) :
    Semiformula ℒₒᵣ ℕ l :=
  ∃¹ ∃¹ ((∃¹ (remS #2 (βmod #1 ‘0’) #0 ⋏ EvK cf #0 (fun j => Rew.bShift (Rew.bShift (Rew.bShift (w j)))))) ⋏
    recS cg #1 #0 (Rew.bShift (Rew.bShift y)) (fun j => Rew.bShift (Rew.bShift (w j))))

@[simp] lemma rew_invB {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (cf : Code n) (cg : Code (n + 2)) (y : Semiterm ℒₒᵣ ℕ l)
    (w : Fin n → Semiterm ℒₒᵣ ℕ l) : ω ▹ invB cf cg y w = invB cf cg (ω y) (fun j => ω (w j)) := by
  simp [invB, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

/-- the pair of `(z, m)` exists. -/
theorem PA_pair_exists {z m : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ}
    (k : ∀ Z : SyntacticTerm ℒₒᵣ, ∀ {H' : Finset (Proposition ℒₒᵣ)}, H ⊆ H' → Hyp 𝗣𝗔 H' (pairS Z z m) → Hyp 𝗣𝗔 H' χ) :
    Hyp 𝗣𝗔 H χ := by
  refine Hyp.cases “!!z < !!m” ?_ ?_
  · refine Hyp.intro_use (fun c => k ‘!!m * !!m + !!z’ (Finset.subset_insert _ _) ?_)
    exact Hyp.orIL (Hyp.andI c (Hyp.mono (by simp) (PA_eq_refl_syn _)))
  · refine Hyp.intro_use (fun c => k ‘(!!z * !!z + !!z) + !!m’ (Finset.subset_insert _ _) ?_)
    exact Hyp.orIR (Hyp.andI c (Hyp.mono (by simp) (PA_eq_refl_syn _)))

/-- **RecCodeP from the invariant**: if the invariant holds at every `y`, the recursion code exists. -/
theorem recCodeP_of_inv {cf : Code n} {cg : Code (n + 2)} (hg : TotP cg)
    (hI : ∀ (H : Finset (Proposition ℒₒᵣ)) (y : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (invB cf cg y w)) :
    RecCodeP cf cg := by
  intro H v
  refine Hyp.exK (hI H (v 0) (fun j => v j.succ)) (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := ∃¹ ((∃¹ (remS (Rew.bShift (Rew.bShift &0)) (βmod #1 ‘0’) #0 ⋏ EvK cf #0 (fun j => Rew.bShift (Rew.bShift (Rew.shift (v j.succ)))))) ⋏
      recS cg (Rew.bShift &0) #0 (Rew.bShift (Rew.shift (v 0))) (fun j => Rew.bShift (Rew.shift (v j.succ)))))
    (by simp [invB, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; done) a
  refine Hyp.exK a' (fun {H2} s2 b => ?_)
  have b' := Hyp.conv (ψ := (∃¹ (remS (Rew.bShift &1) (βmod (Rew.bShift &0) ‘0’) #0 ⋏ EvK cf #0 (fun j => Rew.bShift (Rew.shift (Rew.shift (v j.succ)))))) ⋏
      recS cg &1 &0 (Rew.shift (Rew.shift (v 0))) (fun j => Rew.shift (Rew.shift (v j.succ))))
    (by simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; done) b
  refine Hyp.exK b'.andL (fun {H3} s3 c => ?_)
  have c' := Hyp.conv (ψ := remS &2 (βmod &1 ‘0’) &0 ⋏ EvF cf &0 (fun j => Rew.shift (Rew.shift (Rew.shift (v j.succ)))))
    (by simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rfl) c
  have r3 := Hyp.conv (ψ := recS cg &2 &1 (Rew.shift (Rew.shift (Rew.shift (v 0)))) (fun j => Rew.shift (Rew.shift (Rew.shift (v j.succ)))))
    (by unfold Rewriting.shift; simp) (s3 b'.andR)
  rw [zB_shiftE, zB_shiftE, zB_shiftE]
  refine PA_pair_exists (z := &2) (m := &1) (fun Z {H4} sub hp => ?_)
  refine zexI Z (Hyp.conv ?_ (PA_G_one hg hp (c'.andL.wk sub) (c'.andR.wk sub) (r3.wk sub)))
  refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp

/-- `rem(a, (0+1)·a + 1) = a`. -/
theorem PA_rem_base (a : SyntacticTerm ℒₒᵣ) : Hyp PAm H (remS a (βmod a ‘0’) a) := by
  have e1 : Hyp PAm H “(0 + 1) * !!a = !!a” :=
    PA_eq_trans_syn (PA_mul_congr_syn (PA_zero_add_syn _) (PA_eq_refl_syn a)) (PA_one_mul_syn a)
  have e2 : Hyp PAm H “(0 + 1) * !!a + 1 = !!a + 1” := PA_add_congr_syn e1 (PA_eq_refl_syn _)
  refine PA_rem_intro ‘0’ ?_ ?_
  · exact PA_eq_symm_syn (PA_eq_trans_syn (PA_add_congr_syn (PA_zero_mul_syn _) (PA_eq_refl_syn a)) (PA_zero_add_syn a))
  · exact PA_lt_congr_syn (PA_eq_refl_syn a) (PA_eq_symm_syn e2) (PA_lt_add_pos_syn PA_zero_lt_one_syn)

/-- no step checks below `0`. -/
theorem recS_zero {T : ArithmeticTheory} {cg : Code (n + 2)} {z m : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hT : PAm ⊆ T) : Hyp T H (recS cg z m ‘0’ w) := by
  unfold recS
  refine Hyp.allI ?_
  simp only [LogicalConnective.HomClass.map_imply]
  refine Hyp.impI (Hyp.intro_use (fun l => ?_))
  have l' := Hyp.conv (ψ := “&0 < 0”) (by simp) l
  exact Hyp.absurd l' (Hyp.mono hT (PA_not_lt_zero_syn _))

lemma rewAux_app {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (φ : Semiformula ℒₒᵣ ℕ l) :
    Semiformula.rewAux ω φ = ω ▹ φ := rfl

theorem invB_intro {T : ArithmeticTheory} {cf : Code n} {cg : Code (n + 2)} {y z m s : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ} (hr : Hyp T H (remS z (βmod m ‘0’) s)) (hf : Hyp T H (EvF cf s w))
    (hs : Hyp T H (recS cg z m y w)) : Hyp T H (invB cf cg y w) := by
  unfold invB
  refine Hyp.exI z (Hyp.exI m ?_)
  simp [rewAux_app, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
  refine Hyp.andI (Hyp.exI s (Hyp.conv ?_ (Hyp.andI hr hf))) hs
  simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rfl

/-- **(b2) base**: the invariant at `y = 0`, with `z = m = f(w)`. -/
theorem PA_inv_zero {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) {w : Fin n → SyntacticTerm ℒₒᵣ} :
    Hyp 𝗣𝗔 H (invB cf cg ‘0’ w) := by
  refine totK hf (v := w) (fun s ha => ?_)
  refine Hyp.conv (φ := invB cf cg ‘0’ (fun j => Rew.shift (w j))) (by unfold Rewriting.shift; simp) ?_
  exact invB_intro (up (PA_rem_base &0)) ha (recS_zero (by simp))

end Inv




section Theta
variable {n : ℕ}

/-- parameter-vector congruence under `θP`. -/
lemma θP_ps_congr {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k : ℕ} {ps ps' : Fin p → Semiterm ℒₒᵣ ℕ k}
    (i v : Semiterm ℒₒᵣ ℕ k) (h : ∀ j, ps j = ps' j) : θP θ ps i v = θP θ ps' i v := by
  rw [funext h]

/-- the sequence predicate re-coding the old values and appending `g(y, rem(z, βmod m y), w)`:
parameters `(z, m, y, w)`, bound `#0 = i`, `#1 = val`. -/
def θR (cg : Code (n + 2)) : Semisentence ℒₒᵣ (n + 3 + 1 + 1) :=
  (“#0 < #4 + 1” ⋏ (∃¹ (“#3 = #0 * ((#1 + 1) * #4 + 1) + #2” ⋏ “#2 < (#1 + 1) * #4 + 1”))) ⋎
  (“#0 = #4 + 1” ⋏ (∃¹ ((∃¹ (“#4 = #0 * ((#6 + 1) * #5 + 1) + #1” ⋏ “#1 < (#6 + 1) * #5 + 1”)) ⋏
    (Rew.bind ![] (#2 :> #5 :> #0 :> fun j => #(j.addNat 6)) ▹ codeAux cg))))

lemma θR_eq (cg : Code (n + 2)) {k : ℕ} (Z M Y : Semiterm ℒₒᵣ ℕ k) (W : Fin n → Semiterm ℒₒᵣ ℕ k) (i v : Semiterm ℒₒᵣ ℕ k) :
    θP (θR cg) (Z :> M :> Y :> W) i v =
      ((“!!i < !!Y + 1” ⋏ remS Z (βmod M i) v) ⋎
       (“!!i = !!Y + 1” ⋏ (∃¹ (remS (Rew.bShift Z) (βmod (Rew.bShift M) (Rew.bShift Y)) #0 ⋏
          EvK cg (Rew.bShift v) (Rew.bShift Y :> #0 :> fun j => Rew.bShift (W j)))))) := by
  unfold θP θR
  simp [remS, βmod, EvK]
  refine ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  congr 2
  ext x
  · exact x.elim0
  · cases x using Fin.cases with
    | zero => (simp [Rew.comp_app]; try rfl)
    | succ x =>
      cases x using Fin.cases with
      | zero => (simp [Rew.comp_app]; try rfl)
      | succ x =>
        cases x using Fin.cases with
        | zero => (simp [Rew.comp_app]; try rfl)
        | succ x => (simp [Rew.comp_app]; try rfl)

variable {H : Finset (Proposition ℒₒᵣ)}

theorem remS_congrB {z B B' y : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!B = !!B'”) (h : Hyp PAm H (remS z B y)) :
    Hyp PAm H (remS z B' y) := by
  refine Hyp.exK (φ := “!!(Rew.bShift z) = #0 * !!(Rew.bShift B) + !!(Rew.bShift y)” ⋏ “!!(Rew.bShift y) < !!(Rew.bShift B)”)
    h (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := “!!(Rew.shift z) = &0 * !!(Rew.shift B) + !!(Rew.shift y)” ⋏ “!!(Rew.shift y) < !!(Rew.shift B)”)
    (by simp) a
  have e' := Hyp.conv (ψ := “!!(Rew.shift B) = !!(Rew.shift B')”) (by simp) (s1 e)
  exact Hyp.conv (by simp [remS]) (PA_rem_intro &0
    (PA_eq_trans_syn a'.andL (PA_add_congr_syn (PA_mul_congr_syn (PA_eq_refl_syn _) e') (PA_eq_refl_syn _)))
    (PA_lt_congr_syn (PA_eq_refl_syn _) e' a'.andR))

theorem βmod_congr {m i i' : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!i = !!i'”) :
    Hyp PAm H “!!(βmod m i) = !!(βmod m i')” := by
  simp only [βmod]
  exact PA_add_congr_syn (PA_mul_congr_syn (PA_add_congr_syn e (PA_eq_refl_syn _)) (PA_eq_refl_syn _)) (PA_eq_refl_syn _)

theorem rem_le {z B y : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (remS z B y)) : Hyp PAm H (le y z) := by
  refine Hyp.exK (φ := “!!(Rew.bShift z) = #0 * !!(Rew.bShift B) + !!(Rew.bShift y)” ⋏ “!!(Rew.bShift y) < !!(Rew.bShift B)”)
    h (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := “!!(Rew.shift z) = &0 * !!(Rew.shift B) + !!(Rew.shift y)” ⋏ “!!(Rew.shift y) < !!(Rew.shift B)”)
    (by simp) a
  have l := PA_le_add_syn (H := H1) (Rew.shift y) ‘&0 * !!(Rew.shift B)’
  exact Hyp.conv (by simp [le]) (PA_le_congr_syn (PA_eq_refl_syn _)
    (PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_eq_symm_syn a'.andL)) l)

theorem PA_rem_exists {z B : SyntacticTerm ℒₒᵣ} (hB : Hyp 𝗣𝗔 H “0 < !!B”) :
    Hyp 𝗣𝗔 H (∃¹ remS (Rew.bShift z) (Rew.bShift B) #0) := by
  refine Hyp.exK (PA_div_ex hB z) (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := ∃¹ (“!!(Rew.bShift (Rew.shift z)) = !!(Rew.bShift &0) * !!(Rew.bShift (Rew.shift B)) + #0” ⋏
      “#0 < !!(Rew.bShift (Rew.shift B))”)) (by simp; done) a
  refine Hyp.exK a' (fun {H2} s2 b => ?_)
  have b' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift z)) = &1 * !!(Rew.shift (Rew.shift B)) + &0” ⋏
      “&0 < !!(Rew.shift (Rew.shift B))”) (by simp; done) b
  refine Hyp.conv (φ := ∃¹ remS (Rew.bShift (Rew.shift (Rew.shift z))) (Rew.bShift (Rew.shift (Rew.shift B))) #0)
    (by unfold Rewriting.shift; simp [remS]; done) ?_
  exact Hyp.exI (φ := remS (Rew.bShift (Rew.shift (Rew.shift z))) (Rew.bShift (Rew.shift (Rew.shift B))) #0) &0
    (Hyp.conv (by simp [remS]) (up2 (fun _ a b => PA_rem_intro &1 a b) b'.andL b'.andR))

theorem θ_left {cg : Code (n + 2)} {Z M Y i v : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp PAm H (θP (θR cg) (Z :> M :> Y :> W) i v)) (l : Hyp PAm H “!!i < !!Y + 1”) :
    Hyp PAm H (remS Z (βmod M i) v) := by
  rw [θR_eq] at h
  refine Hyp.orE h (Hyp.intro_use (fun c => c.andR)) (Hyp.intro_use (fun c => PA_lt_irrefl_eq c.andL (Hyp.wkAs' l c)))

theorem θ_right {cg : Code (n + 2)} {Z M Y i v : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp PAm H (θP (θR cg) (Z :> M :> Y :> W) i v)) (e : Hyp PAm H “!!i = !!Y + 1”) :
    Hyp PAm H (∃¹ (remS (Rew.bShift Z) (βmod (Rew.bShift M) (Rew.bShift Y)) #0 ⋏
          EvK cg (Rew.bShift v) (Rew.bShift Y :> #0 :> fun j => Rew.bShift (W j)))) := by
  rw [θR_eq] at h
  refine Hyp.orE h (Hyp.intro_use (fun c => PA_lt_irrefl_eq (Hyp.wkAs' e c) c.andL)) (Hyp.intro_use (fun c => c.andR))

theorem θ_introL {cg : Code (n + 2)} {Z M Y i v : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (l : Hyp PAm H “!!i < !!Y + 1”) (r : Hyp PAm H (remS Z (βmod M i) v)) :
    Hyp PAm H (θP (θR cg) (Z :> M :> Y :> W) i v) := by
  rw [θR_eq]; exact Hyp.orIL (Hyp.andI l r)

theorem θ_introR {cg : Code (n + 2)} {Z M Y i v s0 : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (e : Hyp PAm H “!!i = !!Y + 1”) (r : Hyp PAm H (remS Z (βmod M Y) s0)) (hc : Hyp PAm H (EvF cg v (Y :> s0 :> W))) :
    Hyp PAm H (θP (θR cg) (Z :> M :> Y :> W) i v) := by
  rw [θR_eq]
  refine Hyp.orIR (Hyp.andI e (Hyp.exI s0 (Hyp.conv ?_ (Hyp.andI r hc))))
  simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
  refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp

theorem seqP_at {T : ArithmeticTheory} {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {ps : Fin p → SyntacticTerm ℒₒᵣ}
    {N m z i : SyntacticTerm ℒₒᵣ} (hs : Hyp T H (seqP θ ps N m z)) (l : Hyp T H “!!i < !!N”) :
    Hyp T H (∃¹ (θP θ (fun j => Rew.bShift (ps j)) (Rew.bShift i) #0 ⋏ remS (Rew.bShift z) (βmod (Rew.bShift m) (Rew.bShift i)) #0)) := by
  have h0 := Hyp.conv (ψ := “!!i < !!N” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (ps j)) (Rew.bShift i) #0 ⋏ remS (Rew.bShift z) (βmod (Rew.bShift m) (Rew.bShift i)) #0))
    (by simp [seqP, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; done) (Hyp.allE hs i)
  exact h0.mp l

/-- each index `i < y + 2` has a `θR`-value bounded by `z + c`. -/
theorem θ_exists {cg : Code (n + 2)} {Z M Y sy c i : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hsy : Hyp 𝗣𝗔 H (remS Z (βmod M Y) sy)) (hc : Hyp 𝗣𝗔 H (EvF cg c (Y :> sy :> W)))
    (l : Hyp 𝗣𝗔 H “!!i < (!!Y + 1) + 1”) :
    Hyp 𝗣𝗔 H (∃¹ (θP (θR cg) (Rew.bShift Z :> Rew.bShift M :> Rew.bShift Y :> fun j => Rew.bShift (W j)) (Rew.bShift i) #0 ⋏
      leS #0 (Rew.bShift ‘!!Z + !!c’))) := by
  refine Hyp.orE (up1 (fun _ a => PA_lt_succ_le_syn a) l) ?_ ?_
  · refine Hyp.intro_use (fun e => ?_)
    refine Hyp.exI c (Hyp.conv ?_ (Hyp.andI (up3 (fun _ a b d => θ_introR (cg := cg) (W := W) (M := M) (i := i) a b d) e (Hyp.wkAs' hsy e) (Hyp.wkAs' hc e))
      (Hyp.mono (by simp) (PA_le_congr_syn (PA_eq_refl_syn c) (PA_add_comm_syn _ _) (PA_le_add_syn c Z)))))
    simp [leS, le]
    refine congrArg (fun ps => θP (θR cg) ps i c) (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp
  · refine Hyp.intro_use (fun l' => ?_)
    refine Hyp.exK (PA_rem_exists (z := Z) (B := βmod M i) (up (PA_βmod_pos_syn M i))) (fun {H1} s1 a => ?_)
    have a' := Hyp.conv (ψ := remS (Rew.shift Z) (βmod (Rew.shift M) (Rew.shift i)) &0) (by simp [βmod]) a
    have l1 := Hyp.conv (ψ := “!!(Rew.shift i) < !!(Rew.shift Y) + 1”) (by simp) (s1 l')
    have th := up2 (fun _ a b => θ_introL (cg := cg) (W := fun j => Rew.shift (W j)) a b) l1 a'
    have bd := up1 (fun _ a => PA_le_trans_syn (rem_le a) (PA_le_add_syn _ (Rew.shift c))) a' (H := H1)
    refine Hyp.conv (φ := ∃¹ (θP (θR cg) (Rew.bShift (Rew.shift Z) :> Rew.bShift (Rew.shift M) :> Rew.bShift (Rew.shift Y) :> fun j => Rew.bShift (Rew.shift (W j))) (Rew.bShift (Rew.shift i)) #0 ⋏
      leS #0 (Rew.bShift ‘!!(Rew.shift Z) + !!(Rew.shift c)’))) ?_ ?_
    · unfold Rewriting.shift; simp
      refine θP_ps_congr _ _ _ (fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp
    · refine Hyp.exI &0 (Hyp.conv ?_ (Hyp.andI th bd))
      simp [leS, le]
      refine θP_ps_congr _ _ _ (fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp

theorem ev_uniq {k : ℕ} (c : Code k) {y1 y2 : SyntacticTerm ℒₒᵣ} {v1 v2 : Fin k → SyntacticTerm ℒₒᵣ}
    (he : ∀ j, Hyp PAm H “!!(v1 j) = !!(v2 j)”) (h1 : Hyp PAm H (EvF c y1 v1)) (h2 : Hyp PAm H (EvF c y2 v2)) :
    Hyp PAm H “!!y1 = !!y2” := by
  simpa using uniq_codeAux c H (y1 :> v1) (y2 :> v2) (fun j => by simpa using he j) h1 h2

/-- an old value below `y + 1` is re-coded by the new candidate. -/
theorem seq_val {cg : Code (n + 2)} {Z M Y z' m' i u : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 H (seqP (θR cg) (Z :> M :> Y :> W) ‘(!!Y + 1) + 1’ m' z'))
    (lN : Hyp 𝗣𝗔 H “!!i < (!!Y + 1) + 1”) (l : Hyp 𝗣𝗔 H “!!i < !!Y + 1”) (hu : Hyp 𝗣𝗔 H (remS Z (βmod M i) u)) :
    Hyp 𝗣𝗔 H (remS z' (βmod m' i) u) := by
  refine Hyp.exK (seqP_at _ hs lN) (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := θP (θR cg) (Rew.shift Z :> Rew.shift M :> Rew.shift Y :> fun j => Rew.shift (W j)) (Rew.shift i) &0 ⋏
      remS (Rew.shift z') (βmod (Rew.shift m') (Rew.shift i)) &0) (by
        simp [βmod]
        refine θP_ps_congr _ _ _ (fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp) a
  have l1 := Hyp.conv (ψ := “!!(Rew.shift i) < !!(Rew.shift Y) + 1”) (by simp) (s1 l)
  have hu1 := Hyp.conv (ψ := remS (Rew.shift Z) (βmod (Rew.shift M) (Rew.shift i)) (Rew.shift u)) (by simp [βmod]) (s1 hu)
  have left := up2 (fun _ a b => θ_left a b) a'.andL l1
  have e := up2 (fun _ a b => PA_rem_unique a b) left hu1
  exact Hyp.conv (by simp [βmod]) (up2 (fun _ a b => PA_rem_congr a b) e a'.andR)

/-- the appended value `c = g(y, rem(z, βmod m y), w)` is coded at `y + 1`. -/
theorem seq_top {cg : Code (n + 2)} {Z M Y z' m' sy c : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 H (seqP (θR cg) (Z :> M :> Y :> W) ‘(!!Y + 1) + 1’ m' z'))
    (hsy : Hyp 𝗣𝗔 H (remS Z (βmod M Y) sy)) (hc : Hyp 𝗣𝗔 H (EvF cg c (Y :> sy :> W))) :
    Hyp 𝗣𝗔 H (remS z' (βmod m' ‘!!Y + 1’) c) := by
  have lN : Hyp 𝗣𝗔 H “!!Y + 1 < (!!Y + 1) + 1” := up (PA_lt_add_pos_syn PA_zero_lt_one_syn)
  refine Hyp.exK (seqP_at (i := ‘!!Y + 1’) _ hs lN) (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := θP (θR cg) (Rew.shift Z :> Rew.shift M :> Rew.shift Y :> fun j => Rew.shift (W j)) ‘!!(Rew.shift Y) + 1’ &0 ⋏
      remS (Rew.shift z') (βmod (Rew.shift m') ‘!!(Rew.shift Y) + 1’) &0) (by
        simp [βmod]
        refine θP_ps_congr _ _ _ (fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp) a
  have r := up1 (fun _ a => θ_right a (PA_eq_refl_syn _)) a'.andL
  refine Hyp.exK r (fun {H2} s2 b => ?_)
  have b' := Hyp.conv (ψ := remS (Rew.shift (Rew.shift Z)) (βmod (Rew.shift (Rew.shift M)) (Rew.shift (Rew.shift Y))) &0 ⋏
      EvF cg &1 (Rew.shift (Rew.shift Y) :> &0 :> fun j => Rew.shift (Rew.shift (W j)))) (by
        simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rw [← EvK_zero]
        refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) b
  have hsy2 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift Z)) (βmod (Rew.shift (Rew.shift M)) (Rew.shift (Rew.shift Y))) (Rew.shift (Rew.shift sy)))
    (by unfold Rewriting.shift; simp [βmod]) (s2 (s1 hsy))
  have hc2 := Hyp.conv (ψ := EvF cg (Rew.shift (Rew.shift c)) (Rew.shift (Rew.shift Y) :> Rew.shift (Rew.shift sy) :> fun j => Rew.shift (Rew.shift (W j))))
    (by rw [shift_EvF, shift_EvF]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (s2 (s1 hc))
  have e1 := up2 (fun _ a b => PA_rem_unique a b) b'.andL hsy2
  have e2 := up3 (fun _ a b d => ev_uniq cg (v1 := Rew.shift (Rew.shift Y) :> &0 :> fun j => Rew.shift (Rew.shift (W j)))
      (v2 := Rew.shift (Rew.shift Y) :> Rew.shift (Rew.shift sy) :> fun j => Rew.shift (Rew.shift (W j))) (fun j => by
        refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) j
        · simpa using PA_eq_refl_syn _
        · simpa using a
        · simpa using PA_eq_refl_syn _) b d) e1 b'.andR hc2
  have a2 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift z')) (βmod (Rew.shift (Rew.shift m')) ‘!!(Rew.shift (Rew.shift Y)) + 1’) &1)
    (by unfold Rewriting.shift; simp [βmod]) (s2 a'.andR)
  exact Hyp.conv (by unfold Rewriting.shift; simp [βmod]) (up2 (fun _ a b => PA_rem_congr a b) e2 a2)

theorem stepS_intro {T : ArithmeticTheory} {cg : Code (n + 2)} {z m t a b : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h0 : Hyp T H (remS z (βmod m t) a)) (h1 : Hyp T H (remS z (βmod m ‘!!t + 1’) b)) (hc : Hyp T H (EvF cg b (t :> a :> w))) :
    Hyp T H (stepS cg z m t w) := by
  unfold stepS
  refine Hyp.exI a (Hyp.exI b ?_)
  simp [rewAux_app, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
  refine Hyp.andI (Hyp.conv (by simp [βmod]) h0) (Hyp.andI (Hyp.conv (by simp [βmod]) h1) (Hyp.conv ?_ hc))
  rw [← EvK_zero]
  refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp

theorem recS_intro {T : ArithmeticTheory} {cg : Code (n + 2)} {z m y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp T (H.image Rewriting.shift) (“&0 < !!(Rew.shift y)” 🡒 stepS cg (Rew.shift z) (Rew.shift m) &0 (fun j => Rew.shift (w j)))) :
    Hyp T H (recS cg z m y w) := by
  unfold recS
  refine Hyp.allI (Hyp.conv ?_ h)
  simp [stepS, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
  refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

/-- an old step fact below `y` transfers to the new candidate. -/
theorem step_transfer {cg : Code (n + 2)} {Z M Y z' m' i : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 H (seqP (θR cg) (Z :> M :> Y :> W) ‘(!!Y + 1) + 1’ m' z'))
    (l : Hyp 𝗣𝗔 H “!!i < !!Y”) (st : Hyp 𝗣𝗔 H (stepS cg Z M i W)) : Hyp 𝗣𝗔 H (stepS cg z' m' i W) := by
  refine Hyp.exK st (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := ∃¹ (remS (Rew.bShift (Rew.shift Z)) (βmod (Rew.bShift (Rew.shift M)) (Rew.bShift (Rew.shift i))) (Rew.bShift &0) ⋏
    (remS (Rew.bShift (Rew.shift Z)) (βmod (Rew.bShift (Rew.shift M)) ‘!!(Rew.bShift (Rew.shift i)) + 1’) #0 ⋏
      EvK cg #0 (Rew.bShift (Rew.shift i) :> Rew.bShift &0 :> fun j => Rew.bShift (Rew.shift (W j))))))
    (by simp [stepS, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) a
  refine Hyp.exK a' (fun {H2} s2 b => ?_)
  have b' := Hyp.conv (ψ := remS (Rew.shift (Rew.shift Z)) (βmod (Rew.shift (Rew.shift M)) (Rew.shift (Rew.shift i))) (Rew.shift &0) ⋏
    (remS (Rew.shift (Rew.shift Z)) (βmod (Rew.shift (Rew.shift M)) ‘!!(Rew.shift (Rew.shift i)) + 1’) &0 ⋏
      EvF cg &0 (Rew.shift (Rew.shift i) :> Rew.shift &0 :> fun j => Rew.shift (Rew.shift (W j)))))
    (by simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rw [← EvK_zero]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) b
  have hs2 := Hyp.conv (ψ := seqP (θR cg) (Rew.shift (Rew.shift Z) :> Rew.shift (Rew.shift M) :> Rew.shift (Rew.shift Y) :> fun j => Rew.shift (Rew.shift (W j)))
      ‘(!!(Rew.shift (Rew.shift Y)) + 1) + 1’ (Rew.shift (Rew.shift m')) (Rew.shift (Rew.shift z')))
    (by unfold Rewriting.shift; simp; congr 1; funext x; refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp) (s2 (s1 hs))
  have l2 := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift i)) < !!(Rew.shift (Rew.shift Y))”) (by unfold Rewriting.shift; simp) (s2 (s1 l))
  have l2a : Hyp 𝗣𝗔 H2 “!!(Rew.shift (Rew.shift i)) < !!(Rew.shift (Rew.shift Y)) + 1” := up1 (fun _ a => PA_lt_succ_of_lt_syn a) l2
  have l2b : Hyp 𝗣𝗔 H2 “!!(Rew.shift (Rew.shift i)) + 1 < !!(Rew.shift (Rew.shift Y)) + 1” := up1 (fun _ a => PA_add_lt_add_syn ‘1’ a) l2
  have r0 := seq_val hs2 (up1 (fun _ a => PA_lt_succ_of_lt_syn a) l2a) l2a b'.andL
  have r1 := seq_val hs2 (up1 (fun _ a => PA_add_lt_add_syn ‘1’ a) l2a) l2b b'.andR.andL
  have := stepS_intro r0 r1 b'.andR.andR
  exact Hyp.conv (by unfold Rewriting.shift; simp [stepS]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]) this

end Theta






section Step
variable {n : ℕ} {H : Finset (Proposition ℒₒᵣ)}

/-- the re-coded candidate `(z', m')` satisfies the invariant at `y + 1`. -/
theorem PA_inv_new {cf : Code n} {cg : Code (n + 2)} {Z M Y s z' m' sy c : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 H (seqP (θR cg) (Z :> M :> Y :> W) ‘(!!Y + 1) + 1’ m' z'))
    (hr : Hyp 𝗣𝗔 H (remS Z (βmod M ‘0’) s)) (hfv : Hyp 𝗣𝗔 H (EvF cf s W)) (hrec : Hyp 𝗣𝗔 H (recS cg Z M Y W))
    (hsy : Hyp 𝗣𝗔 H (remS Z (βmod M Y) sy)) (hc : Hyp 𝗣𝗔 H (EvF cg c (Y :> sy :> W))) :
    Hyp 𝗣𝗔 H (invB cf cg ‘!!Y + 1’ W) := by
  have hr' := seq_val hs (up (PA_zero_lt_succ_syn _)) (up (PA_zero_lt_succ_syn Y)) hr
  refine invB_intro hr' hfv (recS_intro (Hyp.impI (Hyp.intro_use (fun l => ?_))))
  have l' := Hyp.conv (ψ := “&0 < !!(Rew.shift Y) + 1”) (by simp) l
  have sh : ∀ {φ}, Hyp 𝗣𝗔 H φ → Hyp 𝗣𝗔 (insert “&0 < !!(Rew.shift ‘!!Y + 1’)” (H.image Rewriting.shift)) (Rewriting.shift φ) :=
    fun h => Hyp.wkAs' (Hyp.shift h) l
  have hs1 := Hyp.conv (ψ := seqP (θR cg) (Rew.shift Z :> Rew.shift M :> Rew.shift Y :> fun j => Rew.shift (W j))
      ‘(!!(Rew.shift Y) + 1) + 1’ (Rew.shift m') (Rew.shift z'))
    (by unfold Rewriting.shift; simp; congr 1; funext x; refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp) (sh hs)
  have hrec1 := Hyp.conv (ψ := recS cg (Rew.shift Z) (Rew.shift M) (Rew.shift Y) (fun j => Rew.shift (W j)))
      (by unfold Rewriting.shift; simp) (sh hrec)
  have hsy1 := Hyp.conv (ψ := remS (Rew.shift Z) (βmod (Rew.shift M) (Rew.shift Y)) (Rew.shift sy)) (by unfold Rewriting.shift; simp [βmod]) (sh hsy)
  have hc1 := Hyp.conv (ψ := EvF cg (Rew.shift c) (Rew.shift Y :> Rew.shift sy :> fun j => Rew.shift (W j)))
      (by rw [shift_EvF, shift_cons0, shift_cons0]) (sh hc)
  refine Hyp.orE (up1 (fun _ a => PA_lt_succ_le_syn a) l') ?_ ?_
  · -- `i = y`: the appended value
    refine Hyp.intro_use (fun e => ?_)
    have lN : Hyp 𝗣𝗔 _ “&0 < (!!(Rew.shift Y) + 1) + 1” :=
      up1 (fun _ a => PA_lt_succ_of_lt_syn a) (Hyp.wkAs' l' e)
    have r0 := seq_val (Hyp.wkAs' hs1 e) lN (Hyp.wkAs' l' e)
      (up2 (fun _ a b => remS_congrB (βmod_congr (PA_eq_symm_syn a)) b) e (Hyp.wkAs' hsy1 e))
    have r1 := up2 (fun _ a b => remS_congrB (βmod_congr (PA_add_congr_syn (PA_eq_symm_syn a) (PA_eq_refl_syn _))) b) e
      (seq_top (Hyp.wkAs' hs1 e) (Hyp.wkAs' hsy1 e) (Hyp.wkAs' hc1 e))
    have hc2 := up2 (fun _ a b => ev_congr cg (v := Rew.shift Y :> Rew.shift sy :> fun j => Rew.shift (W j))
        (v' := &0 :> Rew.shift sy :> fun j => Rew.shift (W j)) (PA_eq_refl_syn _) (fun j => by
          refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) j
          · simpa using PA_eq_symm_syn a
          · simpa using PA_eq_refl_syn _
          · simpa using PA_eq_refl_syn _) b) e (Hyp.wkAs' hc1 e)
    exact stepS_intro r0 r1 hc2
  · -- `i < y`: the old step fact
    refine Hyp.intro_use (fun li => ?_)
    have st := (recS_allE (t := &0) (Hyp.wkAs' hrec1 li)).mp li
    exact step_transfer (Hyp.wkAs' hs1 li) li st

/-- **(b3) re-coding step**: from the old candidate and `c = g(y, rem(z, βmod m y), w)`, the β-coding
lemma yields a new candidate for `y + 1` (bound `z + c`, by `rem ≤ z`). -/
theorem PA_inv_recode {cf : Code n} {cg : Code (n + 2)} {Z M Y s sy c : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hr : Hyp 𝗣𝗔 H (remS Z (βmod M ‘0’) s)) (hfv : Hyp 𝗣𝗔 H (EvF cf s W)) (hrec : Hyp 𝗣𝗔 H (recS cg Z M Y W))
    (hsy : Hyp 𝗣𝗔 H (remS Z (βmod M Y) sy)) (hc : Hyp 𝗣𝗔 H (EvF cg c (Y :> sy :> W))) :
    Hyp 𝗣𝗔 H (invB cf cg ‘!!Y + 1’ W) := by
  have hθ : Hyp 𝗣𝗔 H (∀¹ (“#0 < !!(Rew.bShift ‘(!!Y + 1) + 1’)” 🡒 ∃¹ (θP (θR cg) (fun j => Rew.bShift (Rew.bShift ((Z :> M :> Y :> W) j))) #1 #0 ⋏
      leS #0 (Rew.bShift (Rew.bShift ‘!!Z + !!c’))))) := by
    refine Hyp.allI (Hyp.conv (φ := “&0 < (!!(Rew.shift Y) + 1) + 1” 🡒 ∃¹ (θP (θR cg) (Rew.bShift (Rew.shift Z) :> Rew.bShift (Rew.shift M) :> Rew.bShift (Rew.shift Y) :> fun j => Rew.bShift (Rew.shift (W j))) (Rew.bShift &0) #0 ⋏
      leS #0 (Rew.bShift ‘!!(Rew.shift Z) + !!(Rew.shift c)’))) ?_ ?_)
    · simp; refine θP_ps_congr _ _ _ (fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp
    · refine Hyp.impI (Hyp.intro_use (fun l => ?_))
      have sh : ∀ {φ}, Hyp 𝗣𝗔 H φ → Hyp 𝗣𝗔 (insert “&0 < (!!(Rew.shift Y) + 1) + 1” (H.image Rewriting.shift)) (Rewriting.shift φ) :=
        fun h => Hyp.wkAs' (Hyp.shift h) l
      have hsy1 := Hyp.conv (ψ := remS (Rew.shift Z) (βmod (Rew.shift M) (Rew.shift Y)) (Rew.shift sy)) (by unfold Rewriting.shift; simp [βmod]) (sh hsy)
      have hc1 := Hyp.conv (ψ := EvF cg (Rew.shift c) (Rew.shift Y :> Rew.shift sy :> fun j => Rew.shift (W j)))
        (by rw [shift_EvF, shift_cons0, shift_cons0]) (sh hc)
      exact θ_exists hsy1 hc1 l
  refine Hyp.exK (PA_beta_code_existsP (θR cg) (Z :> M :> Y :> W) hθ) (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := ∃¹ seqP (θR cg) (Rew.bShift (Rew.shift Z) :> Rew.bShift (Rew.shift M) :> Rew.bShift (Rew.shift Y) :> fun j => Rew.bShift (Rew.shift (W j)))
      (Rew.bShift ‘(!!(Rew.shift Y) + 1) + 1’) (Rew.bShift &0) #0)
    (by simp; congr 1; funext x; refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp) a
  refine Hyp.exK a' (fun {H2} s2 b => ?_)
  have b' := Hyp.conv (ψ := seqP (θR cg) (Rew.shift (Rew.shift Z) :> Rew.shift (Rew.shift M) :> Rew.shift (Rew.shift Y) :> fun j => Rew.shift (Rew.shift (W j)))
      ‘(!!(Rew.shift (Rew.shift Y)) + 1) + 1’ &1 &0)
    (by simp; congr 1; funext x; refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;> simp) b
  have t : ∀ {φ}, Hyp 𝗣𝗔 H φ → Hyp 𝗣𝗔 H2 (Rewriting.shift (Rewriting.shift φ)) := fun h => s2 (s1 h)
  have hr2 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift Z)) (βmod (Rew.shift (Rew.shift M)) ‘0’) (Rew.shift (Rew.shift s))) (by unfold Rewriting.shift; simp [βmod]) (t hr)
  have hf2 := Hyp.conv (ψ := EvF cf (Rew.shift (Rew.shift s)) (fun j => Rew.shift (Rew.shift (W j)))) (by rw [shift_EvF, shift_EvF]) (t hfv)
  have hrec2 := Hyp.conv (ψ := recS cg (Rew.shift (Rew.shift Z)) (Rew.shift (Rew.shift M)) (Rew.shift (Rew.shift Y)) (fun j => Rew.shift (Rew.shift (W j))))
    (by unfold Rewriting.shift; simp) (t hrec)
  have hsy2 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift Z)) (βmod (Rew.shift (Rew.shift M)) (Rew.shift (Rew.shift Y))) (Rew.shift (Rew.shift sy))) (by unfold Rewriting.shift; simp [βmod]) (t hsy)
  have hc2 := Hyp.conv (ψ := EvF cg (Rew.shift (Rew.shift c)) (Rew.shift (Rew.shift Y) :> Rew.shift (Rew.shift sy) :> fun j => Rew.shift (Rew.shift (W j))))
    (by rw [shift_EvF, shift_EvF]; refine congrArg _ (funext fun x => ?_); refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp) (t hc)
  exact Hyp.conv (by unfold Rewriting.shift; simp) (PA_inv_new b' hr2 hf2 hrec2 hsy2 hc2)

/-- the step from explicit old data. -/
theorem PA_inv_step {cf : Code n} {cg : Code (n + 2)} (hg : TotP cg) {Z M Y s : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hr : Hyp 𝗣𝗔 H (remS Z (βmod M ‘0’) s)) (hfv : Hyp 𝗣𝗔 H (EvF cf s W)) (hrec : Hyp 𝗣𝗔 H (recS cg Z M Y W)) :
    Hyp 𝗣𝗔 H (invB cf cg ‘!!Y + 1’ W) := by
  refine Hyp.exK (PA_rem_exists (z := Z) (B := βmod M Y) (up (PA_βmod_pos_syn M Y))) (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := remS (Rew.shift Z) (βmod (Rew.shift M) (Rew.shift Y)) &0) (by simp [βmod]) a
  refine totK hg (v := Rew.shift Y :> &0 :> fun j => Rew.shift (W j)) (fun {H2} s2 hx => ?_)
  have hx' := Hyp.conv (ψ := EvF cg &0 (Rew.shift (Rew.shift Y) :> &1 :> fun j => Rew.shift (Rew.shift (W j))))
    (by rw [shift_cons0, shift_cons0]; simp) hx
  have t : ∀ {φ}, Hyp 𝗣𝗔 H φ → Hyp 𝗣𝗔 H2 (Rewriting.shift (Rewriting.shift φ)) := fun h => s2 (s1 h)
  have hr2 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift Z)) (βmod (Rew.shift (Rew.shift M)) ‘0’) (Rew.shift (Rew.shift s))) (by unfold Rewriting.shift; simp [βmod]) (t hr)
  have hf2 := Hyp.conv (ψ := EvF cf (Rew.shift (Rew.shift s)) (fun j => Rew.shift (Rew.shift (W j)))) (by rw [shift_EvF, shift_EvF]) (t hfv)
  have hrec2 := Hyp.conv (ψ := recS cg (Rew.shift (Rew.shift Z)) (Rew.shift (Rew.shift M)) (Rew.shift (Rew.shift Y)) (fun j => Rew.shift (Rew.shift (W j))))
    (by unfold Rewriting.shift; simp) (t hrec)
  have hsy2 := Hyp.conv (ψ := remS (Rew.shift (Rew.shift Z)) (βmod (Rew.shift (Rew.shift M)) (Rew.shift (Rew.shift Y))) &1)
    (by unfold Rewriting.shift; simp [βmod]) (s2 a')
  exact Hyp.conv (by unfold Rewriting.shift; simp) (PA_inv_recode hr2 hf2 hrec2 hsy2 hx')

/-- eliminate the invariant into its three facts. -/
theorem invB_elim {cf : Code n} {cg : Code (n + 2)} {y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ}
    (h : Hyp 𝗣𝗔 H (invB cf cg y w))
    (k : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp 𝗣𝗔 H ψ → Hyp 𝗣𝗔 H' (Rewriting.shift (Rewriting.shift (Rewriting.shift ψ)))) →
      Hyp 𝗣𝗔 H' (remS &2 (βmod &1 ‘0’) &0) → Hyp 𝗣𝗔 H' (EvF cf &0 (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) →
      Hyp 𝗣𝗔 H' (recS cg &2 &1 (Rew.shift (Rew.shift (Rew.shift y))) (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) →
      Hyp 𝗣𝗔 H' (Rewriting.shift (Rewriting.shift (Rewriting.shift χ)))) : Hyp 𝗣𝗔 H χ := by
  refine Hyp.exK h (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := ∃¹ ((∃¹ (remS (Rew.bShift (Rew.bShift &0)) (βmod #1 ‘0’) #0 ⋏ EvK cf #0 (fun j => Rew.bShift (Rew.bShift (Rew.shift (w j)))))) ⋏
      recS cg (Rew.bShift &0) #0 (Rew.bShift (Rew.shift y)) (fun j => Rew.bShift (Rew.shift (w j)))))
    (by simp [invB, βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; done) a
  refine Hyp.exK a' (fun {H2} s2 b => ?_)
  have b' := Hyp.conv (ψ := (∃¹ (remS (Rew.bShift &1) (βmod (Rew.bShift &0) ‘0’) #0 ⋏ EvK cf #0 (fun j => Rew.bShift (Rew.shift (Rew.shift (w j)))))) ⋏
      recS cg &1 &0 (Rew.shift (Rew.shift y)) (fun j => Rew.shift (Rew.shift (w j))))
    (by simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; done) b
  refine Hyp.exK b'.andL (fun {H3} s3 c => ?_)
  have c' := Hyp.conv (ψ := remS &2 (βmod &1 ‘0’) &0 ⋏ EvF cf &0 (fun j => Rew.shift (Rew.shift (Rew.shift (w j)))))
    (by simp [βmod, Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]; rfl) c
  have r3 := Hyp.conv (ψ := recS cg &2 &1 (Rew.shift (Rew.shift (Rew.shift y))) (fun j => Rew.shift (Rew.shift (Rew.shift (w j)))))
    (by unfold Rewriting.shift; simp) (s3 b'.andR)
  exact k (fun h => s3 (s2 (s1 h))) c'.andL c'.andR r3

theorem PA_inv_succ {cf : Code n} {cg : Code (n + 2)} (hg : TotP cg) {y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp 𝗣𝗔 H (invB cf cg y w)) : Hyp 𝗣𝗔 H (invB cf cg ‘!!y + 1’ w) :=
  invB_elim h (fun {H'} t hr hf hrec => Hyp.conv (by unfold Rewriting.shift; simp) (PA_inv_step hg hr hf hrec))

/-- **the invariant at every `y`** (𝗣𝗔 induction). -/
theorem PA_inv_all {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) (hg : TotP cg) (H : Finset (Proposition ℒₒᵣ))
    (y : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (invB cf cg y w) := by
  have hall : Hyp 𝗣𝗔 H (∀¹ invB cf cg #0 (fun j => Rew.bShift (w j))) := by
    refine PA_ind_syn _ (Hyp.conv (by simp) (PA_inv_zero (cg := cg) hf (w := w))) ?_
    refine Hyp.allI (Hyp.conv (φ := invB cf cg &0 (fun j => Rew.shift (w j)) 🡒 invB cf cg ‘&0 + 1’ (fun j => Rew.shift (w j))) ?_ ?_)
    · simp [Rew.q_bvar_succ, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]
      done
    · exact Hyp.impI (PA_inv_succ hg (Hyp.hyp (Finset.mem_insert_self _ _)))
  exact Hyp.conv (by simp) (Hyp.allE hall y)

/-- **`RecCodeP` discharged** for PA-total `f`, `g`. -/
theorem recCodeP_of_tot {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) (hg : TotP cg) : RecCodeP cf cg :=
  recCodeP_of_inv hg (PA_inv_all hf hg)

/-- **cPrec is PA-total**, unconditionally in the totality of its parts. -/
theorem tot_cPrec' {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) (hg : TotP cg) : TotP (cPrec cf cg) :=
  tot_cPrec hf hg (recCodeP_of_tot hf hg)

end Step

section TotU

/-- **PA-totality of every pinned `Ex` program**, now without the `RecCodeP` side conditions. -/
theorem tot_Ex_code' : ∀ {n : ℕ} (e : Ex n), TotP e.code
  | _, Ex.var i => tot_proj i
  | n, Ex.zero => tot_zero n
  | n, Ex.one => tot_one n
  | _, Ex.add a b => tot_cAdd (tot_Ex_code' a) (tot_Ex_code' b)
  | _, Ex.mul a b => tot_cMul (tot_Ex_code' a) (tot_Ex_code' b)
  | _, Ex.sub a b => tot_cSub (tot_Ex_code' a) (tot_Ex_code' b)
  | _, Ex.eq a b => tot_cEq (tot_Ex_code' a) (tot_Ex_code' b)
  | _, Ex.lt a b => tot_cLt (tot_Ex_code' a) (tot_Ex_code' b)
  | _, Ex.ifz a b c => tot_cIfz (tot_Ex_code' a) (tot_Ex_code' b) (tot_Ex_code' c)
  | _, Ex.sqrt a => tot_cSqrt (tot_Ex_code' a)
  | _, Ex.divS a d => tot_cDivS (tot_Ex_code' a) (tot_Ex_code' d)
  | _, Ex.comp f g => tot_comp _ _ (tot_Ex_code' f) (fun i => tot_Ex_code' (g i))
  | _, Ex.prec f g => tot_cPrec' (tot_Ex_code' f) (tot_Ex_code' g)

theorem tot_cCur' : TotP cCur := tot_cCur (recCodeP_of_tot (tot_proj 0) (tot_cStep (tot_proj 1)))

theorem tot_cPow' : TotP cPow := tot_cPow (recCodeP_of_tot (tot_one 1) (tot_cMul (tot_proj 1) (tot_proj 2)))

theorem tot_cLf' (hL : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ zB cCur v)) : TotP cLf :=
  tot_cLf (recCodeP_of_tot (tot_proj 0) (tot_cStep (tot_proj 1))) hL

theorem tot_cOkSearch' (hL : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ zB cCur v)) :
    TotP cOkSearch :=
  tot_cOkSearch (recCodeP_of_tot (tot_proj 0) (tot_cStep (tot_proj 1))) hL

end TotU

end PCNPStep2.CU
