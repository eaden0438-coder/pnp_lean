import Audit.PALeib

/-! # β-code existence for a finite sequence — building blocks (purely syntactic LK2). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.CU

section BX
variable {G : Finset (Proposition ℒₒᵣ)}

theorem PA_copr_symm {A B : SyntacticTerm ℒₒᵣ} (h : Hyp 𝗣𝗔 G (coprF A B)) : Hyp 𝗣𝗔 G (coprF B A) := by
  refine Hyp.allI ?_
  refine Hyp.conv (φ := dvdF &0 (Rew.shift B) 🡒 (dvdF &0 (Rew.shift A) 🡒 “&0 = 1”)) (by simp) ?_
  refine Hyp.impI (Hyp.intro_use (fun hB0 => Hyp.impI ?_))
  refine Hyp.intro_use (fun hA => ?_)
  have hB := hA.wkAs hB0 (Finset.subset_insert _ _)
  have h' := hA.wkAs (Hyp.shift h) (fun y hy => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))
  exact PA_copr_elim (Hyp.conv (by simp) h') hA hB

/-- `y ≤ m ⊢ y < (i+1)·m + 1`. -/
theorem PA_lt_βmod_syn {y m : SyntacticTerm ℒₒᵣ} (i : SyntacticTerm ℒₒᵣ) {H : Finset (Proposition ℒₒᵣ)}
    (h : Hyp PAm H (le y m)) : Hyp PAm H “!!y < (!!i + 1) * !!m + 1” := by
  have l1 : Hyp PAm H (le ‘1’ ‘!!i + 1’) := PA_one_le_syn (PA_zero_lt_succ_syn i)
  have l2 := PA_le_congr_syn (PA_one_mul_syn m) (PA_eq_refl_syn _) (PA_mul_le_mul_syn m l1)
  have l3 : Hyp PAm H “!!m < (!!i + 1) * !!m + 1” := PA_lt_of_lt_of_le_syn
    (PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_refl_syn _) (PA_lt_add_pos_syn (t := m) PA_zero_lt_one_syn))
    (PA_le_congr_syn (PA_eq_refl_syn _) (PA_eq_refl_syn _) (Hyp.orE l2
      (Hyp.intro_use (fun e => Hyp.orIL (PA_add_congr_syn e (PA_eq_refl_syn _))))
      (Hyp.intro_use (fun l => Hyp.orIR (PA_add_lt_add_syn _ l)))))
  refine Hyp.orE h ?_ ?_
  · exact Hyp.intro_use (fun e => PA_lt_congr_syn (PA_eq_symm_syn e) (PA_eq_refl_syn _) (l3.wk (Finset.subset_insert _ _)))
  · exact Hyp.intro_use (fun l => PA_lt_trans_syn l (l3.wk (Finset.subset_insert _ _)))

end BX

/-- continuation-style `∃`-elimination with a lifting function for the old context. -/
theorem Hyp.exK {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {φ : Semiproposition ℒₒᵣ 1}
    {χ : Proposition ℒₒᵣ} (h : Hyp T H (∃¹ φ))
    (k : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) →
      Hyp T H' (Rewriting.free φ) → Hyp T H' (Rewriting.shift χ)) : Hyp T H χ :=
  Hyp.exE h (k (fun h' => (Hyp.shift h').wk (Finset.subset_insert _ _)) (Hyp.hyp (Finset.mem_insert_self _ _)))

section BR
variable {H : Finset (Proposition ℒₒᵣ)}

theorem PA_rem_intro {z B y : SyntacticTerm ℒₒᵣ} (q : SyntacticTerm ℒₒᵣ) (e : Hyp PAm H “!!z = !!q * !!B + !!y”)
    (l : Hyp PAm H “!!y < !!B”) : Hyp PAm H (remS z B y) :=
  Hyp.exI q (Hyp.conv (by simp [remS]) (Hyp.andI e l))

/-- remainder transfer: `x = k·P + z`, `D ∣ P`, `rem(z,D) = y` ⊢ `rem(x,D) = y`. -/
theorem PA_rem_transfer {x k P z D y : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!x = !!k * !!P + !!z”)
    (hD : Hyp PAm H (dvdF D P)) (hz : Hyp PAm H (remS z D y)) : Hyp PAm H (remS x D y) := by
  refine Hyp.exK hD (fun {H'} s hj => ?_)
  refine Hyp.exK (φ := (“!!(Rew.bShift (Rew.shift z)) = #0 * !!(Rew.bShift (Rew.shift D)) + !!(Rew.bShift (Rew.shift y))” ⋏
      “!!(Rew.bShift (Rew.shift y)) < !!(Rew.bShift (Rew.shift D))”)) (Hyp.conv (by simp [remS]) (s hz)) (fun {H''} s' hq => ?_)
  have hj' : Hyp PAm H'' “!!(Rew.shift (Rew.shift P)) = &1 * !!(Rew.shift (Rew.shift D))” :=
    Hyp.conv (by simp) (s' hj)
  have hq' : Hyp PAm H'' (“!!(Rew.shift (Rew.shift z)) = &0 * !!(Rew.shift (Rew.shift D)) + !!(Rew.shift (Rew.shift y))” ⋏
      “!!(Rew.shift (Rew.shift y)) < !!(Rew.shift (Rew.shift D))”) := Hyp.conv (by simp [remS]) hq
  have e1' : Hyp PAm H'' “!!(Rew.shift (Rew.shift x)) = !!(Rew.shift (Rew.shift k)) * !!(Rew.shift (Rew.shift P)) + !!(Rew.shift (Rew.shift z))” :=
    Hyp.conv (by simp) (s' (s e1))
  have := PA_modeq_trans_eq (PA_modeq_dvd_eq e1' hj') hq'.andL
  exact Hyp.conv (by simp [remS]) (PA_rem_intro _ this hq'.andR)

/-- the new element: `x = k·M + c`, `c < M` ⊢ `rem(x,M) = c`. -/
theorem PA_rem_of_modeq {x k M c : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!x = !!k * !!M + !!c”)
    (l : Hyp PAm H “!!c < !!M”) : Hyp PAm H (remS x M c) := PA_rem_intro k e l

end BR

section BC
variable {G : Finset (Proposition ℒₒᵣ)}

@[simp] lemma rew_βmod {n n' : ℕ} (ω : Rew ℒₒᵣ ℕ n ℕ n') (m i : Semiterm ℒₒᵣ ℕ n) :
    ω (βmod m i) = βmod (ω m) (ω i) := by simp [βmod]

@[simp] lemma rew_remS {n n' : ℕ} (ω : Rew ℒₒᵣ ℕ n ℕ n') (z B y : Semiterm ℒₒᵣ ℕ n) :
    ω ▹ remS z B y = remS (ω z) (ω B) (ω y) := by
  simp [remS]

/-- coprimality is Leibniz-congruent in its second argument (via `hyp_leib`). -/
theorem PA_copr_congr_right {A B B' : SyntacticTerm ℒₒᵣ} (e : Hyp 𝗣𝗔 G “!!B = !!B'”) (h : Hyp 𝗣𝗔 G (coprF A B)) :
    Hyp 𝗣𝗔 G (coprF A B') := by
  have := hyp_leib (T := 𝗣𝗔) (fun _ h => PAm_subset_PA h) (coprS (#0 : Semiterm ℒₒᵣ ℕ 2) #1) ![A, B] ![A, B']
    (fun x => &x) (fun i => by
      fin_cases i
      · exact up (PA_eq_refl_syn A)
      · simpa using e) (Hyp.conv (by simp) h)
  exact Hyp.conv (by simp) this

/-- the new modulus `(n+1)m+1` is coprime to `(j+1)m+1` whenever `j = n + e` and `e ∣ m`. -/
theorem PA_copr_new {m n e j : SyntacticTerm ℒₒᵣ} (hj : Hyp 𝗣𝗔 G “!!j = !!n + !!e”) (he : Hyp 𝗣𝗔 G (dvdF e m)) :
    Hyp 𝗣𝗔 G (coprF (βmod m n) (βmod m j)) := by
  have h0 := PA_moduli_copr_syn (P := ‘!!n + 1’) he
  refine PA_copr_congr_right (B := ‘((!!n + 1) + !!e) * !!m + 1’) ?_ (Hyp.conv (by simp [βmod]) h0)
  have a1 : Hyp PAm G (“!!j = !!n + !!e” 🡒 “((!!n + 1) + !!e) * !!m + 1 = (!!j + 1) * !!m + 1”) := by
    refine Hyp.impI (Hyp.intro_use (fun hj' => ?_))
    refine PA_add_congr_syn (PA_mul_congr_syn ?_ (PA_eq_refl_syn m)) (PA_eq_refl_syn _)
    refine PA_eq_trans_syn (PA_add_assoc_syn _ _ _) (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn n) (PA_add_comm_syn _ _)) ?_)
    exact PA_eq_trans_syn (PA_eq_symm_syn (PA_add_assoc_syn _ _ _)) (PA_add_congr_syn (PA_eq_symm_syn hj') (PA_eq_refl_syn _))
  exact Hyp.conv (by simp [βmod]) ((up a1).mp hj)

end BC

/-! ### the induction invariant -/

@[simp] lemma comp_subst_emb2 {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (a b : Semiterm ℒₒᵣ ℕ k) (θ : Semisentence ℒₒᵣ 2) :
    (Rewriting.app (ω.comp ((Rew.subst ![a, b]).comp Rew.emb))) θ = (Rewriting.app ((Rew.subst ![ω a, ω b]).comp Rew.emb)) θ := by
  congr 2
  ext x
  · fin_cases x <;> simp [Rew.comp_app]
  · exact x.elim

/-- `θ(i, y)` for a parameter-free definable `θ`. -/
def θF (θ : Semisentence ℒₒᵣ 2) {k : ℕ} (i y : Semiterm ℒₒᵣ ℕ k) : Semiformula ℒₒᵣ ℕ k :=
  Rew.subst ![i, y] ▹ (Rewriting.emb θ : Semiformula ℒₒᵣ ℕ 2)

@[simp] lemma rew_θF (θ : Semisentence ℒₒᵣ 2) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (i y : Semiterm ℒₒᵣ ℕ k) :
    ω ▹ θF θ i y = θF θ (ω i) (ω y) := by
  simp [θF, ← TransitiveRewriting.comp_app]

/-- `t ≤ u` at any depth. -/
def leS {k : ℕ} (t u : Semiterm ℒₒᵣ ℕ k) : Semiformula ℒₒᵣ ℕ k := “!!t = !!u” ⋎ “!!t < !!u”

@[simp] lemma rew_leS {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (t u : Semiterm ℒₒᵣ ℕ k) :
    ω ▹ leS t u = leS (ω t) (ω u) := by simp [leS]

lemma leS_zero (t u : SyntacticTerm ℒₒᵣ) : leS t u = le t u := rfl

/-- invariant after `n` CRT steps: `0 < P`, `βᵢ ∣ P` for `i < n`, `P ⊥ βⱼ` for `n ≤ j < N`,
and `z` β-codes `θ(i, ·)` for `i < n`. -/
def ivS (θ : Semisentence ℒₒᵣ 2) {k : ℕ} (N m n P z : Semiterm ℒₒᵣ ℕ k) : Semiformula ℒₒᵣ ℕ k :=
  “0 < !!P” ⋏ ((∀¹ (“#0 < !!(Rew.bShift n)” 🡒 dvdS (βmod (Rew.bShift m) #0) (Rew.bShift P))) ⋏
  ((∀¹ (leS (Rew.bShift n) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒 coprS (Rew.bShift P) (βmod (Rew.bShift m) #0)))) ⋏
  (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (θF θ #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0)))))

@[simp] lemma rew_ivS (θ : Semisentence ℒₒᵣ 2) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (N m n P z : Semiterm ℒₒᵣ ℕ k) :
    ω ▹ ivS θ N m n P z = ivS θ (ω N) (ω m) (ω n) (ω P) (ω z) := by
  simp [ivS]

@[simp] lemma rewAux_ivS (θ : Semisentence ℒₒᵣ 2) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (N m n P z : Semiterm ℒₒᵣ ℕ k) :
    Semiformula.rewAux ω (ivS θ N m n P z) = ivS θ (ω N) (ω m) (ω n) (ω P) (ω z) := rew_ivS θ ω N m n P z

section Step
variable {G : Finset (Proposition ℒₒᵣ)}

theorem PA_βmod_congr (m : SyntacticTerm ℒₒᵣ) {i i' : SyntacticTerm ℒₒᵣ} {H : Finset (Proposition ℒₒᵣ)}
    (e : Hyp PAm H “!!i = !!i'”) : Hyp PAm H “!!(βmod m i) = !!(βmod m i')” :=
  Hyp.conv (by simp [βmod]) (PA_add_congr_syn (PA_mul_congr_syn (PA_add_congr_syn e (PA_eq_refl_syn ‘1’)) (PA_eq_refl_syn m))
    (PA_eq_refl_syn ‘1’))

/-- step, divisibility part. -/
theorem PA_step_dvd {m n P : SyntacticTerm ℒₒᵣ}
    (h : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 dvdS (βmod (Rew.bShift m) #0) (Rew.bShift P)))) :
    Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift ‘!!n + 1’)” 🡒 dvdS (βmod (Rew.bShift m) #0) (Rew.bShift ‘!!P * !!(βmod m n)’))) := by
  refine Hyp.allI ?_
  refine Hyp.conv (φ := “&0 < !!(Rew.shift n) + 1” 🡒 dvdF (βmod (Rew.shift m) &0) ‘!!(Rew.shift P) * !!(βmod (Rew.shift m) (Rew.shift n))’)
    (by simp [βmod]) ?_
  refine Hyp.impI (Hyp.intro_use (fun l => ?_))
  have hsh := Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift (Rew.shift n))” 🡒
    dvdS (βmod (Rew.bShift (Rew.shift m)) #0) (Rew.bShift (Rew.shift P)))) (by simp) (Hyp.shift h)
  have hs := Hyp.allE (l.wkAs hsh (Finset.subset_insert _ _)) &0
  refine Hyp.orE (up1 (fun _ a => PA_lt_succ_le_syn a) l) ?_ ?_
  · refine Hyp.intro_use (fun e => ?_)
    exact up1 (fun _ e => PA_dvd_intro (Rew.shift P) (PA_mul_congr_syn (PA_eq_refl_syn _) (PA_βmod_congr _ (PA_eq_symm_syn e)))) e
  · refine Hyp.intro_use (fun l' => ?_)
    have hs' := Hyp.conv (ψ := “&0 < !!(Rew.shift n)” 🡒 dvdF (βmod (Rew.shift m) &0) (Rew.shift P)) (by simp [βmod])
      (l'.wkAs hs (Finset.subset_insert _ _))
    exact up1 (fun _ a => PA_dvd_congr_syn (PA_mul_comm_syn _ _) (PA_dvd_mul_left_syn _ a)) (hs'.mp l')

section Aux
variable {H : Finset (Proposition ℒₒᵣ)}

theorem up3 {a b c d : Proposition ℒₒᵣ}
    (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp PAm G a → Hyp PAm G b → Hyp PAm G c → Hyp PAm G d)
    (ha : Hyp 𝗣𝗔 H a) (hb : Hyp 𝗣𝗔 H b) (hc : Hyp 𝗣𝗔 H c) : Hyp 𝗣𝗔 H d :=
  (((up (Hyp.impI (Hyp.impI (Hyp.impI (f _ (Hyp.hyp (by simp)) (Hyp.hyp (by simp))
    (Hyp.hyp (Finset.mem_insert_self _ _))))))).mp ha).mp hb).mp hc

/-- weaken `h` into the context of a just-introduced hypothesis. -/
theorem Hyp.wkAs' {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {p q φ : Proposition ℒₒᵣ}
    (h : Hyp T H φ) (hq : Hyp T (insert p H) q) : Hyp T (insert p H) φ := h.wk (Finset.subset_insert _ _)

theorem PA_lt_of_le_of_lt_syn {a b c : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (le a b)) (l : Hyp PAm H “!!b < !!c”) :
    Hyp PAm H “!!a < !!c” := by
  refine Hyp.orE h ?_ ?_
  · exact Hyp.intro_use (fun e => PA_lt_congr_syn (PA_eq_symm_syn e) (PA_eq_refl_syn _) (Hyp.wkAs' l e))
  · exact Hyp.intro_use (fun l' => PA_lt_trans_syn l' (Hyp.wkAs' l l'))


theorem PA_lt_of_succ_le_syn {t u : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (le ‘!!t + 1’ u)) : Hyp PAm H “!!t < !!u” :=
  PA_lt_of_lt_of_le_syn (PA_lt_add_pos_syn PA_zero_lt_one_syn) h

theorem PA_pos_of_add_eq_lt_syn {n e j : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H “!!n + !!e = !!j”) (l : Hyp PAm H “!!n < !!j”) :
    Hyp PAm H “0 < !!e” := by
  refine Hyp.orE (PA_zero_le_syn e) ?_ (Hyp.hyp (Finset.mem_insert_self _ _))
  refine Hyp.intro_use (fun e0 => ?_)
  have h' := Hyp.wkAs' h e0
  have : Hyp PAm _ “!!n = !!j” := PA_eq_trans_syn (PA_eq_symm_syn (PA_add_zero_syn n))
    (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn n) e0) h')
  exact PA_lt_irrefl_eq this (Hyp.wkAs' l e0)

theorem PA_lt_succ_of_lt_syn {a b : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!a < !!b”) : Hyp PAm H “!!a < !!b + 1” :=
  PA_lt_trans_syn l (PA_lt_add_pos_syn PA_zero_lt_one_syn)

theorem PA_βmod_pos_syn (m i : SyntacticTerm ℒₒᵣ) : Hyp PAm H “0 < !!(βmod m i)” :=
  Hyp.conv (by simp [βmod]) (PA_zero_lt_succ_syn ‘(!!i + 1) * !!m’)

end Aux

/-- step, coprimality part: `P·βₙ ⊥ βⱼ` for `n+1 ≤ j < N`, using `e ∣ m` for `0 < e ≤ N`. -/
theorem PA_step_copr {N m n P : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 (Rew.bShift m)))))
    (hP : Hyp 𝗣𝗔 G “0 < !!P”)
    (hC : Hyp 𝗣𝗔 G (∀¹ (leS (Rew.bShift n) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒
      coprS (Rew.bShift P) (βmod (Rew.bShift m) #0))))) :
    Hyp 𝗣𝗔 G (∀¹ (leS (Rew.bShift ‘!!n + 1’) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒
      coprS (Rew.bShift ‘!!P * !!(βmod m n)’) (βmod (Rew.bShift m) #0)))) := by
  refine Hyp.allI ?_
  refine Hyp.conv (φ := le ‘!!(Rew.shift n) + 1’ &0 🡒 (“&0 < !!(Rew.shift N)” 🡒
    coprF ‘!!(Rew.shift P) * !!(βmod (Rew.shift m) (Rew.shift n))’ (βmod (Rew.shift m) &0))) (by simp [βmod, leS]) ?_
  refine Hyp.impI (Hyp.intro_use (fun lj => Hyp.impI (Hyp.intro_use (fun lN => ?_))))
  have sh : ∀ {ψ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) := fun h => Hyp.wkAs' (Hyp.wkAs' (Hyp.shift h) lj) lN
  have nj : Hyp 𝗣𝗔 _ “!!(Rew.shift n) < &0” := up1 (fun _ a => PA_lt_of_succ_le_syn a) (Hyp.wkAs' lj lN)
  have hCs := Hyp.conv (ψ := ∀¹ (leS (Rew.bShift (Rew.shift n)) #0 🡒 (“#0 < !!(Rew.bShift (Rew.shift N))” 🡒
      coprS (Rew.bShift (Rew.shift P)) (βmod (Rew.bShift (Rew.shift m)) #0)))) (by simp) (sh hC)
  have hC0 := Hyp.conv (ψ := le (Rew.shift n) &0 🡒 (“&0 < !!(Rew.shift N)” 🡒 coprF (Rew.shift P) (βmod (Rew.shift m) &0)))
    (by simp [leS, βmod]) (Hyp.allE hCs &0)
  have cOld := (hC0.mp (Hyp.orIR nj)).mp lN
  refine Hyp.exK (up1 (fun _ a => PA_add_eq_of_lt_syn a) nj) (fun {Δ} s he => ?_)
  have he' := Hyp.conv (ψ := “&0 < &1 + 1” ⋏ “!!(Rew.shift (Rew.shift n)) + &0 = &1”) (by simp) he
  refine Hyp.conv (φ := coprF ‘!!(Rew.shift (Rew.shift P)) * !!(βmod (Rew.shift (Rew.shift m)) (Rew.shift (Rew.shift n)))’
    (βmod (Rew.shift (Rew.shift m)) &1)) (by simp [βmod]) ?_
  have nj2 := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift n)) < &1”) (by simp) (s nj)
  have lN2 := Hyp.conv (ψ := “&1 < !!(Rew.shift (Rew.shift N))”) (by simp) (s lN)
  have e0pos : Hyp 𝗣𝗔 Δ “0 < &0” := up2 (fun _ a b => PA_pos_of_add_eq_lt_syn a b) he'.andR nj2
  have eN : Hyp 𝗣𝗔 Δ “&0 < !!(Rew.shift (Rew.shift N)) + 1” :=
    up2 (fun _ a b => PA_lt_succ_of_lt_syn (PA_lt_of_le_of_lt_syn (PA_lt_succ_le_syn a) b)) he'.andL lN2
  have hMs := Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift (Rew.shift (Rew.shift N))) + 1” 🡒
      (“#0 = 0” ⋎ dvdS #0 (Rew.bShift (Rew.shift (Rew.shift m)))))) (by simp) (s (sh hM))
  have hM0 := Hyp.conv (ψ := “&0 < !!(Rew.shift (Rew.shift N)) + 1” 🡒 (“&0 = 0” ⋎ dvdF &0 (Rew.shift (Rew.shift m))))
    (by simp) (Hyp.allE hMs &0)
  have hdv : Hyp 𝗣𝗔 Δ (dvdF &0 (Rew.shift (Rew.shift m))) :=
    Hyp.orE (hM0.mp eN) (Hyp.intro_use (fun z => up2 (fun _ a b => PA_lt_irrefl_eq (PA_eq_symm_syn a) b) z (Hyp.wkAs' e0pos z)))
      (Hyp.hyp (Finset.mem_insert_self _ _))
  have cNew := PA_copr_new (up1 (fun _ a => PA_eq_symm_syn a) he'.andR) hdv
  have cOld' := Hyp.conv (ψ := coprF (Rew.shift (Rew.shift P)) (βmod (Rew.shift (Rew.shift m)) &1)) (by simp [βmod]) (s cOld)
  have hP2 := Hyp.conv (ψ := “0 < !!(Rew.shift (Rew.shift P))”) (by simp) (s (sh hP))
  exact PA_copr_symm (PA_copr_mul_syn (up (PA_βmod_pos_syn _ _)) hP2 (PA_copr_symm cOld') (PA_copr_symm cNew))

/-- step, remainder part: the new code `x` (≡ z mod P, ≡ yₙ mod βₙ) codes `θ(i,·)` for all `i < n+1`. -/
theorem PA_step_rem (θ : Semisentence ℒₒᵣ 2) {m n P z x k k2 yn : SyntacticTerm ℒₒᵣ}
    (hx1 : Hyp 𝗣𝗔 G “!!x = !!k * !!P + !!z”) (hx2 : Hyp 𝗣𝗔 G “!!x = !!k2 * !!(βmod m n) + !!yn”)
    (hyl : Hyp 𝗣𝗔 G “!!yn < !!(βmod m n)”) (hyθ : Hyp 𝗣𝗔 G (θF θ n yn))
    (hD : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 dvdS (βmod (Rew.bShift m) #0) (Rew.bShift P))))
    (hR : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (θF θ #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0)))) :
    Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift ‘!!n + 1’)” 🡒 ∃¹ (θF θ #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift x)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0))) := by
  refine Hyp.allI ?_
  refine Hyp.conv (φ := “&0 < !!(Rew.shift n) + 1” 🡒 ∃¹ (θF θ &0 #0 ⋏
      remS (Rew.bShift (Rew.shift x)) (βmod (Rew.bShift (Rew.shift m)) &0) #0)) (by simp [βmod]) ?_
  refine Hyp.impI (Hyp.intro_use (fun l => ?_))
  have sh : ∀ {ψ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) := fun h => Hyp.wkAs' (Hyp.shift h) l
  refine Hyp.orE (up1 (fun _ a => PA_lt_succ_le_syn a) l) ?_ ?_
  · refine Hyp.intro_use (fun e => ?_)
    have s2 : ∀ {ψ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) := fun h => Hyp.wkAs' (sh h) e
    refine Hyp.exI (Rew.shift yn) (Hyp.conv (φ := θF θ &0 (Rew.shift yn) ⋏
      remS (Rew.shift x) (βmod (Rew.shift m) &0) (Rew.shift yn)) (by simp [βmod]) ?_)
    have eβ : Hyp 𝗣𝗔 _ “!!(βmod (Rew.shift m) (Rew.shift n)) = !!(βmod (Rew.shift m) &0)” :=
      up1 (fun _ a => PA_βmod_congr _ (PA_eq_symm_syn a)) e
    refine Hyp.andI ?_ ?_
    · have h1 := Hyp.conv (ψ := θF θ (Rew.shift n) (Rew.shift yn)) (by simp) (s2 hyθ)
      exact hyp_leib2 (fun _ h => PAm_subset_PA h) _ _ (up1 (fun _ a => PA_eq_symm_syn a) e) h1
    · have h2 := Hyp.conv (ψ := “!!(Rew.shift x) = !!(Rew.shift k2) * !!(βmod (Rew.shift m) (Rew.shift n)) + !!(Rew.shift yn)”)
        (by simp [βmod]) (s2 hx2)
      have h3 := Hyp.conv (ψ := “!!(Rew.shift yn) < !!(βmod (Rew.shift m) (Rew.shift n))”) (by simp [βmod]) (s2 hyl)
      exact up2 (fun _ a b => PA_rem_of_modeq a b)
        (up2 (fun _ a b => PA_eq_trans_syn a (PA_add_congr_syn (PA_mul_congr_syn (PA_eq_refl_syn _) b) (PA_eq_refl_syn _))) h2 eβ)
        (up2 (fun _ a b => PA_lt_congr_syn (PA_eq_refl_syn _) a b) eβ h3)
  · refine Hyp.intro_use (fun l' => ?_)
    have s2 : ∀ {ψ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) := fun h => Hyp.wkAs' (sh h) l'
    have hRs := Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift (Rew.shift n))” 🡒 ∃¹ (θF θ #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift (Rew.shift z))) (βmod (Rew.bShift (Rew.bShift (Rew.shift m))) #1) #0))) (by simp) (s2 hR)
    have hR0 := Hyp.conv (ψ := “&0 < !!(Rew.shift n)” 🡒 ∃¹ (θF θ &0 #0 ⋏
      remS (Rew.bShift (Rew.shift z)) (βmod (Rew.bShift (Rew.shift m)) &0) #0)) (by simp [βmod]) (Hyp.allE hRs &0)
    have hDs := Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift (Rew.shift n))” 🡒
      dvdS (βmod (Rew.bShift (Rew.shift m)) #0) (Rew.bShift (Rew.shift P)))) (by simp) (s2 hD)
    have hD0 := Hyp.conv (ψ := “&0 < !!(Rew.shift n)” 🡒 dvdF (βmod (Rew.shift m) &0) (Rew.shift P))
      (by simp [βmod]) (Hyp.allE hDs &0)
    have dv := hD0.mp l'
    have hx1' := Hyp.conv (ψ := “!!(Rew.shift x) = !!(Rew.shift k) * !!(Rew.shift P) + !!(Rew.shift z)”) (by simp) (s2 hx1)
    refine Hyp.exK (hR0.mp l') (fun {Δ} s hy => ?_)
    have hy' := Hyp.conv (ψ := θF θ &1 &0 ⋏ remS (Rew.shift (Rew.shift z)) (βmod (Rew.shift (Rew.shift m)) &1) &0)
      (by simp [βmod]) hy
    refine Hyp.conv (φ := ∃¹ (θF θ &1 #0 ⋏
      remS (Rew.bShift (Rew.shift (Rew.shift x))) (βmod (Rew.bShift (Rew.shift (Rew.shift m))) &1) #0)) (by simp [βmod]) ?_
    refine Hyp.exI &0 (Hyp.conv (φ := θF θ &1 &0 ⋏ remS (Rew.shift (Rew.shift x)) (βmod (Rew.shift (Rew.shift m)) &1) &0)
      (by simp [βmod]) (Hyp.andI hy'.andL ?_))
    have dv2 := Hyp.conv (ψ := dvdF (βmod (Rew.shift (Rew.shift m)) &1) (Rew.shift (Rew.shift P))) (by simp [βmod]) (s dv)
    have hx2' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift x)) = !!(Rew.shift (Rew.shift k)) * !!(Rew.shift (Rew.shift P)) +
      !!(Rew.shift (Rew.shift z))”) (by simp) (s hx1')
    exact up3 (fun _ a b c => PA_rem_transfer a b c) hx2' dv2 hy'.andR

/-- the inductive step on concrete witnesses: `x ≡ z (mod P)`, `x ≡ yₙ (mod βₙ)`, `yₙ ≤ m`, `θ(n,yₙ)`
turn the invariant at `n` into the invariant at `n+1` with product `P·βₙ` and code `x`. -/
theorem PA_beta_step_core (θ : Semisentence ℒₒᵣ 2) {N m n P z x k k2 yn : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 (Rew.bShift m)))))
    (hI : Hyp 𝗣𝗔 G (ivS θ N m n P z))
    (e1 : Hyp 𝗣𝗔 G “!!x = !!k * !!P + !!z”) (e2 : Hyp 𝗣𝗔 G “!!x = !!k2 * !!(βmod m n) + !!yn”)
    (hyl : Hyp 𝗣𝗔 G (le yn m)) (hyθ : Hyp 𝗣𝗔 G (θF θ n yn)) :
    Hyp 𝗣𝗔 G (ivS θ N m ‘!!n + 1’ ‘!!P * !!(βmod m n)’ x) := by
  have hI' : Hyp 𝗣𝗔 G (“0 < !!P” ⋏ ((∀¹ (“#0 < !!(Rew.bShift n)” 🡒 dvdS (βmod (Rew.bShift m) #0) (Rew.bShift P))) ⋏
    ((∀¹ (leS (Rew.bShift n) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒 coprS (Rew.bShift P) (βmod (Rew.bShift m) #0)))) ⋏
    (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (θF θ #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0)))))) := hI
  have hyl' : Hyp 𝗣𝗔 G “!!yn < !!(βmod m n)” := Hyp.conv (by simp [βmod]) (up1 (fun _ a => PA_lt_βmod_syn n a) hyl)
  have hpos : Hyp 𝗣𝗔 G “0 < !!P * !!(βmod m n)” :=
    up1 (fun _ a => Hyp.conv (by simp [βmod]) (PA_lt_congr_syn (PA_eq_refl_syn _) (PA_mul_comm_syn _ _)
      (PA_pos_mul_succ_syn (m := P) ‘(!!n + 1) * !!m’ a))) hI'.andL
  exact Hyp.andI hpos (Hyp.andI (PA_step_dvd hI'.andR.andL) (Hyp.andI (PA_step_copr hM hI'.andL hI'.andR.andR.andL)
    (PA_step_rem θ e1 e2 hyl' hyθ hI'.andR.andL hI'.andR.andR.andR)))

local notation:max "⇡" t:max => Rew.shift t

/-- the inductive step, with all witnesses existentially eliminated. -/
theorem PA_beta_step (θ : Semisentence ℒₒᵣ 2) {N m n : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 (Rew.bShift m)))))
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (θF θ #1 #0 ⋏ leS #0 (Rew.bShift (Rew.bShift m))))))
    (hn : Hyp 𝗣𝗔 G “!!n < !!N”)
    (hI : Hyp 𝗣𝗔 G (∃¹ ∃¹ ivS θ (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m)) (Rew.bShift (Rew.bShift n)) #1 #0)) :
    Hyp 𝗣𝗔 G (∃¹ ∃¹ ivS θ (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m))
      (Rew.bShift (Rew.bShift ‘!!n + 1’)) #1 #0) := by
  -- the new element `yₙ`
  have hθn := Hyp.conv (ψ := “!!n < !!N” 🡒 ∃¹ (θF θ (Rew.bShift n) #0 ⋏ leS #0 (Rew.bShift m))) (by simp) (Hyp.allE hθ n)
  refine Hyp.exK (hθn.mp hn) (fun {Δ1} s1 hy => ?_)
  have hy' := Hyp.conv (ψ := θF θ (⇡n) &0 ⋏ le &0 (⇡m)) (by simp [leS]) hy
  -- `P ⊥ βₙ`
  have hI1 := s1 hI
  refine Hyp.exK (Hyp.conv (ψ := ∃¹ ∃¹ ivS θ (Rew.bShift (Rew.bShift (⇡N))) (Rew.bShift (Rew.bShift (⇡m)))
    (Rew.bShift (Rew.bShift (⇡n))) #1 #0) (by simp) hI1) (fun {Δ2} s2 hP => ?_)
  have hP' := Hyp.conv (ψ := ∃¹ ivS θ (Rew.bShift (⇡⇡N)) (Rew.bShift (⇡⇡m)) (Rew.bShift (⇡⇡n)) &0 #0) (by simp) hP
  refine Hyp.exK hP' (fun {Δ3} s3 hz => ?_)
  have hz' := Hyp.conv (ψ := ivS θ (⇡⇡⇡N) (⇡⇡⇡m) (⇡⇡⇡n) &1 &0) (by simp) hz
  have hz'' : Hyp 𝗣𝗔 Δ3 (“0 < &1” ⋏ (_ ⋏ ((∀¹ (leS (Rew.bShift (⇡⇡⇡n)) #0 🡒 (“#0 < !!(Rew.bShift (⇡⇡⇡N))” 🡒
      coprS (Rew.bShift &1) (βmod (Rew.bShift (⇡⇡⇡m)) #0)))) ⋏ _))) := hz'
  have hn3 := Hyp.conv (ψ := “!!(⇡⇡⇡n) < !!(⇡⇡⇡N)”) (by simp) (s3 (s2 (s1 hn)))
  have cop := ((Hyp.conv (ψ := le (⇡⇡⇡n) (⇡⇡⇡n) 🡒 (“!!(⇡⇡⇡n) < !!(⇡⇡⇡N)” 🡒 coprF &1 (βmod (⇡⇡⇡m) (⇡⇡⇡n))))
    (by simp [leS, βmod]) (Hyp.allE hz''.andR.andR.andL (⇡⇡⇡n))).mp (Hyp.orIL (up (PA_eq_refl_syn _)))).mp hn3
  have crt := PA_crt_step_syn (B := &1) (M := βmod (⇡⇡⇡m) (⇡⇡⇡n)) &0 &2 hz''.andL (up (PA_βmod_pos_syn _ _)) cop
  refine Hyp.exK crt (fun {Δ4} s4 hx => ?_)
  have hx' := Hyp.conv (ψ := modeqS &0 &2 &1 ⋏ modeqS &0 (βmod (⇡⇡⇡⇡m) (⇡⇡⇡⇡n)) &3) (by simp [βmod]) hx
  refine Hyp.exK (Hyp.conv (ψ := ∃¹ “!!(Rew.bShift &0) = #0 * !!(Rew.bShift &2) + !!(Rew.bShift &1)”) (by simp [modeqS]) hx'.andL)
    (fun {Δ5} s5 hk => ?_)
  have hk' := Hyp.conv (ψ := “&1 = &0 * &3 + &2”) (by simp) hk
  refine Hyp.exK (Hyp.conv (ψ := ∃¹ “!!(Rew.bShift &1) = #0 * !!(Rew.bShift (βmod (⇡⇡⇡⇡⇡m) (⇡⇡⇡⇡⇡n))) + !!(Rew.bShift &4)”)
    (by simp [modeqS, βmod]) (s5 hx'.andR)) (fun {Δ6} s6 hk2 => ?_)
  have e2 := Hyp.conv (ψ := “&2 = &0 * !!(βmod (⇡⇡⇡⇡⇡⇡m) (⇡⇡⇡⇡⇡⇡n)) + &5”) (by simp [βmod]) hk2
  have e1 := Hyp.conv (ψ := “&2 = &1 * &4 + &3”) (by simp) (s6 hk')
  have core := PA_beta_step_core θ (N := ⇡⇡⇡⇡⇡⇡N) (m := ⇡⇡⇡⇡⇡⇡m) (n := ⇡⇡⇡⇡⇡⇡n) (P := &4) (z := &3) (x := &2) (k := &1)
    (k2 := &0) (yn := &5) (Hyp.conv (by simp) (s6 (s5 (s4 (s3 (s2 (s1 hM))))))) (Hyp.conv (by simp) (s6 (s5 (s4 hz'))))
    e1 e2 (Hyp.conv (by simp [le]) (s6 (s5 (s4 (s3 (s2 hy'.andR)))))) (Hyp.conv (by simp) (s6 (s5 (s4 (s3 (s2 hy'.andL))))))
  refine Hyp.conv (φ := ∃¹ ∃¹ ivS θ (Rew.bShift (Rew.bShift (⇡⇡⇡⇡⇡⇡N))) (Rew.bShift (Rew.bShift (⇡⇡⇡⇡⇡⇡m)))
      (Rew.bShift (Rew.bShift ‘!!(⇡⇡⇡⇡⇡⇡n) + 1’)) #1 #0) (by simp) ?_
  refine Hyp.exI ‘&4 * !!(βmod (⇡⇡⇡⇡⇡⇡m) (⇡⇡⇡⇡⇡⇡n))’ (Hyp.exI &2 (Hyp.conv (by simp) core))

/-- base case: `P = 1`, `z = 0` at `n = 0`. -/
theorem PA_beta_base (θ : Semisentence ℒₒᵣ 2) (N m : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 G (ivS θ N m ‘0’ ‘1’ ‘0’) := by
  refine Hyp.andI (up PA_zero_lt_one_syn) (Hyp.andI ?_ (Hyp.andI ?_ ?_))
  · refine Hyp.allI (Hyp.conv (φ := “&0 < 0” 🡒 dvdF (βmod (Rew.shift m) &0) ‘1’) (by simp [βmod]) ?_)
    exact Hyp.impI (Hyp.intro_use (fun l => Hyp.absurd l (up (PA_not_lt_zero_syn _))))
  · refine Hyp.allI (Hyp.conv (φ := le ‘0’ &0 🡒 (“&0 < !!(Rew.shift N)” 🡒 coprF ‘1’ (βmod (Rew.shift m) &0)))
      (by simp [βmod, leS]) ?_)
    refine Hyp.impI (Hyp.impI (Hyp.allI ?_))
    refine Hyp.conv (φ := dvdF &0 ‘1’ 🡒 (dvdF &0 (βmod (Rew.shift (Rew.shift m)) &1) 🡒 “&0 = 1”)) (by simp [βmod]) ?_
    exact Hyp.impI (Hyp.intro_use (fun d => Hyp.impI (Hyp.wkAs' (up1 (fun _ a => PA_dvd_one_syn a) d)
      (Hyp.hyp (Finset.mem_insert_self _ _)))))
  · refine Hyp.allI (Hyp.conv (φ := “&0 < 0” 🡒 ∃¹ (θF θ &0 #0 ⋏ remS ‘0’ (βmod (Rew.bShift (Rew.shift m)) &0) #0))
      (by simp [βmod]) ?_)
    exact Hyp.impI (Hyp.intro_use (fun l => Hyp.absurd l (up (PA_not_lt_zero_syn _))))

end Step

@[simp] lemma subst1_bShift0 (u : Semiterm ℒₒᵣ ℕ 1) (t : SyntacticTerm ℒₒᵣ) :
    (Rew.subst ![u]) (Rew.bShift t) = Rew.bShift t := by
  have : (Rew.subst ![u]).comp Rew.bShift = (Rew.bShift : Rew ℒₒᵣ ℕ 0 ℕ 1) := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  simpa [Rew.comp_app] using congrArg (fun ω => ω t) this

/-- the induction formula `n ≤ N → ∃ P z, inv(n, P, z)`. -/
def indF (θ : Semisentence ℒₒᵣ 2) (N m : SyntacticTerm ℒₒᵣ) : Semiformula ℒₒᵣ ℕ 1 :=
  leS #0 (Rew.bShift N) 🡒 ∃¹ ∃¹ ivS θ (Rew.bShift (Rew.bShift (Rew.bShift N))) (Rew.bShift (Rew.bShift (Rew.bShift m))) #2 #1 #0

section Ind
variable {G : Finset (Proposition ℒₒᵣ)}

theorem PA_beta_ind (θ : Semisentence ℒₒᵣ 2) {N m : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 (Rew.bShift m)))))
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (θF θ #1 #0 ⋏ leS #0 (Rew.bShift (Rew.bShift m)))))) :
    Hyp 𝗣𝗔 G (∀¹ indF θ N m) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := le ‘0’ N 🡒 ∃¹ ∃¹ ivS θ (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m)) ‘0’ #1 #0)
      (by simp [indF, leS]) ?_
    refine Hyp.impI (Hyp.exI ‘1’ (Hyp.exI ‘0’ (Hyp.conv (by simp) (PA_beta_base θ N m))))
  · refine Hyp.allI ?_
    refine Hyp.conv (φ := (le &0 (Rew.shift N) 🡒 ∃¹ ∃¹ ivS θ (Rew.bShift (Rew.bShift (Rew.shift N)))
        (Rew.bShift (Rew.bShift (Rew.shift m))) (Rew.bShift (Rew.bShift &0)) #1 #0) 🡒
      (le ‘&0 + 1’ (Rew.shift N) 🡒 ∃¹ ∃¹ ivS θ (Rew.bShift (Rew.bShift (Rew.shift N)))
        (Rew.bShift (Rew.bShift (Rew.shift m))) (Rew.bShift (Rew.bShift ‘&0 + 1’)) #1 #0)) (by simp [indF, leS]) ?_
    refine Hyp.impI (Hyp.intro_use (fun hI => Hyp.impI (Hyp.intro_use (fun hle => ?_))))
    have sh : ∀ {ψ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) := fun h => Hyp.wkAs' (Hyp.wkAs' (Hyp.shift h) hI) hle
    have hn : Hyp 𝗣𝗔 _ “&0 < !!(Rew.shift N)” := up1 (fun _ a => PA_lt_of_succ_le_syn a) hle
    have hI' := (Hyp.wkAs' hI hle).mp (Hyp.orIR hn)
    exact PA_beta_step θ (Hyp.conv (by simp) (sh hM)) (Hyp.conv (by simp) (sh hθ)) hn hI'

end Ind

/-- level-generic form of `seqCodeF`. -/
def seqS (θ : Semisentence ℒₒᵣ 2) {k : ℕ} (N m z : Semiterm ℒₒᵣ ℕ k) : Semiformula ℒₒᵣ ℕ k :=
  ∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (θF θ #1 #0 ⋏ remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0))

@[simp] lemma rew_seqS (θ : Semisentence ℒₒᵣ 2) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (N m z : Semiterm ℒₒᵣ ℕ k) :
    ω ▹ seqS θ N m z = seqS θ (ω N) (ω m) (ω z) := by simp [seqS]

@[simp] lemma rewAux_seqS (θ : Semisentence ℒₒᵣ 2) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (N m z : Semiterm ℒₒᵣ ℕ k) :
    Semiformula.rewAux ω (seqS θ N m z) = seqS θ (ω N) (ω m) (ω z) := rew_seqS θ ω N m z

/-- at the top level `seqS` is exactly the `seqCodeF` applied to the embedded `θ`. -/
theorem seqS_eq_seqCodeF (θ : Semisentence ℒₒᵣ 2) (N m z : SyntacticTerm ℒₒᵣ) :
    seqS θ N m z = seqCodeF (Rewriting.emb θ) N m z := rfl

section Exist
variable {H : Finset (Proposition ℒₒᵣ)}

theorem PA_le_bound_syn {y b L : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (le y b)) (hL : Hyp PAm H “0 < !!L”) :
    Hyp PAm H (le y ‘!!L * (!!b + 1)’) := by
  have l1 : Hyp PAm H (le ‘1 * (!!b + 1)’ ‘!!L * (!!b + 1)’) := PA_mul_le_mul_syn _ (PA_one_le_syn hL)
  have l2 : Hyp PAm H “!!b < !!L * (!!b + 1)” :=
    PA_lt_of_lt_of_le_syn (PA_lt_add_pos_syn PA_zero_lt_one_syn) (PA_le_congr_syn (PA_one_mul_syn _) (PA_eq_refl_syn _) l1)
  exact Hyp.orIR (PA_lt_of_le_of_lt_syn h l2)

end Exist

section Exist2
variable {G : Finset (Proposition ℒₒᵣ)}

/-- **β-code existence** (𝗣𝗔, LK2): if for every `i < N` some `y ≤ b` satisfies `θ(i,y)`, then there are
`m, z` such that for every `i < N` some `y` with `θ(i,y)` is the remainder of `z` modulo `(i+1)·m+1`.
(`m = L·(b+1)` with `L` a common multiple of `1..N`.) -/
theorem PA_beta_code_exists (θ : Semisentence ℒₒᵣ 2) {N b : SyntacticTerm ℒₒᵣ}
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (θF θ #1 #0 ⋏ leS #0 (Rew.bShift (Rew.bShift b)))))) :
    Hyp 𝗣𝗔 G (∃¹ ∃¹ seqS θ (Rew.bShift (Rew.bShift N)) #1 #0) := by
  have cm := Hyp.conv (ψ := ∃¹ (“0 < #0” ⋏ (∀¹ (“#0 < !!(Rew.bShift (Rew.bShift N)) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 #1)))))
    (by simp [cmφ]) (Hyp.allE (PA_common_multiple_syn (H := G)) N)
  refine Hyp.exK cm (fun {Δ1} s1 hL => ?_)
  have hL' := Hyp.conv (ψ := “0 < &0” ⋏ (∀¹ (“#0 < !!(Rew.bShift (Rew.shift N)) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 &0))))
    (by simp) hL
  -- `m = L·(b+1)`
  have hM : Hyp 𝗣𝗔 Δ1 (∀¹ (“#0 < !!(Rew.bShift (Rew.shift N)) + 1” 🡒
      (“#0 = 0” ⋎ dvdS #0 (Rew.bShift ‘&0 * (!!(Rew.shift b) + 1)’)))) := by
    refine Hyp.allI (Hyp.conv (φ := “&0 < !!(Rew.shift (Rew.shift N)) + 1” 🡒 (“&0 = 0” ⋎ dvdF &0 ‘&1 * (!!(Rew.shift (Rew.shift b)) + 1)’))
      (by simp) ?_)
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have h0 := Hyp.conv (ψ := “&0 < !!(Rew.shift (Rew.shift N)) + 1” 🡒 (“&0 = 0” ⋎ dvdF &0 &1)) (by simp)
      (Hyp.allE (Hyp.wkAs' (Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift (Rew.shift (Rew.shift N))) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 &1)))
        (by simp) (Hyp.shift hL'.andR)) l) &0)
    refine Hyp.orE (h0.mp l) (Hyp.orIL (Hyp.hyp (Finset.mem_insert_self _ _))) ?_
    exact Hyp.intro_use (fun d => Hyp.orIR (up1 (fun _ a => PA_dvd_congr_syn (PA_mul_comm_syn _ _) (PA_dvd_mul_left_syn _ a)) d))
  have hθm : Hyp 𝗣𝗔 Δ1 (∀¹ (“#0 < !!(Rew.bShift (Rew.shift N))” 🡒 ∃¹ (θF θ #1 #0 ⋏
      leS #0 (Rew.bShift (Rew.bShift ‘&0 * (!!(Rew.shift b) + 1)’))))) := by
    refine Hyp.allI (Hyp.conv (φ := “&0 < !!(Rew.shift (Rew.shift N))” 🡒 ∃¹ (θF θ &0 #0 ⋏
      leS #0 (Rew.bShift ‘&1 * (!!(Rew.shift (Rew.shift b)) + 1)’))) (by simp) ?_)
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have h0 := Hyp.conv (ψ := “&0 < !!(Rew.shift (Rew.shift N))” 🡒 ∃¹ (θF θ &0 #0 ⋏ leS #0 (Rew.bShift (Rew.shift (Rew.shift b)))))
      (by simp) (Hyp.allE (Hyp.wkAs' (Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift (Rew.shift (Rew.shift N)))” 🡒 ∃¹ (θF θ #1 #0 ⋏
        leS #0 (Rew.bShift (Rew.bShift (Rew.shift (Rew.shift b))))))) (by simp) (Hyp.shift (s1 hθ))) l) &0)
    have hL1 := Hyp.wkAs' (Hyp.conv (ψ := “0 < &1”) (by simp) (Hyp.shift hL'.andL)) l
    refine Hyp.exK (h0.mp l) (fun {Δ} s hy => ?_)
    have hy' := Hyp.conv (ψ := θF θ &1 &0 ⋏ le &0 (Rew.shift (Rew.shift (Rew.shift b)))) (by simp [leS]) hy
    have hL2 := Hyp.conv (ψ := “0 < &2”) (by simp) (s hL1)
    refine Hyp.conv (φ := ∃¹ (θF θ &1 #0 ⋏ leS #0 (Rew.bShift ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’))) (by simp) ?_
    refine Hyp.exI &0 (Hyp.conv (φ := θF θ &1 &0 ⋏ le &0 ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’) (by simp [leS]) ?_)
    exact Hyp.andI hy'.andL (up2 (fun _ a c => PA_le_bound_syn a c) hy'.andR hL2)
  have ind := PA_beta_ind θ hM hθm
  have ind0 := Hyp.conv (ψ := le (Rew.shift N) (Rew.shift N) 🡒 ∃¹ ∃¹ ivS θ (Rew.bShift (Rew.bShift (Rew.shift N)))
      (Rew.bShift (Rew.bShift ‘&0 * (!!(Rew.shift b) + 1)’)) (Rew.bShift (Rew.bShift (Rew.shift N))) #1 #0)
    (by simp [indF, leS]) (Hyp.allE ind (Rew.shift N))
  refine Hyp.exK (ind0.mp (Hyp.orIL (up (PA_eq_refl_syn _)))) (fun {Δ2} s2 hP => ?_)
  refine Hyp.exK (Hyp.conv (ψ := ∃¹ ivS θ (Rew.bShift (Rew.shift (Rew.shift N)))
      (Rew.bShift ‘&1 * (!!(Rew.shift (Rew.shift b)) + 1)’) (Rew.bShift (Rew.shift (Rew.shift N))) &0 #0) (by simp) hP)
    (fun {Δ3} s3 hz => ?_)
  have hz' : Hyp 𝗣𝗔 Δ3 (_ ⋏ (_ ⋏ (_ ⋏ seqS θ (Rew.shift (Rew.shift (Rew.shift N))) ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’ &0))) :=
    Hyp.conv (ψ := ivS θ (Rew.shift (Rew.shift (Rew.shift N))) ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’
      (Rew.shift (Rew.shift (Rew.shift N))) &1 &0) (by simp) hz
  refine Hyp.conv (φ := ∃¹ ∃¹ seqS θ (Rew.bShift (Rew.bShift (Rew.shift (Rew.shift (Rew.shift N))))) #1 #0) (by simp) ?_
  exact Hyp.exI ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’ (Hyp.exI &0 (Hyp.conv (by simp) hz'.andR.andR.andR))

end Exist2

end PCNPStep2.CU
