import Audit.PABeta

/-! # Euclid, Bézout, CRT inside 𝗣𝗔 — purely syntactic (LK2; no soundness, completeness, models). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.CU

@[simp] lemma free_bShift_bShift (t : SyntacticTerm ℒₒᵣ) :
    (Rew.free : Rew ℒₒᵣ ℕ 2 ℕ 1) (Rew.bShift (Rew.bShift t)) = Rew.bShift (Rew.shift t) := by
  have hc : ((Rew.free : Rew ℒₒᵣ ℕ 2 ℕ 1).comp Rew.bShift).comp (Rew.bShift : Rew ℒₒᵣ ℕ 0 ℕ 1) =
      (Rew.bShift : Rew ℒₒᵣ ℕ 0 ℕ 1).comp Rew.shift := by
    refine Rew.ext _ _ (fun i => i.elim0) (fun x => ?_)
    simp [Rew.comp_app]
  rw [← Rew.comp_app, ← Rew.comp_app, hc, Rew.comp_app]

@[simp] lemma subst0_bShift (t : SyntacticTerm ℒₒᵣ) :
    (Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ 2)]) (Rew.bShift t) = Rew.bShift (Rew.bShift t) := by
  have hc : (Rew.subst ![(#0 : Semiterm ℒₒᵣ ℕ 2)]).comp (Rew.bShift : Rew ℒₒᵣ ℕ 0 ℕ 1) =
      (Rew.bShift : Rew ℒₒᵣ ℕ 1 ℕ 2).comp Rew.bShift := by
    refine Rew.ext _ _ (fun i => i.elim0) (fun x => ?_)
    simp [Rew.comp_app]
  rw [← Rew.comp_app, hc, Rew.comp_app]

@[simp] lemma shift_bShift_comm' {n : ℕ} (t : Semiterm ℒₒᵣ ℕ n) :
    (Rew.shift : Rew ℒₒᵣ ℕ (n + 1) ℕ (n + 1)) (Rew.bShift t) = Rew.bShift (Rew.shift t) := by
  have hc : (Rew.shift : Rew ℒₒᵣ ℕ (n + 1) ℕ (n + 1)).comp Rew.bShift = Rew.bShift.comp Rew.shift := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · simp [Rew.comp_app]
    · simp [Rew.comp_app]
  rw [← Rew.comp_app Rew.shift Rew.bShift, hc, Rew.comp_app]

@[simp] lemma free_bShift3 (t : SyntacticTerm ℒₒᵣ) :
    (Rew.free : Rew ℒₒᵣ ℕ 3 ℕ 2) (Rew.bShift (Rew.bShift (Rew.bShift t))) = Rew.bShift (Rew.bShift (Rew.shift t)) := by
  have hc : (((Rew.free : Rew ℒₒᵣ ℕ 3 ℕ 2).comp Rew.bShift).comp (Rew.bShift : Rew ℒₒᵣ ℕ 1 ℕ 2)).comp
      (Rew.bShift : Rew ℒₒᵣ ℕ 0 ℕ 1) = ((Rew.bShift : Rew ℒₒᵣ ℕ 1 ℕ 2).comp Rew.bShift).comp Rew.shift := by
    refine Rew.ext _ _ (fun i => i.elim0) (fun x => ?_)
    simp [Rew.comp_app]
  rw [← Rew.comp_app, ← Rew.comp_app, ← Rew.comp_app, hc, Rew.comp_app, Rew.comp_app]

section Div
variable {G : Finset (Proposition ℒₒᵣ)}

/-- division with remainder for free terms, from `PA_divSent`. -/
theorem PA_div_ex {d : SyntacticTerm ℒₒᵣ} (hd : Hyp 𝗣𝗔 G “0 < !!d”) (s : SyntacticTerm ℒₒᵣ) :
    Hyp 𝗣𝗔 G (∃¹ ∃¹ (“!!(Rew.bShift (Rew.bShift s)) = #1 * !!(Rew.bShift (Rew.bShift d)) + #0” ⋏
      “#0 < !!(Rew.bShift (Rew.bShift d))”)) := by
  have h : Hyp 𝗣𝗔 G (divSent : Proposition ℒₒᵣ) := Hyp.ofThm (Thm.of_provable PA_divSent)
  simp only [divSent] at h
  simp at h
  have h1 := Hyp.allE h d
  simp at h1
  have h2 := Hyp.allE (h1.mp hd) s
  simp at h2
  exact h2

/-- `(q·d + r)·c = q·(d·c) + r·c`. -/
theorem PA_ident_qdrc (q d r c : SyntacticTerm ℒₒᵣ) {H : Finset (Proposition ℒₒᵣ)} :
    Hyp PAm H “(!!q * !!d + !!r) * !!c = !!q * (!!d * !!c) + !!r * !!c” :=
  PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_distr_syn _ _ _)
    (PA_add_congr_syn (PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_mul_assoc_syn _ _ _)) (PA_mul_comm_syn _ _)))

/-- minimality core: `s = q·d + r`, `r < d`, `A ∣ d·c`, `A ∣ s·c`, and no `0 < x < d` with `A ∣ x·c` ⊢ `d ∣ s`. -/
theorem PA_min_div_core {A c d s q r : SyntacticTerm ℒₒᵣ}
    (e : Hyp 𝗣𝗔 G “!!s = !!q * !!d + !!r”) (lr : Hyp 𝗣𝗔 G “!!r < !!d”)
    (hdA : Hyp 𝗣𝗔 G (dvdF A ‘!!d * !!c’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ dvdS (Rew.bShift A) ‘#0 * !!(Rew.bShift c)’))))
    (hsA : Hyp 𝗣𝗔 G (dvdF A ‘!!s * !!c’)) : Hyp 𝗣𝗔 G (dvdF d s) := by
  refine Hyp.orE (up (PA_zero_le_syn r)) ?_ ?_
  · refine Hyp.intro_use (fun hr => ?_)
    exact up2 (fun _ a b => PA_dvd_intro q (PA_eq_trans_syn a (PA_eq_trans_syn
      (PA_add_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn b)) (PA_add_zero_syn _)))) (e.wk (Finset.subset_insert _ _)) hr
  · refine Hyp.intro_use (fun hr => ?_)
    have hAq := up1 (fun _ a => PA_dvd_mul_left_syn q a) (hdA.wk (Finset.subset_insert “0 < !!r” _))
    have hAs' := up2 (fun _ a b => PA_dvd_congr_syn (PA_eq_trans_syn (PA_mul_congr_syn a (PA_eq_refl_syn c))
      (PA_ident_qdrc q d r c)) b) (e.wk (Finset.subset_insert “0 < !!r” _)) (hsA.wk (Finset.subset_insert “0 < !!r” _))
    have hrc := up2 (fun _ a b => PA_dvd_cancel_syn a b) hAq hAs'
    have hm := Hyp.conv (ψ := “!!r < !!d” 🡒 ∼(“0 < !!r” ⋏ dvdF A ‘!!r * !!c’)) (by simp)
      (Hyp.allE (hmin.wk (Finset.subset_insert “0 < !!r” _)) r)
    exact Hyp.absurd (Hyp.andI hr hrc) (hm.mp (lr.wk (Finset.subset_insert _ _)))

/-- the minimal `d` divides every `s` with `A ∣ s·c`. -/
theorem PA_min_div {A c d s : SyntacticTerm ℒₒᵣ} (hd : Hyp 𝗣𝗔 G “0 < !!d”)
    (hdA : Hyp 𝗣𝗔 G (dvdF A ‘!!d * !!c’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ dvdS (Rew.bShift A) ‘#0 * !!(Rew.bShift c)’))))
    (hsA : Hyp 𝗣𝗔 G (dvdF A ‘!!s * !!c’)) : Hyp 𝗣𝗔 G (dvdF d s) := by
  refine Hyp.exE (PA_div_ex hd s) ?_
  refine Hyp.intro_use (fun h1 => ?_)
  have h1' := Hyp.conv (ψ := ∃¹ (“!!(Rew.bShift (Rew.shift s)) = &0 * !!(Rew.bShift (Rew.shift d)) + #0” ⋏
      “#0 < !!(Rew.bShift (Rew.shift d))”)) (by simp) h1
  refine Hyp.exE h1' ?_
  refine Hyp.intro_use (fun hb => ?_)
  have hb' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift s)) = &1 * !!(Rew.shift (Rew.shift d)) + &0” ⋏
      “&0 < !!(Rew.shift (Rew.shift d))”) (by simp) hb
  have sub : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift (Rewriting.shift ψ)) :=
    fun h => hb.wkAs (Hyp.shift (Hyp.shift h)) (by intro y hy; simp at hy ⊢; tauto)
  have := PA_min_div_core (A := Rew.shift (Rew.shift A)) (c := Rew.shift (Rew.shift c))
    (d := Rew.shift (Rew.shift d)) (s := Rew.shift (Rew.shift s)) (q := &1) (r := &0)
    (Hyp.andL hb') (Hyp.andR hb') (Hyp.conv (by simp) (sub hdA)) (Hyp.conv (by simp) (sub hmin))
    (Hyp.conv (by simp) (sub hsA))
  exact Hyp.conv (by simp) this

end Div

/-- `gcd(A,B) = 1` in common-divisor form: `∀ x, x ∣ A → x ∣ B → x = 1`. -/
def coprS {n : ℕ} (A B : Semiterm ℒₒᵣ ℕ n) : Semiformula ℒₒᵣ ℕ n :=
  ∀¹ (dvdS (#0) (Rew.bShift A) 🡒 (dvdS (#0) (Rew.bShift B) 🡒 “#0 = 1”))

@[simp] lemma rew_coprS {n m : ℕ} (ω : Rew ℒₒᵣ ℕ n ℕ m) (A B : Semiterm ℒₒᵣ ℕ n) :
    ω ▹ coprS A B = coprS (ω A) (ω B) := by
  simp [coprS, Rew.q_comp_bShift_app]

abbrev coprF (A B : SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ := coprS A B

section Euclid
variable {G : Finset (Proposition ℒₒᵣ)}

theorem PA_copr_elim {A B x : SyntacticTerm ℒₒᵣ} (h : Hyp 𝗣𝗔 G (coprF A B)) (hA : Hyp 𝗣𝗔 G (dvdF x A))
    (hB : Hyp 𝗣𝗔 G (dvdF x B)) : Hyp 𝗣𝗔 G “!!x = 1” :=
  ((Hyp.conv (ψ := dvdF x A 🡒 (dvdF x B 🡒 “!!x = 1”)) (by simp [coprS]) (Hyp.allE h x)).mp hA).mp hB

/-- **Euclid's lemma** (𝗣𝗔, LK2): `0 < B`, `gcd(A,B) = 1`, `A ∣ B·c` ⊢ `A ∣ c`.
Proof: the least `d > 0` with `A ∣ d·c` (`PA_LNP_syn`) divides `A` and `B` (`PA_min_div`, by `PA_div_ex`
and `PA_dvd_cancel_syn`), hence `d = 1`. -/
theorem PA_euclid_syn {A B c : SyntacticTerm ℒₒᵣ} (hB : Hyp 𝗣𝗔 G “0 < !!B”)
    (hcop : Hyp 𝗣𝗔 G (coprF A B)) (hdiv : Hyp 𝗣𝗔 G (dvdF A ‘!!B * !!c’)) : Hyp 𝗣𝗔 G (dvdF A c) := by
  have hl := PA_LNP_syn (“0 < #0” ⋏ dvdS (Rew.bShift A) ‘#0 * !!(Rew.bShift c)’) B
    (Hyp.conv (by simp) (Hyp.andI hB hdiv))
  refine Hyp.exE hl ?_
  refine Hyp.intro_use (fun hb => ?_)
  have hb' := Hyp.conv (ψ := (“0 < &0” ⋏ dvdF (Rew.shift A) ‘&0 * !!(Rew.shift c)’) ⋏
      (∀¹ (“#0 < !!(Rew.bShift &0)” 🡒 ∼(“0 < #0” ⋏ dvdS (Rew.bShift (Rew.shift A)) ‘#0 * !!(Rew.bShift (Rew.shift c))’))))
    (by simp) hb
  have sub : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) :=
    fun h => hb.wkAs (Hyp.shift h) (by intro y hy; simp at hy ⊢; tauto)
  have hd := Hyp.andL (Hyp.andL hb')
  have hdA := Hyp.andR (Hyp.andL hb')
  have hmin := Hyp.andR hb'
  -- d ∣ A
  have h1 := PA_min_div (s := Rew.shift A) hd hdA hmin (up (PA_dvd_intro (Rew.shift c) (PA_mul_comm_syn _ _)))
  have h2 := PA_min_div (s := Rew.shift B) hd hdA hmin (Hyp.conv (by simp) (sub hdiv))
  have h3 := PA_copr_elim (Hyp.conv (by simp) (sub hcop)) h1 h2
  exact Hyp.conv (by simp) (up2 (fun _ a b => PA_dvd_congr_syn (PA_eq_trans_syn (PA_mul_congr_syn a (PA_eq_refl_syn _))
    (PA_one_mul_syn _)) b) h3 hdA)

/-- a divisor of a number coprime to `B` is coprime to `B`. -/
theorem PA_copr_of_dvd {A B x : SyntacticTerm ℒₒᵣ} (hAB : Hyp 𝗣𝗔 G (coprF A B)) (hx : Hyp 𝗣𝗔 G (dvdF x A)) :
    Hyp 𝗣𝗔 G (coprF x B) := by
  refine Hyp.allI ?_
  refine Hyp.conv (φ := dvdF &0 (Rew.shift x) 🡒 (dvdF &0 (Rew.shift B) 🡒 “&0 = 1”)) (by simp) ?_
  refine Hyp.impI (Hyp.intro_use (fun hyx0 => Hyp.impI ?_))
  refine Hyp.intro_use (fun hyB => ?_)
  have hyx := hyB.wkAs hyx0 (Finset.subset_insert _ _)
  have sub : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) :=
    fun h => hyB.wkAs (Hyp.shift h) (by intro y hy; simp at hy ⊢; tauto)
  exact PA_copr_elim (A := Rew.shift A) (Hyp.conv (by simp) (sub hAB))
    (up2 (fun _ a b => PA_dvd_trans_syn a b) hyx (Hyp.conv (by simp) (sub hx))) hyB

theorem PA_pos_of_dvd_syn {x A : SyntacticTerm ℒₒᵣ} {H : Finset (Proposition ℒₒᵣ)} (hA : Hyp PAm H “0 < !!A”)
    (hx : Hyp PAm H (dvdF x A)) : Hyp PAm H “0 < !!x” := by
  refine PA_dvd_elim hx (fun e sh => ?_)
  have hA' := Hyp.conv (ψ := “0 < !!(Rew.shift A)”) (by simp) (sh hA)
  refine Hyp.conv (φ := “0 < !!(Rew.shift x)”) (by simp) ?_
  refine Hyp.orE (PA_zero_le_syn (Rew.shift x)) ?_ (Hyp.hyp (Finset.mem_insert_self _ _))
  refine Hyp.intro_use (fun h0 => ?_)
  have eA : Hyp PAm _ “!!(Rew.shift A) = 0” := PA_eq_trans_syn (e.wk (Finset.subset_insert _ _))
    (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn h0)) (PA_mul_zero_syn _))
  exact Hyp.absurd (PA_lt_congr_syn (PA_eq_refl_syn _) eA (hA'.wk (Finset.subset_insert _ _))) (PA_lt_irrefl_syn _)

/-- **coprimality with a product** (𝗣𝗔): `0 < A`, `0 < B`, `gcd(A,B) = 1`, `gcd(A,C) = 1` ⊢ `gcd(A, B·C) = 1`. -/
theorem PA_copr_mul_syn {A B C : SyntacticTerm ℒₒᵣ} (hA : Hyp 𝗣𝗔 G “0 < !!A”) (hB : Hyp 𝗣𝗔 G “0 < !!B”)
    (hAB : Hyp 𝗣𝗔 G (coprF A B)) (hAC : Hyp 𝗣𝗔 G (coprF A C)) : Hyp 𝗣𝗔 G (coprF A ‘!!B * !!C’) := by
  refine Hyp.allI ?_
  refine Hyp.conv (φ := dvdF &0 (Rew.shift A) 🡒 (dvdF &0 ‘!!(Rew.shift B) * !!(Rew.shift C)’ 🡒 “&0 = 1”)) (by simp) ?_
  refine Hyp.impI (Hyp.intro_use (fun hxA0 => Hyp.impI ?_))
  refine Hyp.intro_use (fun hxBC => ?_)
  have hxA := hxBC.wkAs hxA0 (Finset.subset_insert _ _)
  have sub : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) :=
    fun h => hxBC.wkAs (Hyp.shift h) (by intro y hy; simp at hy ⊢; tauto)
  have hAB' := Hyp.conv (ψ := coprF (Rew.shift A) (Rew.shift B)) (by simp) (sub hAB)
  have hxC := PA_euclid_syn (Hyp.conv (by simp) (sub hB)) (PA_copr_of_dvd hAB' hxA) hxBC
  exact PA_copr_elim (Hyp.conv (by simp) (sub hAC)) hxA hxC

/-- β-moduli coprimality in `coprF` form (𝗣𝗔): `k ∣ m` ⊢ `gcd(P·m+1, (P+k)·m+1) = 1`. -/
theorem PA_moduli_copr_syn {m P k : SyntacticTerm ℒₒᵣ} (hk : Hyp 𝗣𝗔 G (dvdF k m)) :
    Hyp 𝗣𝗔 G (coprF ‘!!P * !!m + 1’ ‘(!!P + !!k) * !!m + 1’) := by
  refine Hyp.allI ?_
  refine Hyp.conv (φ := dvdF &0 ‘!!(Rew.shift P) * !!(Rew.shift m) + 1’ 🡒
    (dvdF &0 ‘(!!(Rew.shift P) + !!(Rew.shift k)) * !!(Rew.shift m) + 1’ 🡒 “&0 = 1”)) (by simp) ?_
  refine Hyp.impI (Hyp.intro_use (fun hA0 => Hyp.impI ?_))
  refine Hyp.intro_use (fun hBx => ?_)
  have hA := hBx.wkAs hA0 (Finset.subset_insert _ _)
  have hk' := Hyp.conv (ψ := dvdF (Rew.shift k) (Rew.shift m)) (by simp)
    (hBx.wkAs (Hyp.shift hk) (fun y hy => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)))
  exact up1 (fun _ a => PA_moduli_coprime_syn (Hyp.andL (Hyp.andL a)) (Hyp.andR (Hyp.andL a)) (Hyp.andR a))
    (Hyp.andI (Hyp.andI hk' hA) hBx)

end Euclid

section Alg
variable {H : Finset (Proposition ℒₒᵣ)}

/-- `(a+b)+(c+d) = (a+c)+(b+d)`. -/
theorem PA_add_shuffle_syn (a b c d : SyntacticTerm ℒₒᵣ) :
    Hyp PAm H “(!!a + !!b) + (!!c + !!d) = (!!a + !!c) + (!!b + !!d)” := by
  refine PA_eq_trans_syn (PA_add_assoc_syn _ _ _) ?_
  refine PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn a) (PA_eq_symm_syn (PA_add_assoc_syn _ _ _))) ?_
  refine PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn a) (PA_add_congr_syn (PA_add_comm_syn _ _) (PA_eq_refl_syn d))) ?_
  refine PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn a) (PA_add_assoc_syn _ _ _)) ?_
  exact PA_eq_symm_syn (PA_add_assoc_syn _ _ _)

/-- `K·(w+1) = K·w + K`. -/
theorem PA_mul_succ_syn (K w : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!K * (!!w + 1) = !!K * !!w + !!K” :=
  PA_eq_trans_syn (PA_distr_syn _ _ _) (PA_add_congr_syn (PA_eq_refl_syn _) (PA_mul_one_syn _))

/-- Bézout step identity for `s = B`: with `w+1 = B`, `B = q·d + r`, `P = q·(u·M)`:
`q·(u·M + d) + ((w·(q·u))·M + r) = (P + 1)·B`. -/
theorem PA_bez_identB {w q u M d r B : SyntacticTerm ℒₒᵣ} (eB : Hyp PAm H “!!w + 1 = !!B”)
    (eqB : Hyp PAm H “!!B = !!q * !!d + !!r”) :
    Hyp PAm H “!!q * (!!u * !!M + !!d) + ((!!w * (!!q * !!u)) * !!M + !!r) = (!!q * (!!u * !!M) + 1) * !!B” := by
  -- P := q*(u*M)
  have hY : Hyp PAm H “!!q * (!!u * !!M + !!d) = !!q * (!!u * !!M) + !!q * !!d” := PA_distr_syn _ _ _
  have hX : Hyp PAm H “(!!w * (!!q * !!u)) * !!M = !!w * (!!q * (!!u * !!M))” :=
    PA_eq_trans_syn (PA_mul_assoc_syn _ _ _) (PA_mul_congr_syn (PA_eq_refl_syn w) (PA_mul_assoc_syn _ _ _))
  refine PA_eq_trans_syn (PA_add_congr_syn hY (PA_add_congr_syn hX (PA_eq_refl_syn r))) ?_
  refine PA_eq_trans_syn (PA_add_shuffle_syn _ _ _ _) ?_
  refine PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn eqB)) ?_
  -- (P + wP) + B = (P+1)*B
  refine PA_eq_symm_syn ?_
  refine PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_distr_syn _ _ _) ?_)
  refine PA_add_congr_syn ?_ (PA_mul_one_syn _)
  refine PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_symm_syn eB) (PA_eq_refl_syn _)) ?_
  refine PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_mul_succ_syn _ _) ?_)
  exact PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_add_congr_syn (PA_eq_refl_syn _) (PA_mul_comm_syn _ _))

/-- Bézout step identity for `s = M`: with `w+1 = B`, `M = q·d + r`, `K = (q·u+1)·M`:
`q·(u·M + d) + ((w·(q·u+1))·M + r) = K·B`. -/
theorem PA_bez_identM {w q u M d r B : SyntacticTerm ℒₒᵣ} (eB : Hyp PAm H “!!w + 1 = !!B”)
    (eqM : Hyp PAm H “!!M = !!q * !!d + !!r”) :
    Hyp PAm H “!!q * (!!u * !!M + !!d) + ((!!w * (!!q * !!u + 1)) * !!M + !!r) = ((!!q * !!u + 1) * !!M) * !!B” := by
  have hY : Hyp PAm H “!!q * (!!u * !!M + !!d) = (!!q * !!u) * !!M + !!q * !!d” :=
    PA_eq_trans_syn (PA_distr_syn _ _ _) (PA_add_congr_syn (PA_eq_symm_syn (PA_mul_assoc_syn _ _ _)) (PA_eq_refl_syn _))
  have hX : Hyp PAm H “(!!w * (!!q * !!u + 1)) * !!M = !!w * ((!!q * !!u + 1) * !!M)” := PA_mul_assoc_syn _ _ _
  refine PA_eq_trans_syn (PA_add_congr_syn hY (PA_add_congr_syn hX (PA_eq_refl_syn r))) ?_
  refine PA_eq_trans_syn (PA_add_shuffle_syn _ _ _ _) ?_
  refine PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn eqM)) ?_
  -- ((qu)M + wK) + M = K*B
  refine PA_eq_trans_syn (PA_add_assoc_syn _ _ _) ?_
  refine PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) (PA_add_comm_syn _ _)) ?_
  refine PA_eq_trans_syn (PA_eq_symm_syn (PA_add_assoc_syn _ _ _)) ?_
  -- ((qu)M + M) + wK
  have hK : Hyp PAm H “(!!q * !!u) * !!M + !!M = (!!q * !!u + 1) * !!M” :=
    PA_eq_symm_syn (PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_mul_succ_syn _ _)
      (PA_add_congr_syn (PA_mul_comm_syn _ _) (PA_eq_refl_syn _))))
  refine PA_eq_trans_syn (PA_add_congr_syn hK (PA_eq_refl_syn _)) ?_
  refine PA_eq_symm_syn ?_
  refine PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn eB)) ?_
  refine PA_eq_trans_syn (PA_mul_succ_syn _ _) ?_
  exact PA_eq_trans_syn (PA_add_comm_syn _ _) (PA_add_congr_syn (PA_eq_refl_syn _) (PA_mul_comm_syn _ _))

/-- CRT identity: with `m'+1 = M`, `u·M + 1 = v·B`, `T = c + a·m'`:
`(v·T)·B + a = (a + u·T)·M + c`. -/
theorem PA_crt_ident {a c u v M B m' : SyntacticTerm ℒₒᵣ} (eM : Hyp PAm H “!!m' + 1 = !!M”)
    (ev : Hyp PAm H “!!u * !!M + 1 = !!v * !!B”) :
    Hyp PAm H “(!!v * (!!c + !!a * !!m')) * !!B + !!a = (!!a + !!u * (!!c + !!a * !!m')) * !!M + !!c” := by
  -- (vT)B = (vB)T = (uM+1)T = (uM)T + T
  have h1 : Hyp PAm H “(!!v * (!!c + !!a * !!m')) * !!B = (!!u * !!M) * (!!c + !!a * !!m') + (!!c + !!a * !!m')” := by
    refine PA_eq_trans_syn (PA_mul_assoc_syn _ _ _) ?_
    refine PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn v) (PA_mul_comm_syn _ _)) ?_
    refine PA_eq_trans_syn (PA_eq_symm_syn (PA_mul_assoc_syn _ _ _)) ?_
    refine PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_symm_syn ev) (PA_eq_refl_syn _)) ?_
    refine PA_eq_trans_syn (PA_mul_comm_syn _ _) ?_
    exact PA_eq_trans_syn (PA_mul_succ_syn _ _) (PA_add_congr_syn (PA_mul_comm_syn _ _) (PA_eq_refl_syn _))
  refine PA_eq_trans_syn (PA_add_congr_syn h1 (PA_eq_refl_syn a)) ?_
  -- (uM)T + (c + a m') + a = (a + uT) M + c
  have h2 : Hyp PAm H “(!!a + !!u * (!!c + !!a * !!m')) * !!M = !!a * !!M + (!!u * !!M) * (!!c + !!a * !!m')” := by
    refine PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_distr_syn _ _ _) ?_)
    refine PA_add_congr_syn (PA_mul_comm_syn _ _) ?_
    refine PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_mul_assoc_syn _ _ _) ?_)
    exact PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn u) (PA_mul_comm_syn _ _)) (PA_eq_symm_syn (PA_mul_assoc_syn _ _ _))
  have h3 : Hyp PAm H “!!a * !!M = !!a * !!m' + !!a” :=
    PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn a) (PA_eq_symm_syn eM)) (PA_mul_succ_syn _ _)
  refine PA_eq_symm_syn (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_trans_syn h2 (PA_add_congr_syn h3 (PA_eq_refl_syn _)))
    (PA_eq_refl_syn c)) ?_)
  -- ((a m' + a) + X) + c = (X + (c + a m')) + a
  refine PA_eq_trans_syn (PA_add_assoc_syn _ _ _) (PA_eq_trans_syn (PA_add_comm_syn _ _) ?_)
  refine PA_eq_trans_syn (PA_add_assoc_syn _ _ _) ?_
  refine PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn (PA_add_assoc_syn _ _ _))) ?_
  exact PA_eq_symm_syn (PA_add_assoc_syn _ _ _)

/-- `0 < B ⊢ ∃ w, w + 1 = B`. -/
theorem PA_pred_ex_syn {B : SyntacticTerm ℒₒᵣ} (hB : Hyp PAm H “0 < !!B”) :
    Hyp PAm H (∃¹ “#0 + 1 = !!(Rew.bShift B)”) := by
  refine Hyp.orE (PA_one_le_syn hB) ?_ ?_
  · refine Hyp.intro_use (fun e => Hyp.exI ‘0’ (Hyp.conv (φ := “0 + 1 = !!B”) (by simp) ?_))
    exact PA_eq_trans_syn (PA_zero_add_syn ‘1’) e
  · refine Hyp.intro_use (fun l => Hyp.exE (PA_add_eq_of_lt_syn l) ?_)
    refine Hyp.intro_use (fun hz => ?_)
    have hz' := Hyp.andR (Hyp.conv (ψ := “&0 < !!(Rew.shift B) + 1” ⋏ “1 + &0 = !!(Rew.shift B)”) (by simp) hz)
    refine Hyp.conv (φ := ∃¹ “#0 + 1 = !!(Rew.bShift (Rew.shift B))”) (by simp) (Hyp.exI &0 (Hyp.conv (φ := “&0 + 1 = !!(Rew.shift B)”) (by simp) ?_))
    exact PA_eq_trans_syn (PA_add_comm_syn _ _) hz'

end Alg

section Bez
variable {G : Finset (Proposition ℒₒᵣ)}

/-- `∃ u, B ∣ u·M + d` at depth 1 (`d = #0`). -/
abbrev bezBody (B M : SyntacticTerm ℒₒᵣ) : Semiformula ℒₒᵣ ℕ 1 :=
  ∃¹ dvdS (Rew.bShift (Rew.bShift B)) ‘#0 * !!(Rew.bShift (Rew.bShift M)) + #1’

theorem PA_bez_core {B M d u s q r u' K : SyntacticTerm ℒₒᵣ}
    (e : Hyp 𝗣𝗔 G “!!s = !!q * !!d + !!r”) (lr : Hyp 𝗣𝗔 G “!!r < !!d”)
    (hdu : Hyp 𝗣𝗔 G (dvdF B ‘!!u * !!M + !!d’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ bezBody B M))))
    (hid : Hyp 𝗣𝗔 G “!!q * (!!u * !!M + !!d) + (!!u' * !!M + !!r) = !!K * !!B”) : Hyp 𝗣𝗔 G (dvdF d s) := by
  refine Hyp.orE (up (PA_zero_le_syn r)) ?_ ?_
  · refine Hyp.intro_use (fun hr => ?_)
    exact up2 (fun _ a b => PA_dvd_intro q (PA_eq_trans_syn a (PA_eq_trans_syn
      (PA_add_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn b)) (PA_add_zero_syn _)))) (e.wk (Finset.subset_insert _ _)) hr
  · refine Hyp.intro_use (fun hr => ?_)
    have hY := up1 (fun _ a => PA_dvd_mul_left_syn q a) (hdu.wk (Finset.subset_insert “0 < !!r” _))
    have hYX := up1 (fun _ a => PA_dvd_intro K a) (hid.wk (Finset.subset_insert “0 < !!r” _))
    have hX := up2 (fun _ a b => PA_dvd_cancel_syn a b) hY hYX
    have hm := Hyp.conv (ψ := “!!r < !!d” 🡒 ∼(“0 < !!r” ⋏ (∃¹ dvdS (Rew.bShift B) ‘#0 * !!(Rew.bShift M) + !!(Rew.bShift r)’)))
      (by simp) (Hyp.allE (hmin.wk (Finset.subset_insert “0 < !!r” _)) r)
    exact Hyp.absurd (Hyp.andI hr (Hyp.exI u' (Hyp.conv (by simp) hX))) (hm.mp (lr.wk (Finset.subset_insert _ _)))

theorem PA_bez_divB {B M d u w : SyntacticTerm ℒₒᵣ} (hd : Hyp 𝗣𝗔 G “0 < !!d”) (eB : Hyp 𝗣𝗔 G “!!w + 1 = !!B”)
    (hdu : Hyp 𝗣𝗔 G (dvdF B ‘!!u * !!M + !!d’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ bezBody B M)))) : Hyp 𝗣𝗔 G (dvdF d B) := by
  refine Hyp.exE (PA_div_ex hd B) ?_
  refine Hyp.intro_use (fun h1 => ?_)
  have h1' := Hyp.conv (ψ := ∃¹ (“!!(Rew.bShift (Rew.shift B)) = &0 * !!(Rew.bShift (Rew.shift d)) + #0” ⋏
      “#0 < !!(Rew.bShift (Rew.shift d))”)) (by simp) h1
  refine Hyp.exE h1' ?_
  refine Hyp.intro_use (fun hb => ?_)
  have hb' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift B)) = &1 * !!(Rew.shift (Rew.shift d)) + &0” ⋏
      “&0 < !!(Rew.shift (Rew.shift d))”) (by simp) hb
  have sub : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift (Rewriting.shift ψ)) :=
    fun h => hb.wkAs (Hyp.shift (Hyp.shift h)) (by intro y hy; simp at hy ⊢; tauto)
  have eB'' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift w)) + 1 = !!(Rew.shift (Rew.shift B))”) (by simp) (sub eB)
  have := PA_bez_core (B := Rew.shift (Rew.shift B)) (M := Rew.shift (Rew.shift M))
    (d := Rew.shift (Rew.shift d)) (u := Rew.shift (Rew.shift u)) (s := Rew.shift (Rew.shift B)) (q := &1) (r := &0)
    (u' := ‘!!(Rew.shift (Rew.shift w)) * (&1 * !!(Rew.shift (Rew.shift u)))’) (K := ‘&1 * (!!(Rew.shift (Rew.shift u)) * !!(Rew.shift (Rew.shift M))) + 1’)
    (Hyp.andL hb') (Hyp.andR hb') (Hyp.conv (by simp) (sub hdu)) (Hyp.conv (by simp) (sub hmin))
    (up2 (fun _ a b => PA_bez_identB a b) eB'' (Hyp.andL hb'))
  exact Hyp.conv (by simp) this

theorem PA_bez_divM {B M d u w : SyntacticTerm ℒₒᵣ} (hd : Hyp 𝗣𝗔 G “0 < !!d”) (eB : Hyp 𝗣𝗔 G “!!w + 1 = !!B”)
    (hdu : Hyp 𝗣𝗔 G (dvdF B ‘!!u * !!M + !!d’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ bezBody B M)))) : Hyp 𝗣𝗔 G (dvdF d M) := by
  refine Hyp.exE (PA_div_ex hd M) ?_
  refine Hyp.intro_use (fun h1 => ?_)
  have h1' := Hyp.conv (ψ := ∃¹ (“!!(Rew.bShift (Rew.shift M)) = &0 * !!(Rew.bShift (Rew.shift d)) + #0” ⋏
      “#0 < !!(Rew.bShift (Rew.shift d))”)) (by simp) h1
  refine Hyp.exE h1' ?_
  refine Hyp.intro_use (fun hb => ?_)
  have hb' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift M)) = &1 * !!(Rew.shift (Rew.shift d)) + &0” ⋏
      “&0 < !!(Rew.shift (Rew.shift d))”) (by simp) hb
  have sub : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift (Rewriting.shift ψ)) :=
    fun h => hb.wkAs (Hyp.shift (Hyp.shift h)) (by intro y hy; simp at hy ⊢; tauto)
  have eB'' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift w)) + 1 = !!(Rew.shift (Rew.shift B))”) (by simp) (sub eB)
  have := PA_bez_core (B := Rew.shift (Rew.shift B)) (M := Rew.shift (Rew.shift M))
    (d := Rew.shift (Rew.shift d)) (u := Rew.shift (Rew.shift u)) (s := Rew.shift (Rew.shift M)) (q := &1) (r := &0)
    (u' := ‘!!(Rew.shift (Rew.shift w)) * (&1 * !!(Rew.shift (Rew.shift u)) + 1)’) (K := ‘(&1 * !!(Rew.shift (Rew.shift u)) + 1) * !!(Rew.shift (Rew.shift M))’)
    (Hyp.andL hb') (Hyp.andR hb') (Hyp.conv (by simp) (sub hdu)) (Hyp.conv (by simp) (sub hmin))
    (up2 (fun _ a b => PA_bez_identM a b) eB'' (Hyp.andL hb'))
  exact Hyp.conv (by simp) this

/-- **Bézout, one-sided** (𝗣𝗔, LK2): `0 < B`, `0 < M`, `gcd(B,M) = 1` ⊢ `∃ u, B ∣ u·M + 1`.
Least `d > 0` with `∃u, B ∣ u·M + d` (`PA_LNP_syn`) divides `B` and `M` (`PA_bez_divB`, `PA_bez_divM`), so `d = 1`. -/
theorem PA_bezout_syn {B M : SyntacticTerm ℒₒᵣ} (hB : Hyp 𝗣𝗔 G “0 < !!B”) (hM : Hyp 𝗣𝗔 G “0 < !!M”)
    (hcop : Hyp 𝗣𝗔 G (coprF B M)) : Hyp 𝗣𝗔 G (∃¹ dvdS (Rew.bShift B) ‘#0 * !!(Rew.bShift M) + 1’) := by
  refine Hyp.exE (up1 (fun _ a => PA_pred_ex_syn a) hB) ?_
  refine Hyp.intro_use (fun hw0 => ?_)
  have hw := Hyp.conv (ψ := “&0 + 1 = !!(Rew.shift B)”) (by simp) hw0
  have s1 : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) :=
    fun h => hw0.wkAs (Hyp.shift h) (Finset.subset_insert _ _)
  have hB1 := Hyp.conv (ψ := “0 < !!(Rew.shift B)”) (by simp) (s1 hB)
  have hb0 : Hyp 𝗣𝗔 _ (dvdF (Rew.shift B) ‘0 * !!(Rew.shift M) + !!(Rew.shift B)’) :=
    hw0.wkAs (H := ∅) (up (PA_dvd_intro ‘1’ (PA_eq_trans_syn (PA_add_congr_syn (PA_zero_mul_syn _) (PA_eq_refl_syn _))
        (PA_eq_trans_syn (PA_zero_add_syn _) (PA_eq_symm_syn (PA_one_mul_syn _)))))) (Finset.empty_subset _)
  have hex : Hyp 𝗣𝗔 _ (∃¹ dvdS (Rew.bShift (Rew.shift B)) ‘#0 * !!(Rew.bShift (Rew.shift M)) + !!(Rew.bShift (Rew.shift B))’) :=
    Hyp.exI ‘0’ (Hyp.conv (by simp) hb0)
  have hl := PA_LNP_syn (“0 < #0” ⋏ bezBody (Rew.shift B) (Rew.shift M)) (Rew.shift B)
    (Hyp.conv (by simp) (Hyp.andI hB1 hex))
  refine Hyp.exE hl ?_
  refine Hyp.intro_use (fun hb => ?_)
  have hb' := Hyp.conv (ψ := (“0 < &0” ⋏ (∃¹ dvdS (Rew.bShift (Rew.shift (Rew.shift B))) ‘#0 * !!(Rew.bShift (Rew.shift (Rew.shift M))) + &0’)) ⋏
      (∀¹ (“#0 < !!(Rew.bShift &0)” 🡒 ∼(“0 < #0” ⋏ bezBody (Rew.shift (Rew.shift B)) (Rew.shift (Rew.shift M))))))
    (by simp) hb
  have s2 : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 _ ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) :=
    fun h => hb.wkAs (Hyp.shift h) (Finset.subset_insert _ _)
  refine Hyp.exE (Hyp.andR (Hyp.andL hb')) ?_
  refine Hyp.intro_use (fun hu0 => ?_)
  have hdu := Hyp.conv (ψ := dvdF (Rew.shift (Rew.shift (Rew.shift B))) ‘&0 * !!(Rew.shift (Rew.shift (Rew.shift M))) + &1’)
    (by simp) hu0
  have s3 : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 _ ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) :=
    fun h => hu0.wkAs (Hyp.shift h) (Finset.subset_insert _ _)
  have hd := Hyp.conv (ψ := “0 < &1”) (by simp) (s3 (Hyp.andL (Hyp.andL hb')))
  have hmin := Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift &1)” 🡒 ∼(“0 < #0” ⋏ bezBody (Rew.shift (Rew.shift (Rew.shift B)))
    (Rew.shift (Rew.shift (Rew.shift M)))))) (by simp) (s3 (Hyp.andR hb'))
  have eB := Hyp.conv (ψ := “&2 + 1 = !!(Rew.shift (Rew.shift (Rew.shift B)))”) (by simp) (s3 (s2 hw))
  have h1 := PA_bez_divB hd eB hdu hmin
  have h2 := PA_bez_divM hd eB hdu hmin
  have h3 := PA_copr_elim (Hyp.conv (by simp) (s3 (s2 (s1 hcop)))) h1 h2
  refine Hyp.conv (φ := ∃¹ dvdS (Rew.bShift (Rew.shift (Rew.shift (Rew.shift B)))) ‘#0 * !!(Rew.bShift (Rew.shift (Rew.shift (Rew.shift M)))) + 1’)
    (by simp) (Hyp.exI &0 (Hyp.conv (φ := dvdF (Rew.shift (Rew.shift (Rew.shift B))) ‘&0 * !!(Rew.shift (Rew.shift (Rew.shift M))) + 1’) (by simp) ?_))
  exact up2 (fun _ a b => PA_dvd_congr_syn (PA_add_congr_syn (PA_eq_refl_syn _) a) b) h3 hdu

end Bez

/-- `x ≡ a (mod B)` in the form `∃ k, x = k·B + a` (any depth). -/
def modeqS {n : ℕ} (x B a : Semiterm ℒₒᵣ ℕ n) : Semiformula ℒₒᵣ ℕ n :=
  ∃¹ “!!(Rew.bShift x) = #0 * !!(Rew.bShift B) + !!(Rew.bShift a)”

@[simp] lemma rew_modeqS {n m : ℕ} (ω : Rew ℒₒᵣ ℕ n ℕ m) (x B a : Semiterm ℒₒᵣ ℕ n) :
    ω ▹ modeqS x B a = modeqS (ω x) (ω B) (ω a) := by
  simp [modeqS, Rew.q_comp_bShift_app]

/-- the CRT conclusion `∃ x, x ≡ a (mod B) ∧ x ≡ c (mod M)`. -/
abbrev crtF (B a M c : SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ :=
  ∃¹ (modeqS (#0) (Rew.bShift B) (Rew.bShift a) ⋏ modeqS (#0) (Rew.bShift M) (Rew.bShift c))

section CRT
variable {G : Finset (Proposition ℒₒᵣ)}

theorem PA_modeq_intro {x B a : SyntacticTerm ℒₒᵣ} (k : SyntacticTerm ℒₒᵣ) (e : Hyp 𝗣𝗔 G “!!x = !!k * !!B + !!a”) :
    Hyp 𝗣𝗔 G (modeqS x B a) := Hyp.exI k (Hyp.conv (by simp [modeqS]) e)

/-- **one-step CRT existence** (𝗣𝗔, LK2): `0 < B`, `0 < M`, `gcd(B,M) = 1` ⊢ `∃x, x ≡ a (mod B) ∧ x ≡ c (mod M)`.
With `u·M + 1 = v·B` (`PA_bezout_syn`), `m'+1 = M`, `T = c + a·m'`: `x = (v·T)·B + a = (a + u·T)·M + c`. -/
theorem PA_crt_step_syn {B M : SyntacticTerm ℒₒᵣ} (a c : SyntacticTerm ℒₒᵣ) (hB : Hyp 𝗣𝗔 G “0 < !!B”)
    (hM : Hyp 𝗣𝗔 G “0 < !!M”) (hcop : Hyp 𝗣𝗔 G (coprF B M)) : Hyp 𝗣𝗔 G (crtF B a M c) := by
  refine Hyp.exE (up1 (fun _ a => PA_pred_ex_syn a) hM) ?_
  refine Hyp.intro_use (fun hm0 => ?_)
  have s1 : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) :=
    fun h => hm0.wkAs (Hyp.shift h) (Finset.subset_insert _ _)
  refine Hyp.exE (PA_bezout_syn (B := Rew.shift B) (M := Rew.shift M) (Hyp.conv (by simp) (s1 hB)) (Hyp.conv (by simp) (s1 hM)) (Hyp.conv (by simp) (s1 hcop))) ?_
  refine Hyp.intro_use (fun hu0 => ?_)
  have s2 : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 _ ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) :=
    fun h => hu0.wkAs (Hyp.shift h) (Finset.subset_insert _ _)
  have hu := Hyp.conv (ψ := dvdS (Rew.shift (Rew.shift B)) ‘&0 * !!(Rew.shift (Rew.shift M)) + 1’) (by simp) hu0
  refine Hyp.exE (φ := “!!(Rew.bShift ‘&0 * !!(Rew.shift (Rew.shift M)) + 1’) = #0 * !!(Rew.bShift (Rew.shift (Rew.shift B)))”) hu ?_
  refine Hyp.intro_use (fun hv0 => ?_)
  have s3 : ∀ {ψ : Proposition ℒₒᵣ}, Hyp 𝗣𝗔 _ ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) :=
    fun h => hv0.wkAs (Hyp.shift h) (Finset.subset_insert _ _)
  have ev := Hyp.conv (ψ := “&1 * !!(Rew.shift (Rew.shift (Rew.shift M))) + 1 = &0 * !!(Rew.shift (Rew.shift (Rew.shift B)))”)
    (by simp) hv0
  have eM := Hyp.conv (ψ := “&2 + 1 = !!(Rew.shift (Rew.shift (Rew.shift M)))”) (by simp) (s3 (s2 hm0))
  have hid := up2 (fun _ x y => PA_crt_ident (a := Rew.shift (Rew.shift (Rew.shift a))) (c := Rew.shift (Rew.shift (Rew.shift c))) x y) eM ev
  refine Hyp.conv (φ := crtF (Rew.shift (Rew.shift (Rew.shift B))) (Rew.shift (Rew.shift (Rew.shift a)))
    (Rew.shift (Rew.shift (Rew.shift M))) (Rew.shift (Rew.shift (Rew.shift c)))) (by simp) ?_
  refine Hyp.exI ‘(&0 * (!!(Rew.shift (Rew.shift (Rew.shift c))) + !!(Rew.shift (Rew.shift (Rew.shift a))) * &2)) * !!(Rew.shift (Rew.shift (Rew.shift B))) + !!(Rew.shift (Rew.shift (Rew.shift a)))’ (Hyp.conv (φ := modeqS ‘(&0 * (!!(Rew.shift (Rew.shift (Rew.shift c))) + !!(Rew.shift (Rew.shift (Rew.shift a))) * &2)) * !!(Rew.shift (Rew.shift (Rew.shift B))) + !!(Rew.shift (Rew.shift (Rew.shift a)))’ (Rew.shift (Rew.shift (Rew.shift B))) (Rew.shift (Rew.shift (Rew.shift a))) ⋏ modeqS ‘(&0 * (!!(Rew.shift (Rew.shift (Rew.shift c))) + !!(Rew.shift (Rew.shift (Rew.shift a))) * &2)) * !!(Rew.shift (Rew.shift (Rew.shift B))) + !!(Rew.shift (Rew.shift (Rew.shift a)))’ (Rew.shift (Rew.shift (Rew.shift M))) (Rew.shift (Rew.shift (Rew.shift c)))) (by simp) (Hyp.andI ?_ ?_))
  · exact PA_modeq_intro _ (up (PA_eq_refl_syn _))
  · exact PA_modeq_intro _ hid

end CRT

section Seq
variable {H : Finset (Proposition ℒₒᵣ)}

/-- transfer along a divisor: `x = k·P + z`, `P = j·D` ⊢ `x = (k·j)·D + z`. -/
theorem PA_modeq_dvd_eq {x k P z j D : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!x = !!k * !!P + !!z”)
    (e2 : Hyp PAm H “!!P = !!j * !!D”) : Hyp PAm H “!!x = (!!k * !!j) * !!D + !!z” :=
  PA_eq_trans_syn e1 (PA_add_congr_syn (PA_eq_trans_syn (PA_mul_congr_syn (PA_eq_refl_syn k) e2)
    (PA_eq_symm_syn (PA_mul_assoc_syn _ _ _))) (PA_eq_refl_syn z))

/-- composition: `x = k·D + z`, `z = j·D + y` ⊢ `x = (k+j)·D + y`. -/
theorem PA_modeq_trans_eq {x k D z j y : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!x = !!k * !!D + !!z”)
    (e2 : Hyp PAm H “!!z = !!j * !!D + !!y”) : Hyp PAm H “!!x = (!!k + !!j) * !!D + !!y” := by
  refine PA_eq_trans_syn e1 (PA_eq_trans_syn (PA_add_congr_syn (PA_eq_refl_syn _) e2) ?_)
  refine PA_eq_trans_syn (PA_eq_symm_syn (PA_add_assoc_syn _ _ _)) (PA_add_congr_syn ?_ (PA_eq_refl_syn y))
  exact PA_eq_symm_syn (PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_distr_syn _ _ _)
    (PA_add_congr_syn (PA_mul_comm_syn _ _) (PA_mul_comm_syn _ _))))

end Seq

/-! ### (d) how a finite sequence is expressed inside PA (definitions only; (e) not yet proved)
A sequence of length `n` is given by a formula `θ(i, y)` (`θ : Semiformula ℒₒᵣ ℕ 2`, `#0 = i`, `#1 = y`),
functional and total below `n`. Its β-code w.r.t. `m` is a `z` with `rem(z, (i+1)·m + 1) = y_i` for `i < n`;
`m` must satisfy `k ∣ m` for `1 ≤ k ≤ n` (from `PA_common_multiple_syn`) and `y_i < (i+1)·m + 1`
(a bound `y_i ≤ m`). -/

/-- `y = z mod B` : `∃ k, z = k·B + y ∧ y < B` (any depth). -/
def remS {n : ℕ} (z B y : Semiterm ℒₒᵣ ℕ n) : Semiformula ℒₒᵣ ℕ n :=
  ∃¹ (“!!(Rew.bShift z) = #0 * !!(Rew.bShift B) + !!(Rew.bShift y)” ⋏ “!!(Rew.bShift y) < !!(Rew.bShift B)”)

/-- the β-modulus `(i+1)·m + 1`. -/
def βmod {n : ℕ} (m i : Semiterm ℒₒᵣ ℕ n) : Semiterm ℒₒᵣ ℕ n := ‘(!!i + 1) * !!m + 1’

/-- `z` β-codes the `θ`-sequence of length `N` w.r.t. `m`: `∀ i < N, ∃ y, θ(i,y) ∧ rem(z, (i+1)m+1) = y`. -/
def seqCodeF (θ : Semiformula ℒₒᵣ ℕ 2) (N m z : SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ :=
  ∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ ((Rew.subst ![#1, #0] ▹ θ) ⋏
    remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0))

end PCNPStep2.CU
