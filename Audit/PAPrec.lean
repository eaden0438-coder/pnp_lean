import Audit.PAPair

/-! # evaluation of `cDivS` / `cModS` / generic `cUnpair` / `cBeta` inside PA, and totality via LNP. -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)

namespace PCNPStep2.CU
open PCNPStep2.Pin

section EvA
variable {H : Finset (Proposition ℒₒᵣ)} {k : ℕ}

/-- **cUnpair, generic input code, first case** (`Z = b·b + a`, `a < b`). -/
theorem ev_cUnpair_lt {c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {Z a b : SyntacticTerm ℒₒᵣ}
    (hc : Hyp PAm H (EvF c Z v)) (eZ : Hyp PAm H “!!Z = !!b * !!b + !!a”) (h : Hyp PAm H “!!a < !!b”) :
    Hyp PAm H (EvF (cUnpair1 c) a v) ∧ Hyp PAm H (EvF (cUnpair2 c) b v) := by
  have h1 : Hyp PAm H (le ‘!!b * !!b’ Z) := PA_le_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn eZ) (PA_le_add_syn _ _)
  have h2 : Hyp PAm H “!!Z < (!!b + 1) * (!!b + 1)” :=
    PA_lt_congr_syn (PA_eq_symm_syn eZ) (PA_eq_symm_syn (PA_sq_succ_syn b))
      (PA_lt_of_lt_of_le_syn (PA_add_lt_add_left_syn _ h) (PA_le_add_syn _ _))
  have sq := ev_cSqrt hc h1 h2
  have sb := ev_cSub (D := a) hc (ev_cMul sq sq (PA_eq_refl_syn _)) (PA_eq_trans_syn eZ (PA_add_comm_syn _ _))
  have tl := ev_cLt_t sb sq h
  exact ⟨ev_cIfz_p tl PA_zero_lt_one_syn sq sb,
    ev_cIfz_p (yb := ‘0’) tl PA_zero_lt_one_syn (ev_cSub_zero sb sq (Hyp.orIR h)) sq⟩

/-- **cUnpair, generic input code, second case** (`Z = a·a + a + b`, `¬ a < b`). -/
theorem ev_cUnpair_ge {c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {Z a b : SyntacticTerm ℒₒᵣ}
    (hc : Hyp PAm H (EvF c Z v)) (eZ : Hyp PAm H “!!Z = (!!a * !!a + !!a) + !!b”) (h : Hyp PAm H (∼“!!a < !!b”)) :
    Hyp PAm H (EvF (cUnpair1 c) a v) ∧ Hyp PAm H (EvF (cUnpair2 c) b v) := by
  have hba := PA_le_of_not_lt_syn h
  have h1 : Hyp PAm H (le ‘!!a * !!a’ Z) :=
    PA_le_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn eZ) (PA_le_trans_syn (PA_le_add_syn _ _) (PA_le_add_syn _ _))
  have h2 : Hyp PAm H “!!Z < (!!a + 1) * (!!a + 1)” :=
    PA_lt_congr_syn (PA_eq_symm_syn eZ) (PA_eq_symm_syn (PA_sq_succ_syn a))
      (PA_add_lt_add_left_syn _ (PA_lt_of_le_of_lt_syn hba (PA_lt_add_pos_syn PA_zero_lt_one_syn)))
  have e : Hyp PAm H “!!Z = (!!a + !!b) + !!a * !!a” :=
    PA_eq_trans_syn eZ (PA_eq_trans_syn (PA_add_assoc_syn _ _ _) (PA_add_comm_syn _ _))
  have sq := ev_cSqrt hc h1 h2
  have sb := ev_cSub (D := ‘!!a + !!b’) hc (ev_cMul sq sq (PA_eq_refl_syn _)) e
  have nl : Hyp PAm H (∼“!!a + !!b < !!a”) :=
    Hyp.notI (Hyp.intro_use (fun l => PA_lt_irrefl_eq (PA_eq_refl_syn _) (PA_lt_of_lt_of_le_syn l (PA_le_add_syn _ _))))
  have tl := ev_cLt_f sb sq nl
  exact ⟨ev_cIfz_z tl sq sb, ev_cIfz_z tl (ev_cSub sb sq (PA_add_comm_syn _ _)) sq⟩

/-- `A / (D+1) = q` when `q·(D+1) ≤ A < (q+1)·(D+1)`. -/
theorem ev_cDivS {a d : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A D q : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (EvF a A v)) (hd : Hyp PAm H (EvF d D v))
    (h1 : Hyp PAm H (le ‘!!q * (!!D + 1)’ A)) (h2 : Hyp PAm H “!!A < (!!q + 1) * (!!D + 1)”) :
    Hyp PAm H (EvF (cDivS a d) q v) := by
  refine ev_rfind _ ?_ ?_
  · have p0 := (by simpa using ev_proj (q :> v) 0 : Hyp PAm H (EvF (Code.proj 0) q (q :> v)))
    have q1 := ev_cAdd (y := ‘!!q + 1’) p0 (ev_one (q :> v)) (PA_eq_refl_syn _)
    have dd := ev_cAdd (y := ‘!!D + 1’) (ev_lift (z := q) hd) (ev_one (q :> v)) (PA_eq_refl_syn _)
    exact ev_cEq_f (ev_cLt_t (ev_lift ha) (ev_cMul q1 dd (PA_eq_refl_syn _)) h2) (ev_zero _) PA_ne_one_zero
  · refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have ha' := Hyp.wkAs' (ev_shift ha) l
    have hd' := Hyp.wkAs' (ev_shift hd) l
    have h1' := Hyp.wkAs' (Hyp.conv (ψ := le ‘!!(Rew.shift q) * (!!(Rew.shift D) + 1)’ (Rew.shift A)) (by simp [le])
      (Hyp.shift h1)) l
    have p0 := (by simpa using ev_proj (H := insert “&0 < !!(Rew.shift q)” (H.image Rewriting.shift)) (&0 :> fun i => Rew.shift (v i)) 0 :
      Hyp PAm (insert “&0 < !!(Rew.shift q)” (H.image Rewriting.shift)) (EvF (Code.proj 0) &0 (&0 :> fun i => Rew.shift (v i))))
    have q1 := ev_cAdd (y := ‘&0 + 1’) p0 (ev_one _) (PA_eq_refl_syn _)
    have dd := ev_cAdd (y := ‘!!(Rew.shift D) + 1’) (ev_lift (z := &0) hd') (ev_one _) (PA_eq_refl_syn _)
    have lz : Hyp PAm _ (le ‘&0 + 1’ (Rew.shift q)) := PA_succ_le_syn l
    have m1 := PA_mul_le_mul_syn ‘!!(Rew.shift D) + 1’ lz
    have hle := PA_le_trans_syn m1 h1'
    have nl : Hyp PAm _ (∼“!!(Rew.shift A) < (&0 + 1) * (!!(Rew.shift D) + 1)”) :=
      Hyp.notI (Hyp.intro_use (fun l' => PA_lt_irrefl_eq (PA_eq_refl_syn _) (PA_lt_of_lt_of_le_syn l' (Hyp.wkAs' hle l'))))
    exact ev_cEq_t (ev_cLt_f (ev_lift ha') (ev_cMul q1 dd (PA_eq_refl_syn _)) nl) (ev_zero _) (PA_eq_refl_syn _)

/-- `A mod (D+1) = r` from `A = q·(D+1) + r`, `r < D+1`. -/
theorem ev_cModS {a d : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A D q r : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (EvF a A v)) (hd : Hyp PAm H (EvF d D v))
    (e : Hyp PAm H “!!A = !!q * (!!D + 1) + !!r”) (lr : Hyp PAm H “!!r < !!D + 1”) :
    Hyp PAm H (EvF (cModS a d) r v) := by
  have h1 : Hyp PAm H (le ‘!!q * (!!D + 1)’ A) := PA_le_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn e) (PA_le_add_syn _ _)
  have h2 : Hyp PAm H “!!A < (!!q + 1) * (!!D + 1)” :=
    PA_lt_congr_syn (PA_eq_symm_syn e) (PA_eq_symm_syn (PA_succ_mul_syn q ‘!!D + 1’)) (PA_add_lt_add_left_syn _ lr)
  have hq := ev_cDivS ha hd h1 h2
  have hm := ev_cMul (y := ‘!!q * (!!D + 1)’) hq (ev_cAdd hd (ev_one v) (PA_eq_refl_syn _)) (PA_eq_refl_syn _)
  exact ev_cSub ha hm (PA_eq_trans_syn e (PA_add_comm_syn _ _))

/-- **cBeta** (𝗣𝗔⁻): if `z` unpairs to `(U1, U2)` and `U1 = q·((I+1)·U2 + 1) + r` with `r < (I+1)·U2 + 1`,
then `cBeta z i = r` — the β-remainder `rem(U1, βmod U2 I)`. -/
theorem ev_cBeta {z i : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {U1 U2 I q r : SyntacticTerm ℒₒᵣ}
    (hz1 : Hyp PAm H (EvF (cUnpair1 z) U1 v)) (hz2 : Hyp PAm H (EvF (cUnpair2 z) U2 v)) (hi : Hyp PAm H (EvF i I v))
    (e : Hyp PAm H “!!U1 = !!q * ((!!I + 1) * !!U2 + 1) + !!r”) (lr : Hyp PAm H “!!r < (!!I + 1) * !!U2 + 1”) :
    Hyp PAm H (EvF (cBeta z i) r v) :=
  ev_cModS (D := ‘(!!I + 1) * !!U2’) hz1 (ev_cMul (ev_cAdd hi (ev_one v) (PA_eq_refl_syn _)) hz2 (PA_eq_refl_syn _)) e lr

/-- **cBeta from `remS`** (𝗣𝗔⁻): `rem(U1, βmod U2 I) = r` gives `cBeta z i = r`. -/
theorem ev_cBeta_rem {z i : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {U1 U2 I r : SyntacticTerm ℒₒᵣ}
    (hz1 : Hyp PAm H (EvF (cUnpair1 z) U1 v)) (hz2 : Hyp PAm H (EvF (cUnpair2 z) U2 v)) (hi : Hyp PAm H (EvF i I v))
    (hr : Hyp PAm H (remS U1 (βmod U2 I) r)) : Hyp PAm H (EvF (cBeta z i) r v) := by
  refine Hyp.exK (φ := “!!(Rew.bShift U1) = #0 * !!(Rew.bShift (βmod U2 I)) + !!(Rew.bShift r)” ⋏
      “!!(Rew.bShift r) < !!(Rew.bShift (βmod U2 I))”) (Hyp.conv (by simp [remS]) hr) (fun {H'} s hq => ?_)
  have hq' := Hyp.conv (ψ := “!!(Rew.shift U1) = &0 * ((!!(Rew.shift I) + 1) * !!(Rew.shift U2) + 1) + !!(Rew.shift r)” ⋏
    “!!(Rew.shift r) < (!!(Rew.shift I) + 1) * !!(Rew.shift U2) + 1”) (by simp [βmod]) hq
  rw [shift_EvF]
  exact ev_cBeta (Hyp.conv (shift_EvF _ _ _) (s hz1)) (Hyp.conv (shift_EvF _ _ _) (s hz2))
    (Hyp.conv (shift_EvF _ _ _) (s hi)) hq'.andL hq'.andR

end EvA

/-! ### existential graph formulas and totality -/

section Tot
variable {k : ℕ}

/-- `code c (#0; free inputs)` with the output bound. -/
def evS (c : Code k) : Semiformula ℒₒᵣ (Fin k) 1 :=
  Rew.bind ![] ((#0 : Semiterm ℒₒᵣ (Fin k) 1) :> fun i => &i) ▹ codeAux c

/-- `code c (#0; v)`. -/
def evB (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) : Semiformula ℒₒᵣ ℕ 1 := (Rew.bind ![] v).q ▹ evS c

lemma evB_subst (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) (t : SyntacticTerm ℒₒᵣ) :
    ((evB c v)/[t] : Proposition ℒₒᵣ) = EvF c t v := by
  unfold evB evS EvF; rw [subst_q_bind, app_bind_bind]
  have e : (fun y => (Rew.bind ![t] v) (((#0 : Semiterm ℒₒᵣ (Fin k) 1) :> fun i => &i) y)) = (t :> v) := by
    funext y; cases y using Fin.cases <;> simp
  rw [e]

lemma evB_free (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    Rewriting.free (evB c v) = EvF c &0 (fun i => Rew.shift (v i)) := by
  unfold evB evS EvF; rw [free_q_bind, app_bind_bind]
  have e : (fun y => (Rew.bind (&0 :> fun i => Rew.shift ((![] : Fin 0 → SyntacticTerm ℒₒᵣ) i)) fun x => Rew.shift (v x))
      (((#0 : Semiterm ℒₒᵣ (Fin k) 1) :> fun i => &i) y)) = (&0 :> fun i => Rew.shift (v i)) := by
    funext y; cases y using Fin.cases <;> simp
  rw [e]

lemma evB_shift (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (∃¹ evB c v : Proposition ℒₒᵣ) = ∃¹ evB c (fun i => Rew.shift (v i)) := by
  unfold evB evS Rewriting.shift
  rw [Rewriting.app_exs]
  congr 1
  have hc : (Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0).q.comp (Rew.bind ![] v).q = (Rew.bind ![] (fun i => Rew.shift (v i))).q := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases <;> simp [Rew.comp_app, Rew.q_bvar_succ]
    · simp [Rew.comp_app]
  rw [← TransitiveRewriting.comp_app, hc]

/-- **PA-totality** of a code, uniformly in contexts and input terms. -/
def TotP (c : Code k) : Prop :=
  ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin k → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ evB c v)

theorem totP_of {c : Code k} (h : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin k → SyntacticTerm ℒₒᵣ),
    ∃ y : SyntacticTerm ℒₒᵣ, Nonempty (Hyp 𝗣𝗔 H (EvF c y v))) : TotP c := fun H v => by
  obtain ⟨y, ⟨hy⟩⟩ := h H v
  exact Hyp.exI y (by rw [evB_subst]; exact hy)

lemma rew_bind0 {X Y : Type*} {n m : ℕ} (ω : Rew ℒₒᵣ X n ℕ m) (g : Y → Semiterm ℒₒᵣ X n)
    (φ : Semiformula ℒₒᵣ Y 0) : ω ▹ (Rew.bind ![] g ▹ φ) = Rew.bind ![] (fun y => ω (g y)) ▹ φ := by
  rw [← TransitiveRewriting.comp_app]
  have hc : ω.comp (Rew.bind ![] g) = Rew.bind ![] (fun y => ω (g y)) := by
    refine Rew.ext _ _ (fun i => i.elim0) (fun y => ?_)
    simp [Rew.comp_app]
  rw [hc]

theorem evT_comp {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} (c : Code n) (d : Fin n → Code k)
    {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ} (u : Fin n → SyntacticTerm ℒₒᵣ)
    (hd : ∀ i, Hyp T H (EvF (d i) (u i) v)) (hc : Hyp T H (EvF c y u)) : Hyp T H (EvF (Code.comp c d) y v) := by
  unfold EvF; simp only [codeAux]
  refine hyp_exsClosure_intro _ _ u ?_
  simp only [LogicalConnective.HomClass.map_and, Matrix.hom_conj₂, comp_A, comp_B]
  refine Hyp.andI (by simpa [EvF] using hc) (Hyp.conjI _ (fun i => by simpa [EvF] using hd i))

theorem evT_rfind {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} (c : Code (k + 1))
    {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ}
    (h0 : Hyp T H (EvF c ‘0’ (y :> v)))
    (hall : Hyp T (H.image Rewriting.shift) (“&0 < !!(Rew.shift y)” 🡒
      ∃¹ (∼“#0 = 0” ⋏ evB c (&0 :> fun i => Rew.shift (v i))))) :
    Hyp T H (EvF (Code.rfind c) y v) := by
  unfold EvF; simp only [codeAux, LogicalConnective.HomClass.map_and]
  refine Hyp.andI ?_ ?_
  · rw [rfind_A]; simpa [EvF, zt] using h0
  · simp only [Rewriting.smul_ball, ball, Rewriting.app_all]
    refine Hyp.allI ?_
    rw [free_q_bind]
    simp only [LogicalConnective.HomClass.map_imply, Rewriting.app_exs]
    refine Hyp.conv ?_ hall
    simp only [evB, evS, LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg, rew_bind0]
    congr 1
    · simp
    · congr 2
      · simp
      · congr 3; funext y
        cases y using Fin.cases with
        | zero => simp
        | succ y => cases y using Fin.cases <;> simp [Rew.q_bvar_succ]

/-- `rfind` elimination: the returned value is a zero. -/
theorem ev_rfind_zero {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {c : Code (k + 1)} {y : SyntacticTerm ℒₒᵣ}
    {v : Fin k → SyntacticTerm ℒₒᵣ} (h : Hyp T H (EvF (Code.rfind c) y v)) : Hyp T H (EvF c ‘0’ (y :> v)) := by
  unfold EvF at h; simp only [codeAux, LogicalConnective.HomClass.map_and] at h
  have h1 := h.andL
  rw [rfind_A] at h1
  simpa [EvF, zt] using h1

theorem exEv {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {c : Code k} {y : SyntacticTerm ℒₒᵣ}
    {v : Fin k → SyntacticTerm ℒₒᵣ} (h : Hyp T H (EvF c y v)) : Hyp T H (∃¹ evB c v) :=
  Hyp.exI y (by rw [evB_subst]; exact h)

/-- continuation-style use of totality: a fresh output `&0`. -/
theorem totK {c : Code k} (hc : TotP c) {H : Finset (Proposition ℒₒᵣ)} {v : Fin k → SyntacticTerm ℒₒᵣ}
    {χ : Proposition ℒₒᵣ}
    (kont : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp 𝗣𝗔 H ψ → Hyp 𝗣𝗔 H' (Rewriting.shift ψ)) →
      Hyp 𝗣𝗔 H' (EvF c &0 (fun i => Rew.shift (v i))) → Hyp 𝗣𝗔 H' (Rewriting.shift χ)) : Hyp 𝗣𝗔 H χ :=
  Hyp.exK (hc H v) (fun s h => kont s (by rw [← evB_free]; exact h))

theorem sEv {T : ArithmeticTheory} {H H' : Finset (Proposition ℒₒᵣ)} {k' : ℕ} {c : Code k'} {y : SyntacticTerm ℒₒᵣ}
    {v : Fin k' → SyntacticTerm ℒₒᵣ} (s : ∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) (h : Hyp T H (EvF c y v)) :
    Hyp T H' (EvF c (Rew.shift y) (fun i => Rew.shift (v i))) := Hyp.conv (shift_EvF _ _ _) (s h)

theorem tot_comp_aux {n : ℕ} (c : Code n) (d : Fin n → Code k) (hc : TotP c) (hd : ∀ i, TotP (d i)) :
    ∀ (r : ℕ) (H : Finset (Proposition ℒₒᵣ)) (v : Fin k → SyntacticTerm ℒₒᵣ) (u : Fin n → SyntacticTerm ℒₒᵣ),
      (∀ i : Fin n, i.val + r < n → Hyp 𝗣𝗔 H (EvF (d i) (u i) v)) → Hyp 𝗣𝗔 H (∃¹ evB (Code.comp c d) v)
  | 0, H, v, u, hu => by
    refine totK hc (v := u) (fun {H'} s hy => ?_)
    rw [evB_shift]
    exact exEv (evT_comp c d _ (fun i => sEv s (hu i (by simp))) hy)
  | r + 1, H, v, u, hu => by
    by_cases hr : r < n
    · let j : Fin n := ⟨n - 1 - r, by omega⟩
      refine totK (hd j) (v := v) (fun {H'} s hy => ?_)
      rw [evB_shift]
      refine tot_comp_aux c d hc hd r H' _ (Function.update (fun i => Rew.shift (u i)) j &0) (fun i hi => ?_)
      by_cases hij : i = j
      · subst hij; simpa using hy
      · rw [Function.update_of_ne hij]
        have : i.val + (r + 1) < n := by
          have : i.val ≠ n - 1 - r := fun e => hij (Fin.ext e)
          omega
        exact sEv s (hu i this)
    · exact tot_comp_aux c d hc hd r H v u (fun i hi => absurd hi (by omega))

theorem tot_comp {n : ℕ} (c : Code n) (d : Fin n → Code k) (hc : TotP c) (hd : ∀ i, TotP (d i)) :
    TotP (Code.comp c d) := fun H v =>
  tot_comp_aux c d hc hd n H v (fun _ => ‘0’) (fun i hi => absurd hi (by omega))

theorem tot_zero (k : ℕ) : TotP (Code.zero k) := fun H v => exEv (up (ev_zero v))
theorem tot_one (k : ℕ) : TotP (Code.one k) := fun H v => exEv (up (ev_one v))
theorem tot_proj (i : Fin k) : TotP (Code.proj i) := fun H v => exEv (up (ev_proj v i))
theorem tot_add (i j : Fin k) : TotP (Code.add i j) := fun H v => exEv (up (ev_add i j (PA_eq_refl_syn _)))
theorem tot_mul (i j : Fin k) : TotP (Code.mul i j) := fun H v => exEv (up (ev_mul i j (PA_eq_refl_syn _)))
theorem tot_lt (i j : Fin k) : TotP (Code.lt i j) := fun H v =>
  Hyp.cases “!!(v i) < !!(v j)” (Hyp.intro_use (fun h => exEv (up1 (fun _ h => ev_lt_t i j h) h)))
    (Hyp.intro_use (fun h => exEv (up1 (fun _ h => ev_lt_f i j h) h)))
theorem tot_equal (i j : Fin k) : TotP (Code.equal i j) := fun H v =>
  Hyp.cases “!!(v i) = !!(v j)” (Hyp.intro_use (fun h => exEv (up1 (fun _ h => ev_eq_t i j h) h)))
    (Hyp.intro_use (fun h => exEv (up1 (fun _ h => ev_eq_f i j h) h)))

theorem tot_comp2 (c : Code 2) {d e : Code k} (hc : TotP c) (hd : TotP d) (he : TotP e) : TotP (comp2 c d e) :=
  tot_comp c ![d, e] hc (fun i => by fin_cases i <;> simpa)

theorem tot_cAdd {d e : Code k} (hd : TotP d) (he : TotP e) : TotP (cAdd d e) := tot_comp2 _ (tot_add _ _) hd he
theorem tot_cMul {d e : Code k} (hd : TotP d) (he : TotP e) : TotP (cMul d e) := tot_comp2 _ (tot_mul _ _) hd he
theorem tot_cLt {d e : Code k} (hd : TotP d) (he : TotP e) : TotP (cLt d e) := tot_comp2 _ (tot_lt _ _) hd he
theorem tot_cEq {d e : Code k} (hd : TotP d) (he : TotP e) : TotP (cEq d e) := tot_comp2 _ (tot_equal _ _) hd he
theorem tot_lift {d : Code k} (hd : TotP d) : TotP (lift d) := tot_comp _ _ hd (fun i => tot_proj _)
theorem tot_cIfz {a b c : Code k} (ha : TotP a) (hb : TotP b) (hc : TotP c) : TotP (cIfz a b c) :=
  tot_cAdd (tot_cMul (tot_cEq ha (tot_zero k)) hb) (tot_cMul (tot_cLt (tot_zero k) ha) hc)

/-- `code c (0; #0, free inputs)`: "`c` has a zero at `#0`". -/
def zS (c : Code (k + 1)) : Semiformula ℒₒᵣ (Fin k) 1 :=
  Rew.bind ![] ((‘0’ : Semiterm ℒₒᵣ (Fin k) 1) :> (#0 : Semiterm ℒₒᵣ (Fin k) 1) :> fun i => &i) ▹ codeAux c

def zB (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) : Semiformula ℒₒᵣ ℕ 1 := (Rew.bind ![] v).q ▹ zS c

lemma zB_subst (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) (t : SyntacticTerm ℒₒᵣ) :
    ((zB c v)/[t] : Proposition ℒₒᵣ) = EvF c ‘0’ (t :> v) := by
  unfold zB zS EvF; rw [subst_q_bind, app_bind_bind]
  have e : (fun y => (Rew.bind ![t] v) (((‘0’ : Semiterm ℒₒᵣ (Fin k) 1) :> (#0 : Semiterm ℒₒᵣ (Fin k) 1) :> fun i => &i) y)) =
      (‘0’ :> t :> v) := by
    funext y; cases y using Fin.cases with
    | zero => simp
    | succ y => cases y using Fin.cases <;> simp
  rw [e]

lemma zB_free (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    Rewriting.free (zB c v) = EvF c ‘0’ (&0 :> fun i => Rew.shift (v i)) := by
  unfold zB zS EvF; rw [free_q_bind, app_bind_bind]
  have e : (fun y => (Rew.bind (&0 :> fun i => Rew.shift ((![] : Fin 0 → SyntacticTerm ℒₒᵣ) i)) fun x => Rew.shift (v x))
      (((‘0’ : Semiterm ℒₒᵣ (Fin k) 1) :> (#0 : Semiterm ℒₒᵣ (Fin k) 1) :> fun i => &i) y)) =
      (‘0’ :> &0 :> fun i => Rew.shift (v i)) := by
    funext y; cases y using Fin.cases with
    | zero => simp
    | succ y => cases y using Fin.cases <;> simp
  rw [e]

lemma zB_shift (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    (Rew.shift ▹ zB c v : Semiformula ℒₒᵣ ℕ 1) = zB c (fun i => Rew.shift (v i)) := by
  unfold zB
  rw [← TransitiveRewriting.comp_app]
  have hc : (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1).comp (Rew.bind ![] v).q = (Rew.bind ![] (fun i => Rew.shift (v i))).q := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases <;> simp [Rew.comp_app, Rew.q_bvar_succ]
    · simp [Rew.comp_app]
  rw [hc]

lemma zB_shiftq (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    ((Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0).q ▹ zB c v : Semiformula ℒₒᵣ ℕ 1) = zB c (fun i => Rew.shift (v i)) := by
  unfold zB
  rw [← TransitiveRewriting.comp_app]
  have hc : (Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0).q.comp (Rew.bind ![] v).q = (Rew.bind ![] (fun i => Rew.shift (v i))).q := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases <;> simp [Rew.comp_app, Rew.q_bvar_succ]
    · simp [Rew.comp_app]
  rw [hc]

lemma evB_shiftq (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    ((Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0).q ▹ evB c v : Semiformula ℒₒᵣ ℕ 1) = evB c (fun i => Rew.shift (v i)) := by
  unfold evB
  rw [← TransitiveRewriting.comp_app]
  have hc : (Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0).q.comp (Rew.bind ![] v).q = (Rew.bind ![] (fun i => Rew.shift (v i))).q := by
    refine Rew.ext _ _ (fun i => ?_) (fun x => ?_)
    · cases i using Fin.cases <;> simp [Rew.comp_app, Rew.q_bvar_succ]
    · simp [Rew.comp_app]
  rw [hc]

lemma nzB_shift (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (∃¹ (∼“#0 = 0” ⋏ evB c v) : Proposition ℒₒᵣ) = ∃¹ (∼“#0 = 0” ⋏ evB c (fun i => Rew.shift (v i))) := by
  unfold Rewriting.shift
  rw [Rewriting.app_exs]
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg, evB_shiftq]
  simp

lemma shift_cons0 {n : ℕ} (t : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ) :
    (fun i => Rew.shift ((t :> w) i)) = (Rew.shift t :> fun i => Rew.shift (w i)) :=
  funext fun i => by cases i using Fin.cases <;> simp

/-- **rfind via LNP** (𝗣𝗔): a total `c` with a zero at `z0` has an `rfind` value. -/
theorem rfind_core {c : Code (k + 1)} (hc : TotP c) {H : Finset (Proposition ℒₒᵣ)} {v : Fin k → SyntacticTerm ℒₒᵣ}
    {z0 : SyntacticTerm ℒₒᵣ} (h : Hyp 𝗣𝗔 H (EvF c ‘0’ (z0 :> v))) : Hyp 𝗣𝗔 H (∃¹ evB (Code.rfind c) v) := by
  have L := PA_LNP_syn (zB c v) z0 (by rw [zB_subst]; exact h)
  refine Hyp.exK L (fun {H'} s hm => ?_)
  have hm' : Hyp 𝗣𝗔 H' (EvF c ‘0’ (&0 :> fun i => Rew.shift (v i)) ⋏
      (∀¹ (“#0 < &0” 🡒 ∼(zB c (fun i => Rew.shift (v i)))))) := by
    refine Hyp.conv ?_ hm
    simp only [belowNot, LogicalConnective.HomClass.map_and, zB_free]
    congr 1
    unfold Rewriting.free
    simp [zB_shift]
  rw [evB_shift]
  refine exEv (y := &0) (evT_rfind c hm'.andL ?_)
  refine Hyp.impI (Hyp.intro_use (fun l => ?_))
  have bn := Hyp.wkAs' (Hyp.shift hm'.andR) l
  refine totK hc (v := &0 :> fun i => Rew.shift (Rew.shift (v i))) (fun {H''} s2 hw => ?_)
  rw [nzB_shift]
  rw [shift_cons0] at hw
  refine Hyp.cases “&0 = 0” ?_ ?_
  · refine Hyp.intro_use (fun e => ?_)
    have bn2 := Hyp.conv (ψ := ∀¹ (“#0 < &2” 🡒 ∼(zB c (fun i => Rew.shift (Rew.shift (Rew.shift (v i)))))))
      (by unfold Rewriting.shift; simp [zB_shiftq, zB_shift]) (Hyp.wkAs' (s2 bn) e)
    have b3 := Hyp.conv (ψ := “&1 < &2” 🡒 ∼(EvF c ‘0’ (&1 :> fun i => Rew.shift (Rew.shift (Rew.shift (v i))))))
      (by rw [← zB_subst]; simp) (Hyp.allE bn2 &1)
    have l2 := Hyp.conv (ψ := “&1 < &2”) (by simp) (Hyp.wkAs' (s2 l) e)
    have hw0 := up2 (fun _ a b => ev_congr c a (fun i => PA_eq_refl_syn _) b) (Hyp.hyp (Finset.mem_insert_self _ _))
      (Hyp.wkAs' hw e)
    exact Hyp.absurd hw0 (b3.mp l2)
  · refine Hyp.intro_use (fun ne => ?_)
    refine Hyp.exI &0 (Hyp.conv (φ := ∼“&0 = 0” ⋏ EvF c &0 (&1 :> fun i => Rew.shift (Rew.shift (Rew.shift (v i)))))
      (by rw [← evB_subst, shift_cons0]; simp) (Hyp.andI ne (Hyp.wkAs' hw ne)))

theorem tot_rfind {c : Code (k + 1)} (hc : TotP c)
    (hz : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin k → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ zB c v)) :
    TotP (Code.rfind c) := fun H v =>
  Hyp.exK (hz H v) (fun s h => by rw [evB_shift]; exact rfind_core hc (by rw [← zB_free]; exact h))

lemma zB_shiftE (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (∃¹ zB c v : Proposition ℒₒᵣ) = ∃¹ zB c (fun i => Rew.shift (v i)) := by
  unfold Rewriting.shift; rw [Rewriting.app_exs, zB_shiftq]

theorem zexI {c : Code (k + 1)} {H : Finset (Proposition ℒₒᵣ)} {v : Fin k → SyntacticTerm ℒₒᵣ} (t : SyntacticTerm ℒₒᵣ)
    (h : Hyp 𝗣𝗔 H (EvF c ‘0’ (t :> v))) : Hyp 𝗣𝗔 H (∃¹ zB c v) := Hyp.exI t (by rw [zB_subst]; exact h)

section Zero
variable {H : Finset (Proposition ℒₒᵣ)}

theorem PA_lt_mul_succ_syn (A D : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!A < (!!A + 1) * (!!D + 1)” := by
  have l1 : Hyp PAm H “!!A < !!A + 1” := PA_lt_add_pos_syn PA_zero_lt_one_syn
  have m := PA_mul_le_mul_syn (H := H) ‘!!A + 1’ (PA_one_le_syn (PA_zero_lt_succ_syn D))
  have m' : Hyp PAm H (le ‘!!A + 1’ ‘(!!A + 1) * (!!D + 1)’) := PA_le_congr_syn (PA_one_mul_syn _) (PA_mul_comm_syn _ _) m
  exact PA_lt_of_lt_of_le_syn l1 m'

theorem zero_cSub {a b : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A B : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (EvF a A v)) (hb : Hyp PAm H (EvF b B v)) :
    Hyp PAm H (EvF (cLt (cAdd (Code.proj 0) (lift b)) (lift a)) ‘0’ (A :> v)) := by
  refine ev_cLt_f (a := ‘!!A + !!B’) (ev_cAdd (by simpa using ev_proj (A :> v) 0) (ev_lift hb) (PA_eq_refl_syn _))
    (ev_lift ha) ?_
  exact Hyp.notI (Hyp.intro_use (fun l => PA_lt_irrefl_eq (PA_eq_refl_syn _) (PA_lt_of_le_of_lt_syn (PA_le_add_syn _ _) l)))

theorem zero_cSqrt {a : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A : SyntacticTerm ℒₒᵣ} (ha : Hyp PAm H (EvF a A v)) :
    Hyp PAm H (EvF (cNot (cLt (lift a) (cMul (cAdd (Code.proj 0) (Code.one _)) (cAdd (Code.proj 0) (Code.one _))))) ‘0’ (A :> v)) := by
  have p0 := (by simpa using ev_proj (A :> v) 0 : Hyp PAm H (EvF (Code.proj 0) A (A :> v)))
  have q := ev_cAdd (y := ‘!!A + 1’) p0 (ev_one (A :> v)) (PA_eq_refl_syn _)
  exact ev_cEq_f (ev_cLt_t (ev_lift ha) (ev_cMul q q (PA_eq_refl_syn _)) (PA_lt_mul_succ_syn A A)) (ev_zero _) PA_ne_one_zero

theorem zero_cDivS {a d : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A D : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (EvF a A v)) (hd : Hyp PAm H (EvF d D v)) :
    Hyp PAm H (EvF (cNot (cLt (lift a) (cMul (cAdd (Code.proj 0) (Code.one _)) (cAdd (lift d) (Code.one _))))) ‘0’ (A :> v)) := by
  have p0 := (by simpa using ev_proj (A :> v) 0 : Hyp PAm H (EvF (Code.proj 0) A (A :> v)))
  have q := ev_cAdd (y := ‘!!A + 1’) p0 (ev_one (A :> v)) (PA_eq_refl_syn _)
  have dd := ev_cAdd (y := ‘!!D + 1’) (ev_lift (z := A) hd) (ev_one (A :> v)) (PA_eq_refl_syn _)
  exact ev_cEq_f (ev_cLt_t (ev_lift ha) (ev_cMul q dd (PA_eq_refl_syn _)) (PA_lt_mul_succ_syn A D)) (ev_zero _) PA_ne_one_zero

end Zero

theorem tot_cNot {a : Code k} (ha : TotP a) : TotP (cNot a) := tot_cEq ha (tot_zero k)

theorem tot_cSub {a b : Code k} (ha : TotP a) (hb : TotP b) : TotP (cSub a b) :=
  tot_rfind (tot_cLt (tot_cAdd (tot_proj 0) (tot_lift hb)) (tot_lift ha)) (fun H v =>
    totK ha (fun s1 hA => by
      rw [zB_shiftE]
      exact totK hb (fun s2 hB => by
        rw [zB_shiftE]
        exact zexI _ (up2 (fun _ x y => zero_cSub x y) (sEv s2 hA) hB))))

theorem tot_cSqrt {a : Code k} (ha : TotP a) : TotP (cSqrt a) :=
  tot_rfind (tot_cNot (tot_cLt (tot_lift ha) (tot_cMul (tot_cAdd (tot_proj 0) (tot_one _)) (tot_cAdd (tot_proj 0) (tot_one _)))))
    (fun H v => totK ha (fun s1 hA => by
      rw [zB_shiftE]
      exact zexI _ (up1 (fun _ x => zero_cSqrt x) hA)))

theorem tot_cDivS {a d : Code k} (ha : TotP a) (hd : TotP d) : TotP (cDivS a d) :=
  tot_rfind (tot_cNot (tot_cLt (tot_lift ha) (tot_cMul (tot_cAdd (tot_proj 0) (tot_one _)) (tot_cAdd (tot_lift hd) (tot_one _)))))
    (fun H v => totK ha (fun s1 hA => by
      rw [zB_shiftE]
      exact totK hd (fun s2 hD => by
        rw [zB_shiftE]
        exact zexI _ (up2 (fun _ x y => zero_cDivS x y) (sEv s2 hA) hD))))

theorem tot_cModS {a d : Code k} (ha : TotP a) (hd : TotP d) : TotP (cModS a d) :=
  tot_cSub ha (tot_cMul (tot_cDivS ha hd) (tot_cAdd hd (tot_one _)))

theorem tot_cUnpair1 {a : Code k} (ha : TotP a) : TotP (cUnpair1 a) :=
  have hs := tot_cSqrt ha
  have hd := tot_cSub ha (tot_cMul hs hs)
  tot_cIfz (tot_cLt hd hs) hs hd

theorem tot_cUnpair2 {a : Code k} (ha : TotP a) : TotP (cUnpair2 a) :=
  have hs := tot_cSqrt ha
  have hd := tot_cSub ha (tot_cMul hs hs)
  tot_cIfz (tot_cLt hd hs) (tot_cSub hd hs) hs

/-- **cBeta is PA-total.** -/
theorem tot_cBeta {z i : Code k} (hz : TotP z) (hi : TotP i) : TotP (cBeta z i) :=
  tot_cModS (tot_cUnpair1 hz) (tot_cMul (tot_cAdd hi (tot_one _)) (tot_cUnpair2 hz))

/-! ### primitive recursion `cPrec` -/

section Prec
variable {n : ℕ}

theorem tot_cBad {cg : Code (n + 2)} (hg : TotP cg) : TotP (cBad cg) := by
  unfold cBad
  refine tot_cMul (tot_cLt (tot_proj 0) (tot_proj 2)) (tot_cEq (tot_cBeta (tot_proj 1) (tot_cAdd (tot_proj 0) (tot_one _)))
    (tot_comp _ _ hg (fun i => ?_)))
  cases i using Fin.cases with
  | zero => simpa using tot_proj 0
  | succ i =>
    cases i using Fin.cases with
    | zero => simpa using tot_cBeta (tot_proj 1) (tot_proj 0)
    | succ j => simpa using tot_proj j.succ.succ.succ

/-- the mismatch search stops at `i = y` at the latest. -/
theorem zero_cBad {cg : Code (n + 2)} {H : Finset (Proposition ℒₒᵣ)} {v : Fin (n + 2) → SyntacticTerm ℒₒᵣ}
    {X : SyntacticTerm ℒₒᵣ}
    (hX : Hyp PAm H (EvF (cEq (cBeta (Code.proj 1) (cAdd (Code.proj 0) (Code.one _)))
      (cg.comp (Matrix.vecCons (Code.proj 0) (Matrix.vecCons (cBeta (Code.proj 1) (Code.proj 0))
        (fun j => Code.proj j.succ.succ.succ))))) X (v 1 :> v))) :
    Hyp PAm H (EvF (cBad cg) ‘0’ (v 1 :> v)) := by
  unfold cBad
  have p0 : Hyp PAm H (EvF (Code.proj 0) (v 1) (v 1 :> v)) := by simpa using ev_proj (v 1 :> v) 0
  have p2 : Hyp PAm H (EvF (Code.proj 2) (v 1) (v 1 :> v)) := by simpa using ev_proj (v 1 :> v) 2
  exact ev_cMul (a := ‘0’) (b := X) (ev_cLt_f p0 p2 (Hyp.notI (Hyp.intro_use (fun l => PA_lt_irrefl_eq (PA_eq_refl_syn _) l))))
    hX (PA_eq_symm_syn (PA_zero_mul_syn X))

theorem tot_cBadR {cg : Code (n + 2)} (hg : TotP cg) : TotP (cBad cg).rfind := by
  refine tot_rfind (tot_cBad hg) (fun H v => ?_)
  have hX : TotP (cEq (cBeta (Code.proj 1) (cAdd (Code.proj 0) (Code.one _)))
      (cg.comp (Matrix.vecCons (Code.proj 0) (Matrix.vecCons (cBeta (Code.proj 1) (Code.proj 0))
        (fun j => Code.proj (n := n + 3) j.succ.succ.succ))))) := by
    have := tot_cBad hg; unfold cBad at this
    refine tot_cEq (tot_cBeta (tot_proj 1) (tot_cAdd (tot_proj 0) (tot_one _))) (tot_comp _ _ hg (fun i => ?_))
    cases i using Fin.cases with
    | zero => simpa using tot_proj 0
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa using tot_cBeta (tot_proj 1) (tot_proj 0)
      | succ j => simpa using tot_proj j.succ.succ.succ
  refine totK hX (v := v 1 :> v) (fun s hx => ?_)
  rw [zB_shiftE]
  exact zexI _ (up1 (fun _ x => zero_cBad x) (by rw [shift_cons0] at hx; exact hx))

theorem tot_cG {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) (hg : TotP cg) : TotP (cG cf cg) := by
  unfold cG
  exact tot_cMul (tot_cEq (tot_cBeta (tot_proj 0) (tot_zero _)) (tot_comp _ _ hf (fun j => tot_proj _)))
    (tot_cEq (tot_cBadR hg) (tot_proj 1))

/-- **cPrec value from its β-code** (𝗣𝗔⁻): if the code search returns `Z = pair(U1, U2)` and
`U1 = q·((y+1)·U2 + 1) + r` with `r < (y+1)·U2 + 1`, then `cPrec cf cg (y, w) = r`. -/
theorem ev_cPrec {cf : Code n} {cg : Code (n + 2)} {H : Finset (Proposition ℒₒᵣ)} {v : Fin (n + 1) → SyntacticTerm ℒₒᵣ}
    {Z U1 U2 q r : SyntacticTerm ℒₒᵣ} (hR : Hyp PAm H (EvF (cNot (cG cf cg)).rfind Z v))
    (hp : Hyp PAm H ((“!!U1 < !!U2” ⋏ “!!Z = !!U2 * !!U2 + !!U1”) ⋎ (∼“!!U1 < !!U2” ⋏ “!!Z = (!!U1 * !!U1 + !!U1) + !!U2”)))
    (e : Hyp PAm H “!!U1 = !!q * ((!!(v 0) + 1) * !!U2 + 1) + !!r”) (lr : Hyp PAm H “!!r < (!!(v 0) + 1) * !!U2 + 1”) :
    Hyp PAm H (EvF (cPrec cf cg) r v) := by
  have p0 : ∀ {G : Finset (Proposition ℒₒᵣ)}, Hyp PAm G (EvF (Code.proj 0) (v 0) v) := fun {G} => ev_proj v 0
  unfold cPrec
  refine Hyp.orE hp ?_ ?_
  · refine Hyp.intro_use (fun c => ?_)
    obtain ⟨u1, u2⟩ := ev_cUnpair_lt (Hyp.wkAs' hR c) c.andR c.andL
    exact ev_cBeta u1 u2 p0 (Hyp.wkAs' e c) (Hyp.wkAs' lr c)
  · refine Hyp.intro_use (fun c => ?_)
    obtain ⟨u1, u2⟩ := ev_cUnpair_ge (Hyp.wkAs' hR c) c.andR c.andL
    exact ev_cBeta u1 u2 p0 (Hyp.wkAs' e c) (Hyp.wkAs' lr c)

/-- the remaining recursion-code hypothesis: a β-code of the recursion sequence exists (as a zero of `¬G`). -/
def RecCodeP (cf : Code n) (cg : Code (n + 2)) : Prop :=
  ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin (n + 1) → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ zB (cNot (cG cf cg)) v)

/-- **cPrec is PA-total**, given the recursion-code existence `RecCodeP`. -/
theorem tot_cPrec {cf : Code n} {cg : Code (n + 2)} (hf : TotP cf) (hg : TotP cg) (hZ : RecCodeP cf cg) :
    TotP (cPrec cf cg) :=
  tot_cBeta (tot_rfind (tot_cNot (tot_cG hf hg)) hZ) (tot_proj 0)

end Prec

/-! ### all pinned `Ex` programs, modulo the recursion-code hypothesis at `prec` nodes -/

/-- every `prec` node of `e` satisfies `RecCodeP`. -/
def PrecOK : {n : ℕ} → Ex n → Prop
  | _, Ex.var _ => True
  | _, Ex.zero => True
  | _, Ex.one => True
  | _, Ex.add a b => PrecOK a ∧ PrecOK b
  | _, Ex.mul a b => PrecOK a ∧ PrecOK b
  | _, Ex.sub a b => PrecOK a ∧ PrecOK b
  | _, Ex.eq a b => PrecOK a ∧ PrecOK b
  | _, Ex.lt a b => PrecOK a ∧ PrecOK b
  | _, Ex.ifz a b c => PrecOK a ∧ PrecOK b ∧ PrecOK c
  | _, Ex.sqrt a => PrecOK a
  | _, Ex.divS a d => PrecOK a ∧ PrecOK d
  | _, Ex.comp f g => PrecOK f ∧ ∀ i, PrecOK (g i)
  | _, Ex.prec f g => PrecOK f ∧ PrecOK g ∧ RecCodeP f.code g.code

/-- **PA-totality of every pinned program** (𝗣𝗔, LK2), given `RecCodeP` at its `prec` nodes. -/
theorem tot_Ex_code : ∀ {n : ℕ} (e : Ex n), PrecOK e → TotP e.code
  | _, Ex.var i, _ => tot_proj i
  | n, Ex.zero, _ => tot_zero n
  | n, Ex.one, _ => tot_one n
  | _, Ex.add a b, h => tot_cAdd (tot_Ex_code a h.1) (tot_Ex_code b h.2)
  | _, Ex.mul a b, h => tot_cMul (tot_Ex_code a h.1) (tot_Ex_code b h.2)
  | _, Ex.sub a b, h => tot_cSub (tot_Ex_code a h.1) (tot_Ex_code b h.2)
  | _, Ex.eq a b, h => tot_cEq (tot_Ex_code a h.1) (tot_Ex_code b h.2)
  | _, Ex.lt a b, h => tot_cLt (tot_Ex_code a h.1) (tot_Ex_code b h.2)
  | _, Ex.ifz a b c, h => tot_cIfz (tot_Ex_code a h.1) (tot_Ex_code b h.2.1) (tot_Ex_code c h.2.2)
  | _, Ex.sqrt a, h => tot_cSqrt (tot_Ex_code a h)
  | _, Ex.divS a d, h => tot_cDivS (tot_Ex_code a h.1) (tot_Ex_code d h.2)
  | _, Ex.comp f g, h => tot_comp _ _ (tot_Ex_code f h.1) (fun i => tot_Ex_code (g i) (h.2 i))
  | _, Ex.prec f g, h => tot_cPrec (tot_Ex_code f h.1) (tot_Ex_code g h.2.1) h.2.2

/-! ### `cCur` / `cLf` / `cOkSearch` / `cPow` -/

theorem tot_cStep {a : Code k} (ha : TotP a) : TotP (cStep a) :=
  tot_cIfz ha (tot_zero k) (tot_cUnpair2 (tot_cSub ha (tot_one k)))

theorem tot_cCur (hZ : RecCodeP (n := 1) (Code.proj 0) (cStep (Code.proj 1))) : TotP cCur :=
  tot_cPrec (tot_proj 0) (tot_cStep (tot_proj 1)) hZ

/-- `cLf = rfind cCur`, given a zero of `cur x ·` (the list code is exhausted). -/
theorem tot_cLf (hZ : RecCodeP (n := 1) (Code.proj 0) (cStep (Code.proj 1)))
    (hL : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ zB cCur v)) : TotP cLf :=
  tot_rfind (tot_cCur hZ) hL

theorem tot_cOkSearch (hZ : RecCodeP (n := 1) (Code.proj 0) (cStep (Code.proj 1)))
    (hL : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ zB cCur v)) : TotP cOkSearch :=
  tot_cMul (tot_cLt (tot_proj 0) (tot_lift (tot_cLf hZ hL)))
    (tot_cLt (tot_cUnpair1 (tot_cSub (tot_cCur hZ) (tot_one 2))) (tot_cConstP 2 2))
where tot_cConstP : ∀ (n m : ℕ), TotP (cConst n m)
  | n, 0 => tot_zero n
  | n, m + 1 => tot_cAdd (tot_cConstP n m) (tot_one n)

theorem tot_cPow (hZ : RecCodeP (Code.one 1) (cMul (Code.proj 1) (Code.proj 2))) : TotP cPow :=
  tot_cPrec (tot_one 1) (tot_cMul (tot_proj 1) (tot_proj 2)) hZ

end Tot

end PCNPStep2.CU
