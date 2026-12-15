import Audit.PABetaEx

/-! # β-code existence with parameters (θ may mention free terms `ps`), purely syntactic LK2. -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.CU

section ThP
variable {p : ℕ}

/-- `θ(i, y; ps)` for a definable `θ` with parameters `ps`. -/
def θP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k : ℕ} (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (i y : Semiterm ℒₒᵣ ℕ k) :
    Semiformula ℒₒᵣ ℕ k :=
  Rew.subst (i :> y :> ps) ▹ (Rewriting.emb θ : Semiformula ℒₒᵣ ℕ (p + 1 + 1))

@[simp] lemma rew_θP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k')
    (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (i y : Semiterm ℒₒᵣ ℕ k) :
    ω ▹ θP θ ps i y = θP θ (fun j => ω (ps j)) (ω i) (ω y) := by
  unfold θP
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  unfold Rewriting.emb
  rw [← TransitiveRewriting.comp_app]
  congr 2
  ext x
  · cases x using Fin.cases with
    | zero => simp [Rew.comp_app]
    | succ x => cases x using Fin.cases <;> simp [Rew.comp_app]
  · exact x.elim

@[simp] lemma rewAux_θP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k')
    (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (i y : Semiterm ℒₒᵣ ℕ k) :
    Semiformula.rewAux ω (θP θ ps i y) = θP θ (fun j => ω (ps j)) (ω i) (ω y) := rew_θP θ ω ps i y

theorem θP_leib {T : ArithmeticTheory} (hT : PAm ⊆ T) (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {H : Finset (Proposition ℒₒᵣ)}
    (ps : Fin p → SyntacticTerm ℒₒᵣ) {i i' : SyntacticTerm ℒₒᵣ} (y : SyntacticTerm ℒₒᵣ)
    (e : Hyp T H “!!i = !!i'”) (h : Hyp T H (θP θ ps i y)) : Hyp T H (θP θ ps i' y) :=
  hyp_leib_subst hT _ _ _ (fun j => by
    cases j using Fin.cases with
    | zero => simpa using e
    | succ j => cases j using Fin.cases <;> simpa using Hyp.mono hT (PA_eq_refl_syn _)) h

/-- invariant with parameters. -/
def ivP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k : ℕ} (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m n P z : Semiterm ℒₒᵣ ℕ k) :
    Semiformula ℒₒᵣ ℕ k :=
  “0 < !!P” ⋏ ((∀¹ (“#0 < !!(Rew.bShift n)” 🡒 dvdS (βmod (Rew.bShift m) #0) (Rew.bShift P))) ⋏
  ((∀¹ (leS (Rew.bShift n) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒 coprS (Rew.bShift P) (βmod (Rew.bShift m) #0)))) ⋏
  (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0)))))

@[simp] lemma rew_ivP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k')
    (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m n P z : Semiterm ℒₒᵣ ℕ k) :
    ω ▹ ivP θ ps N m n P z = ivP θ (fun j => ω (ps j)) (ω N) (ω m) (ω n) (ω P) (ω z) := by
  simp [ivP]

@[simp] lemma rewAux_ivP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k')
    (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m n P z : Semiterm ℒₒᵣ ℕ k) :
    Semiformula.rewAux ω (ivP θ ps N m n P z) = ivP θ (fun j => ω (ps j)) (ω N) (ω m) (ω n) (ω P) (ω z) :=
  rew_ivP θ ω ps N m n P z

end ThP

section StepP
variable {G : Finset (Proposition ℒₒᵣ)} {p : ℕ}

/-- step, remainder part: the new code `x` (≡ z mod P, ≡ yₙ mod βₙ) codes `θ(i,·)` for all `i < n+1`. -/
theorem PA_step_remP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {m n P z x k k2 yn : SyntacticTerm ℒₒᵣ}
    (hx1 : Hyp 𝗣𝗔 G “!!x = !!k * !!P + !!z”) (hx2 : Hyp 𝗣𝗔 G “!!x = !!k2 * !!(βmod m n) + !!yn”)
    (hyl : Hyp 𝗣𝗔 G “!!yn < !!(βmod m n)”) (hyθ : Hyp 𝗣𝗔 G (θP θ ps n yn))
    (hD : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 dvdS (βmod (Rew.bShift m) #0) (Rew.bShift P))))
    (hR : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0)))) :
    Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift ‘!!n + 1’)” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift x)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0))) := by
  refine Hyp.allI ?_
  refine Hyp.conv (φ := “&0 < !!(Rew.shift n) + 1” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.shift (ps j))) &0 #0 ⋏
      remS (Rew.bShift (Rew.shift x)) (βmod (Rew.bShift (Rew.shift m)) &0) #0)) (by simp [βmod]) ?_
  refine Hyp.impI (Hyp.intro_use (fun l => ?_))
  have sh : ∀ {ψ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) := fun h => Hyp.wkAs' (Hyp.shift h) l
  refine Hyp.orE (up1 (fun _ a => PA_lt_succ_le_syn a) l) ?_ ?_
  · refine Hyp.intro_use (fun e => ?_)
    have s2 : ∀ {ψ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) := fun h => Hyp.wkAs' (sh h) e
    refine Hyp.exI (Rew.shift yn) (Hyp.conv (φ := θP θ (fun j => Rew.shift (ps j)) &0 (Rew.shift yn) ⋏
      remS (Rew.shift x) (βmod (Rew.shift m) &0) (Rew.shift yn)) (by simp [βmod]) ?_)
    have eβ : Hyp 𝗣𝗔 _ “!!(βmod (Rew.shift m) (Rew.shift n)) = !!(βmod (Rew.shift m) &0)” :=
      up1 (fun _ a => PA_βmod_congr _ (PA_eq_symm_syn a)) e
    refine Hyp.andI ?_ ?_
    · have h1 := Hyp.conv (ψ := θP θ (fun j => Rew.shift (ps j)) (Rew.shift n) (Rew.shift yn)) (by simp) (s2 hyθ)
      exact θP_leib (fun _ h => PAm_subset_PA h) θ _ _ (up1 (fun _ a => PA_eq_symm_syn a) e) h1
    · have h2 := Hyp.conv (ψ := “!!(Rew.shift x) = !!(Rew.shift k2) * !!(βmod (Rew.shift m) (Rew.shift n)) + !!(Rew.shift yn)”)
        (by simp [βmod]) (s2 hx2)
      have h3 := Hyp.conv (ψ := “!!(Rew.shift yn) < !!(βmod (Rew.shift m) (Rew.shift n))”) (by simp [βmod]) (s2 hyl)
      exact up2 (fun _ a b => PA_rem_of_modeq a b)
        (up2 (fun _ a b => PA_eq_trans_syn a (PA_add_congr_syn (PA_mul_congr_syn (PA_eq_refl_syn _) b) (PA_eq_refl_syn _))) h2 eβ)
        (up2 (fun _ a b => PA_lt_congr_syn (PA_eq_refl_syn _) a b) eβ h3)
  · refine Hyp.intro_use (fun l' => ?_)
    have s2 : ∀ {ψ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) := fun h => Hyp.wkAs' (sh h) l'
    have hRs := Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift (Rew.shift n))” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (Rew.shift (ps j)))) #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift (Rew.shift z))) (βmod (Rew.bShift (Rew.bShift (Rew.shift m))) #1) #0))) (by simp) (s2 hR)
    have hR0 := Hyp.conv (ψ := “&0 < !!(Rew.shift n)” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.shift (ps j))) &0 #0 ⋏
      remS (Rew.bShift (Rew.shift z)) (βmod (Rew.bShift (Rew.shift m)) &0) #0)) (by simp [βmod]) (Hyp.allE hRs &0)
    have hDs := Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift (Rew.shift n))” 🡒
      dvdS (βmod (Rew.bShift (Rew.shift m)) #0) (Rew.bShift (Rew.shift P)))) (by simp) (s2 hD)
    have hD0 := Hyp.conv (ψ := “&0 < !!(Rew.shift n)” 🡒 dvdF (βmod (Rew.shift m) &0) (Rew.shift P))
      (by simp [βmod]) (Hyp.allE hDs &0)
    have dv := hD0.mp l'
    have hx1' := Hyp.conv (ψ := “!!(Rew.shift x) = !!(Rew.shift k) * !!(Rew.shift P) + !!(Rew.shift z)”) (by simp) (s2 hx1)
    refine Hyp.exK (hR0.mp l') (fun {Δ} s hy => ?_)
    have hy' := Hyp.conv (ψ := θP θ (fun j => Rew.shift (Rew.shift (ps j))) &1 &0 ⋏ remS (Rew.shift (Rew.shift z)) (βmod (Rew.shift (Rew.shift m)) &1) &0)
      (by simp [βmod]) hy
    refine Hyp.conv (φ := ∃¹ (θP θ (fun j => Rew.bShift (Rew.shift (Rew.shift (ps j)))) &1 #0 ⋏
      remS (Rew.bShift (Rew.shift (Rew.shift x))) (βmod (Rew.bShift (Rew.shift (Rew.shift m))) &1) #0)) (by simp [βmod]) ?_
    refine Hyp.exI &0 (Hyp.conv (φ := θP θ (fun j => Rew.shift (Rew.shift (ps j))) &1 &0 ⋏ remS (Rew.shift (Rew.shift x)) (βmod (Rew.shift (Rew.shift m)) &1) &0)
      (by simp [βmod]) (Hyp.andI hy'.andL ?_))
    have dv2 := Hyp.conv (ψ := dvdF (βmod (Rew.shift (Rew.shift m)) &1) (Rew.shift (Rew.shift P))) (by simp [βmod]) (s dv)
    have hx2' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift x)) = !!(Rew.shift (Rew.shift k)) * !!(Rew.shift (Rew.shift P)) +
      !!(Rew.shift (Rew.shift z))”) (by simp) (s hx1')
    exact up3 (fun _ a b c => PA_rem_transfer a b c) hx2' dv2 hy'.andR

end StepP

section StepP2
variable {G : Finset (Proposition ℒₒᵣ)} {p : ℕ}

/-- the inductive step on concrete witnesses: `x ≡ z (mod P)`, `x ≡ yₙ (mod βₙ)`, `yₙ ≤ m`, `θ(n,yₙ)`
turn the invariant at `n` into the invariant at `n+1` with product `P·βₙ` and code `x`. -/
theorem PA_beta_step_coreP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {N m n P z x k k2 yn : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 (Rew.bShift m)))))
    (hI : Hyp 𝗣𝗔 G (ivP θ (fun j => (ps j)) N m n P z))
    (e1 : Hyp 𝗣𝗔 G “!!x = !!k * !!P + !!z”) (e2 : Hyp 𝗣𝗔 G “!!x = !!k2 * !!(βmod m n) + !!yn”)
    (hyl : Hyp 𝗣𝗔 G (le yn m)) (hyθ : Hyp 𝗣𝗔 G (θP θ ps n yn)) :
    Hyp 𝗣𝗔 G (ivP θ (fun j => (ps j)) N m ‘!!n + 1’ ‘!!P * !!(βmod m n)’ x) := by
  have hI' : Hyp 𝗣𝗔 G (“0 < !!P” ⋏ ((∀¹ (“#0 < !!(Rew.bShift n)” 🡒 dvdS (βmod (Rew.bShift m) #0) (Rew.bShift P))) ⋏
    ((∀¹ (leS (Rew.bShift n) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒 coprS (Rew.bShift P) (βmod (Rew.bShift m) #0)))) ⋏
    (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0)))))) := hI
  have hyl' : Hyp 𝗣𝗔 G “!!yn < !!(βmod m n)” := Hyp.conv (by simp [βmod]) (up1 (fun _ a => PA_lt_βmod_syn n a) hyl)
  have hpos : Hyp 𝗣𝗔 G “0 < !!P * !!(βmod m n)” :=
    up1 (fun _ a => Hyp.conv (by simp [βmod]) (PA_lt_congr_syn (PA_eq_refl_syn _) (PA_mul_comm_syn _ _)
      (PA_pos_mul_succ_syn (m := P) ‘(!!n + 1) * !!m’ a))) hI'.andL
  exact Hyp.andI hpos (Hyp.andI (PA_step_dvd hI'.andR.andL) (Hyp.andI (PA_step_copr hM hI'.andL hI'.andR.andR.andL)
    (PA_step_remP θ ps e1 e2 hyl' hyθ hI'.andR.andL hI'.andR.andR.andR)))

local notation:max "⇡" t:max => Rew.shift t

/-- the inductive step, with all witnesses existentially eliminated. -/
theorem PA_beta_stepP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {N m n : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 (Rew.bShift m)))))
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏ leS #0 (Rew.bShift (Rew.bShift m))))))
    (hn : Hyp 𝗣𝗔 G “!!n < !!N”)
    (hI : Hyp 𝗣𝗔 G (∃¹ ∃¹ ivP θ (fun j => (Rew.bShift (Rew.bShift (ps j)))) (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m)) (Rew.bShift (Rew.bShift n)) #1 #0)) :
    Hyp 𝗣𝗔 G (∃¹ ∃¹ ivP θ (fun j => (Rew.bShift (Rew.bShift (ps j)))) (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m))
      (Rew.bShift (Rew.bShift ‘!!n + 1’)) #1 #0) := by
  -- the new element `yₙ`
  have hθn := Hyp.conv (ψ := “!!n < !!N” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (ps j)) (Rew.bShift n) #0 ⋏ leS #0 (Rew.bShift m))) (by simp) (Hyp.allE hθ n)
  refine Hyp.exK (hθn.mp hn) (fun {Δ1} s1 hy => ?_)
  have hy' := Hyp.conv (ψ := θP θ (fun j => ⇡(ps j)) (⇡n) &0 ⋏ le &0 (⇡m)) (by simp [leS]) hy
  -- `P ⊥ βₙ`
  have hI1 := s1 hI
  refine Hyp.exK (Hyp.conv (ψ := ∃¹ ∃¹ ivP θ (fun j => (Rew.bShift (Rew.bShift (⇡(ps j))))) (Rew.bShift (Rew.bShift (⇡N))) (Rew.bShift (Rew.bShift (⇡m)))
    (Rew.bShift (Rew.bShift (⇡n))) #1 #0) (by simp) hI1) (fun {Δ2} s2 hP => ?_)
  have hP' := Hyp.conv (ψ := ∃¹ ivP θ (fun j => (Rew.bShift (⇡⇡(ps j)))) (Rew.bShift (⇡⇡N)) (Rew.bShift (⇡⇡m)) (Rew.bShift (⇡⇡n)) &0 #0) (by simp) hP
  refine Hyp.exK hP' (fun {Δ3} s3 hz => ?_)
  have hz' := Hyp.conv (ψ := ivP θ (fun j => (⇡⇡⇡(ps j))) (⇡⇡⇡N) (⇡⇡⇡m) (⇡⇡⇡n) &1 &0) (by simp) hz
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
  have core := PA_beta_step_coreP θ (fun j => ⇡⇡⇡⇡⇡⇡(ps j)) (N := ⇡⇡⇡⇡⇡⇡N) (m := ⇡⇡⇡⇡⇡⇡m) (n := ⇡⇡⇡⇡⇡⇡n) (P := &4) (z := &3) (x := &2) (k := &1)
    (k2 := &0) (yn := &5) (Hyp.conv (by simp) (s6 (s5 (s4 (s3 (s2 (s1 hM))))))) (Hyp.conv (by simp) (s6 (s5 (s4 hz'))))
    e1 e2 (Hyp.conv (by simp [le]) (s6 (s5 (s4 (s3 (s2 hy'.andR)))))) (Hyp.conv (by simp) (s6 (s5 (s4 (s3 (s2 hy'.andL))))))
  refine Hyp.conv (φ := ∃¹ ∃¹ ivP θ (fun j => (Rew.bShift (Rew.bShift (⇡⇡⇡⇡⇡⇡(ps j))))) (Rew.bShift (Rew.bShift (⇡⇡⇡⇡⇡⇡N))) (Rew.bShift (Rew.bShift (⇡⇡⇡⇡⇡⇡m)))
      (Rew.bShift (Rew.bShift ‘!!(⇡⇡⇡⇡⇡⇡n) + 1’)) #1 #0) (by simp) ?_
  refine Hyp.exI ‘&4 * !!(βmod (⇡⇡⇡⇡⇡⇡m) (⇡⇡⇡⇡⇡⇡n))’ (Hyp.exI &2 (Hyp.conv (by simp) core))

/-- base case: `P = 1`, `z = 0` at `n = 0`. -/
theorem PA_beta_baseP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) (N m : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 G (ivP θ (fun j => (ps j)) N m ‘0’ ‘1’ ‘0’) := by
  refine Hyp.andI (up PA_zero_lt_one_syn) (Hyp.andI ?_ (Hyp.andI ?_ ?_))
  · refine Hyp.allI (Hyp.conv (φ := “&0 < 0” 🡒 dvdF (βmod (Rew.shift m) &0) ‘1’) (by simp [βmod]) ?_)
    exact Hyp.impI (Hyp.intro_use (fun l => Hyp.absurd l (up (PA_not_lt_zero_syn _))))
  · refine Hyp.allI (Hyp.conv (φ := le ‘0’ &0 🡒 (“&0 < !!(Rew.shift N)” 🡒 coprF ‘1’ (βmod (Rew.shift m) &0)))
      (by simp [βmod, leS]) ?_)
    refine Hyp.impI (Hyp.impI (Hyp.allI ?_))
    refine Hyp.conv (φ := dvdF &0 ‘1’ 🡒 (dvdF &0 (βmod (Rew.shift (Rew.shift m)) &1) 🡒 “&0 = 1”)) (by simp [βmod]) ?_
    exact Hyp.impI (Hyp.intro_use (fun d => Hyp.impI (Hyp.wkAs' (up1 (fun _ a => PA_dvd_one_syn a) d)
      (Hyp.hyp (Finset.mem_insert_self _ _)))))
  · refine Hyp.allI (Hyp.conv (φ := “&0 < 0” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.shift (ps j))) &0 #0 ⋏ remS ‘0’ (βmod (Rew.bShift (Rew.shift m)) &0) #0))
      (by simp [βmod]) ?_)
    exact Hyp.impI (Hyp.intro_use (fun l => Hyp.absurd l (up (PA_not_lt_zero_syn _))))

/-- the induction formula `n ≤ N → ∃ P z, inv(n, P, z)`. -/
def indP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) (N m : SyntacticTerm ℒₒᵣ) : Semiformula ℒₒᵣ ℕ 1 :=
  leS #0 (Rew.bShift N) 🡒 ∃¹ ∃¹ ivP θ (fun j => (Rew.bShift (Rew.bShift (Rew.bShift (ps j))))) (Rew.bShift (Rew.bShift (Rew.bShift N))) (Rew.bShift (Rew.bShift (Rew.bShift m))) #2 #1 #0


theorem PA_beta_indP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {N m : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ dvdS #0 (Rew.bShift m)))))
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏ leS #0 (Rew.bShift (Rew.bShift m)))))) :
    Hyp 𝗣𝗔 G (∀¹ indP θ ps N m) := by
  refine PA_ind_syn _ ?_ ?_
  · refine Hyp.conv (φ := le ‘0’ N 🡒 ∃¹ ∃¹ ivP θ (fun j => (Rew.bShift (Rew.bShift (ps j)))) (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m)) ‘0’ #1 #0)
      (by simp [indP, leS]) ?_
    refine Hyp.impI (Hyp.exI ‘1’ (Hyp.exI ‘0’ (Hyp.conv (by simp) (PA_beta_baseP θ ps N m))))
  · refine Hyp.allI ?_
    refine Hyp.conv (φ := (le &0 (Rew.shift N) 🡒 ∃¹ ∃¹ ivP θ (fun j => (Rew.bShift (Rew.bShift (Rew.shift (ps j))))) (Rew.bShift (Rew.bShift (Rew.shift N)))
        (Rew.bShift (Rew.bShift (Rew.shift m))) (Rew.bShift (Rew.bShift &0)) #1 #0) 🡒
      (le ‘&0 + 1’ (Rew.shift N) 🡒 ∃¹ ∃¹ ivP θ (fun j => (Rew.bShift (Rew.bShift (Rew.shift (ps j))))) (Rew.bShift (Rew.bShift (Rew.shift N)))
        (Rew.bShift (Rew.bShift (Rew.shift m))) (Rew.bShift (Rew.bShift ‘&0 + 1’)) #1 #0)) (by simp [indP, leS]) ?_
    refine Hyp.impI (Hyp.intro_use (fun hI => Hyp.impI (Hyp.intro_use (fun hle => ?_))))
    have sh : ∀ {ψ}, Hyp 𝗣𝗔 G ψ → Hyp 𝗣𝗔 _ (Rewriting.shift ψ) := fun h => Hyp.wkAs' (Hyp.wkAs' (Hyp.shift h) hI) hle
    have hn : Hyp 𝗣𝗔 _ “&0 < !!(Rew.shift N)” := up1 (fun _ a => PA_lt_of_succ_le_syn a) hle
    have hI' := (Hyp.wkAs' hI hle).mp (Hyp.orIR hn)
    exact PA_beta_stepP θ (fun j => Rew.shift (ps j)) (Hyp.conv (by simp) (sh hM)) (Hyp.conv (by simp) (sh hθ)) hn hI'

/-- level-generic form of `seqCodeF`. -/
def seqP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k : ℕ} (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m z : Semiterm ℒₒᵣ ℕ k) : Semiformula ℒₒᵣ ℕ k :=
  ∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏ remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0))

@[simp] lemma rew_seqP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m z : Semiterm ℒₒᵣ ℕ k) :
    ω ▹ seqP θ ps N m z = seqP θ (fun j => (ω (ps j))) (ω N) (ω m) (ω z) := by simp [seqP]

@[simp] lemma rewAux_seqP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m z : Semiterm ℒₒᵣ ℕ k) :
    Semiformula.rewAux ω (seqP θ ps N m z) = seqP θ (fun j => (ω (ps j))) (ω N) (ω m) (ω z) := rew_seqP θ ω ps N m z


/-- **β-code existence** (𝗣𝗔, LK2): if for every `i < N` some `y ≤ b` satisfies `θ(i,y)`, then there are
`m, z` such that for every `i < N` some `y` with `θ(i,y)` is the remainder of `z` modulo `(i+1)·m+1`.
(`m = L·(b+1)` with `L` a common multiple of `1..N`.) -/
theorem PA_beta_code_existsP (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {N b : SyntacticTerm ℒₒᵣ}
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏ leS #0 (Rew.bShift (Rew.bShift b)))))) :
    Hyp 𝗣𝗔 G (∃¹ ∃¹ seqP θ (fun j => (Rew.bShift (Rew.bShift (ps j)))) (Rew.bShift (Rew.bShift N)) #1 #0) := by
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
  have hθm : Hyp 𝗣𝗔 Δ1 (∀¹ (“#0 < !!(Rew.bShift (Rew.shift N))” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (Rew.shift (ps j)))) #1 #0 ⋏
      leS #0 (Rew.bShift (Rew.bShift ‘&0 * (!!(Rew.shift b) + 1)’))))) := by
    refine Hyp.allI (Hyp.conv (φ := “&0 < !!(Rew.shift (Rew.shift N))” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.shift (Rew.shift (ps j)))) &0 #0 ⋏
      leS #0 (Rew.bShift ‘&1 * (!!(Rew.shift (Rew.shift b)) + 1)’))) (by simp) ?_)
    refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have h0 := Hyp.conv (ψ := “&0 < !!(Rew.shift (Rew.shift N))” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.shift (Rew.shift (ps j)))) &0 #0 ⋏ leS #0 (Rew.bShift (Rew.shift (Rew.shift b)))))
      (by simp) (Hyp.allE (Hyp.wkAs' (Hyp.conv (ψ := ∀¹ (“#0 < !!(Rew.bShift (Rew.shift (Rew.shift N)))” 🡒 ∃¹ (θP θ (fun j => Rew.bShift (Rew.bShift (Rew.shift (Rew.shift (ps j))))) #1 #0 ⋏
        leS #0 (Rew.bShift (Rew.bShift (Rew.shift (Rew.shift b))))))) (by simp) (Hyp.shift (s1 hθ))) l) &0)
    have hL1 := Hyp.wkAs' (Hyp.conv (ψ := “0 < &1”) (by simp) (Hyp.shift hL'.andL)) l
    refine Hyp.exK (h0.mp l) (fun {Δ} s hy => ?_)
    have hy' := Hyp.conv (ψ := θP θ (fun j => Rew.shift (Rew.shift (Rew.shift (ps j)))) &1 &0 ⋏ le &0 (Rew.shift (Rew.shift (Rew.shift b)))) (by simp [leS]) hy
    have hL2 := Hyp.conv (ψ := “0 < &2”) (by simp) (s hL1)
    refine Hyp.conv (φ := ∃¹ (θP θ (fun j => Rew.bShift (Rew.shift (Rew.shift (Rew.shift (ps j))))) &1 #0 ⋏ leS #0 (Rew.bShift ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’))) (by simp) ?_
    refine Hyp.exI &0 (Hyp.conv (φ := θP θ (fun j => Rew.shift (Rew.shift (Rew.shift (ps j)))) &1 &0 ⋏ le &0 ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’) (by simp [leS]) ?_)
    exact Hyp.andI hy'.andL (up2 (fun _ a c => PA_le_bound_syn a c) hy'.andR hL2)
  have ind := PA_beta_indP θ (fun j => Rew.shift (ps j)) hM hθm
  have ind0 := Hyp.conv (ψ := le (Rew.shift N) (Rew.shift N) 🡒 ∃¹ ∃¹ ivP θ (fun j => (Rew.bShift (Rew.bShift (Rew.shift (ps j))))) (Rew.bShift (Rew.bShift (Rew.shift N)))
      (Rew.bShift (Rew.bShift ‘&0 * (!!(Rew.shift b) + 1)’)) (Rew.bShift (Rew.bShift (Rew.shift N))) #1 #0)
    (by simp [indP, leS]) (Hyp.allE ind (Rew.shift N))
  refine Hyp.exK (ind0.mp (Hyp.orIL (up (PA_eq_refl_syn _)))) (fun {Δ2} s2 hP => ?_)
  refine Hyp.exK (Hyp.conv (ψ := ∃¹ ivP θ (fun j => (Rew.bShift (Rew.shift (Rew.shift (ps j))))) (Rew.bShift (Rew.shift (Rew.shift N)))
      (Rew.bShift ‘&1 * (!!(Rew.shift (Rew.shift b)) + 1)’) (Rew.bShift (Rew.shift (Rew.shift N))) &0 #0) (by simp) hP)
    (fun {Δ3} s3 hz => ?_)
  have hz' : Hyp 𝗣𝗔 Δ3 (_ ⋏ (_ ⋏ (_ ⋏ seqP θ (fun j => (Rew.shift (Rew.shift (Rew.shift (ps j))))) (Rew.shift (Rew.shift (Rew.shift N))) ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’ &0))) :=
    Hyp.conv (ψ := ivP θ (fun j => (Rew.shift (Rew.shift (Rew.shift (ps j))))) (Rew.shift (Rew.shift (Rew.shift N))) ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’
      (Rew.shift (Rew.shift (Rew.shift N))) &1 &0) (by simp) hz
  refine Hyp.conv (φ := ∃¹ ∃¹ seqP θ (fun j => (Rew.bShift (Rew.bShift (Rew.shift (Rew.shift (Rew.shift (ps j))))))) (Rew.bShift (Rew.bShift (Rew.shift (Rew.shift (Rew.shift N))))) #1 #0) (by simp) ?_
  exact Hyp.exI ‘&2 * (!!(Rew.shift (Rew.shift (Rew.shift b))) + 1)’ (Hyp.exI &0 (Hyp.conv (by simp) hz'.andR.andR.andR))


end StepP2

end PCNPStep2.CU
