import Audit.PABetaRd
import Audit.PinnedAcc

/-! # evaluation of pinned codes inside PA (graph introduction), and correctness of `PairE` (cPair). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)

namespace PCNPStep2.CU
open PCNPStep2.Pin

/-- `code c` holds at output `y` and inputs `v` (the `codeAux` graph under term substitution). -/
def EvF {k : ℕ} (c : Code k) (y : SyntacticTerm ℒₒᵣ) (v : Fin k → SyntacticTerm ℒₒᵣ) : Proposition ℒₒᵣ :=
  Rew.bind ![] (y :> v) ▹ codeAux c

lemma EvF_code {k : ℕ} (c : Code k) (y : SyntacticTerm ℒₒᵣ) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    (Rew.embSubsts (y :> v) ▹ Arithmetic.code c : Proposition ℒₒᵣ) = EvF c y v := embSubsts_code c _

/-- n-ary ∃-introduction for an existential closure under a free-variable substitution. -/
theorem hyp_exsClosure_intro {T : ArithmeticTheory} {X : Type*} {H : Finset (Proposition ℒₒᵣ)} :
    ∀ {n : ℕ} (φ : Semiformula ℒₒᵣ X n) (τ : X → SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ),
    Hyp T H (Rew.bind w τ ▹ φ) → Hyp T H (Rew.bind ![] τ ▹ (∃¹* φ : Semiformula ℒₒᵣ X 0))
  | 0, φ, τ, w, h => by
    have : w = ![] := funext fun i => i.elim0
    subst this; simpa using h
  | n + 1, φ, τ, w, h => by
    refine hyp_exsClosure_intro (∃¹ φ) τ (fun i => w i.succ) ?_
    rw [Rewriting.app_exs]
    refine Hyp.exI (w 0) ?_
    rw [subst_q_bind]
    have e : (w 0 :> fun i => w i.succ) = w := funext fun i => by cases i using Fin.cases <;> simp
    rw [e]; exact h

theorem Hyp.conjI {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} : ∀ {n : ℕ} (ψ : Fin n → Proposition ℒₒᵣ),
    (∀ i, Hyp T H (ψ i)) → Hyp T H (Matrix.conj ψ)
  | 0, ψ, _ => by simpa using (Hyp.verum : Hyp T H ⊤)
  | n + 1, ψ, h => by
    change Hyp T H (ψ 0 ⋏ Matrix.conj (Matrix.vecTail ψ))
    exact Hyp.andI (h 0) (Hyp.conjI (Matrix.vecTail ψ) (fun i => h i.succ))

section Ev
variable {H : Finset (Proposition ℒₒᵣ)} {k : ℕ}

theorem ev_zero (v : Fin k → SyntacticTerm ℒₒᵣ) : Hyp PAm H (EvF (Code.zero k) ‘0’ v) :=
  Hyp.conv (by simp [EvF, codeAux]) (PA_eq_refl_syn ‘0’)

theorem ev_one (v : Fin k → SyntacticTerm ℒₒᵣ) : Hyp PAm H (EvF (Code.one k) ‘1’ v) :=
  Hyp.conv (by simp [EvF, codeAux]) (PA_eq_refl_syn ‘1’)

theorem ev_proj (v : Fin k → SyntacticTerm ℒₒᵣ) (i : Fin k) : Hyp PAm H (EvF (Code.proj i) (v i) v) :=
  Hyp.conv (by simp [EvF, codeAux]) (PA_eq_refl_syn (v i))

theorem ev_add {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ} (i j : Fin k)
    (e : Hyp PAm H “!!y = !!(v i) + !!(v j)”) : Hyp PAm H (EvF (Code.add i j) y v) :=
  Hyp.conv (by simp [EvF, codeAux]) e

theorem ev_mul {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ} (i j : Fin k)
    (e : Hyp PAm H “!!y = !!(v i) * !!(v j)”) : Hyp PAm H (EvF (Code.mul i j) y v) :=
  Hyp.conv (by simp [EvF, codeAux]) e

theorem ev_lt_t {v : Fin k → SyntacticTerm ℒₒᵣ} (i j : Fin k) (h : Hyp PAm H “!!(v i) < !!(v j)”) :
    Hyp PAm H (EvF (Code.lt i j) ‘1’ v) :=
  Hyp.conv (by simp [EvF, codeAux]) (Hyp.orIL (Hyp.andI h (PA_eq_refl_syn ‘1’)) :
    Hyp PAm H ((“!!(v i) < !!(v j)” ⋏ “1 = 1”) ⋎ (∼“!!(v i) < !!(v j)” ⋏ “1 = 0”)))

theorem ev_lt_f {v : Fin k → SyntacticTerm ℒₒᵣ} (i j : Fin k) (h : Hyp PAm H (∼“!!(v i) < !!(v j)”)) :
    Hyp PAm H (EvF (Code.lt i j) ‘0’ v) :=
  Hyp.conv (by simp [EvF, codeAux]) (Hyp.orIR (Hyp.andI h (PA_eq_refl_syn ‘0’)) :
    Hyp PAm H ((“!!(v i) < !!(v j)” ⋏ “0 = 1”) ⋎ (∼“!!(v i) < !!(v j)” ⋏ “0 = 0”)))

theorem ev_eq_t {v : Fin k → SyntacticTerm ℒₒᵣ} (i j : Fin k) (h : Hyp PAm H “!!(v i) = !!(v j)”) :
    Hyp PAm H (EvF (Code.equal i j) ‘1’ v) :=
  Hyp.conv (by simp [EvF, codeAux]) (Hyp.orIL (Hyp.andI h (PA_eq_refl_syn ‘1’)) :
    Hyp PAm H ((“!!(v i) = !!(v j)” ⋏ “1 = 1”) ⋎ (∼“!!(v i) = !!(v j)” ⋏ “1 = 0”)))

theorem ev_eq_f {v : Fin k → SyntacticTerm ℒₒᵣ} (i j : Fin k) (h : Hyp PAm H (∼“!!(v i) = !!(v j)”)) :
    Hyp PAm H (EvF (Code.equal i j) ‘0’ v) :=
  Hyp.conv (by simp [EvF, codeAux]) (Hyp.orIR (Hyp.andI h (PA_eq_refl_syn ‘0’)) :
    Hyp PAm H ((“!!(v i) = !!(v j)” ⋏ “0 = 1”) ⋎ (∼“!!(v i) = !!(v j)” ⋏ “0 = 0”)))

/-- composition: intermediate values `u i`. -/
theorem ev_comp {n : ℕ} (c : Code n) (d : Fin n → Code k) {v : Fin k → SyntacticTerm ℒₒᵣ}
    {y : SyntacticTerm ℒₒᵣ} (u : Fin n → SyntacticTerm ℒₒᵣ)
    (hd : ∀ i, Hyp PAm H (EvF (d i) (u i) v)) (hc : Hyp PAm H (EvF c y u)) : Hyp PAm H (EvF (Code.comp c d) y v) := by
  unfold EvF; simp only [codeAux]
  refine hyp_exsClosure_intro _ _ u ?_
  simp only [LogicalConnective.HomClass.map_and, Matrix.hom_conj₂, comp_A, comp_B]
  refine Hyp.andI (by simpa [EvF] using hc) (Hyp.conjI _ (fun i => by simpa [EvF] using hd i))

theorem ev_comp2 (c : Code 2) (d e : Code k) {v : Fin k → SyntacticTerm ℒₒᵣ} {y a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (EvF d a v)) (he : Hyp PAm H (EvF e b v)) (hc : Hyp PAm H (EvF c y ![a, b])) :
    Hyp PAm H (EvF (comp2 c d e) y v) :=
  ev_comp c ![d, e] ![a, b] (fun i => by fin_cases i <;> simpa) hc

theorem ev_cAdd {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {y a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (EvF d a v)) (he : Hyp PAm H (EvF e b v)) (q : Hyp PAm H “!!y = !!a + !!b”) :
    Hyp PAm H (EvF (cAdd d e) y v) := ev_comp2 _ d e hd he (ev_add 0 1 (by simpa using q))

theorem ev_cMul {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {y a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (EvF d a v)) (he : Hyp PAm H (EvF e b v)) (q : Hyp PAm H “!!y = !!a * !!b”) :
    Hyp PAm H (EvF (cMul d e) y v) := ev_comp2 _ d e hd he (ev_mul 0 1 (by simpa using q))

theorem ev_cLt_t {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (EvF d a v)) (he : Hyp PAm H (EvF e b v)) (h : Hyp PAm H “!!a < !!b”) :
    Hyp PAm H (EvF (cLt d e) ‘1’ v) := ev_comp2 _ d e hd he (ev_lt_t 0 1 (by simpa using h))

theorem ev_cLt_f {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (EvF d a v)) (he : Hyp PAm H (EvF e b v)) (h : Hyp PAm H (∼“!!a < !!b”)) :
    Hyp PAm H (EvF (cLt d e) ‘0’ v) := ev_comp2 _ d e hd he (ev_lt_f 0 1 (by simpa using h))

theorem ev_cEq_t {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (EvF d a v)) (he : Hyp PAm H (EvF e b v)) (h : Hyp PAm H “!!a = !!b”) :
    Hyp PAm H (EvF (cEq d e) ‘1’ v) := ev_comp2 _ d e hd he (ev_eq_t 0 1 (by simpa using h))

theorem ev_cEq_f {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (EvF d a v)) (he : Hyp PAm H (EvF e b v)) (h : Hyp PAm H (∼“!!a = !!b”)) :
    Hyp PAm H (EvF (cEq d e) ‘0’ v) := ev_comp2 _ d e hd he (ev_eq_f 0 1 (by simpa using h))

/-- `ifz` with test value `0`: the first branch. -/
theorem ev_cIfz_z {a b c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {yb yc : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (EvF a ‘0’ v)) (hb : Hyp PAm H (EvF b yb v)) (hc : Hyp PAm H (EvF c yc v)) :
    Hyp PAm H (EvF (cIfz a b c) yb v) := by
  refine ev_cAdd (a := ‘1 * !!yb’) (b := ‘0 * !!yc’)
    (ev_cMul (ev_cEq_t ha (ev_zero v) (PA_eq_refl_syn ‘0’)) hb (PA_eq_refl_syn _))
    (ev_cMul (ev_cLt_f (ev_zero v) ha (PA_lt_irrefl_syn ‘0’)) hc (PA_eq_refl_syn _)) ?_
  exact PA_eq_symm_syn (PA_eq_trans_syn (PA_add_congr_syn (PA_one_mul_syn yb) (PA_zero_mul_syn yc)) (PA_add_zero_syn yb))

/-- `ifz` with positive test value: the second branch. -/
theorem ev_cIfz_p {a b c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {t yb yc : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (EvF a t v)) (hp : Hyp PAm H “0 < !!t”) (hb : Hyp PAm H (EvF b yb v)) (hc : Hyp PAm H (EvF c yc v)) :
    Hyp PAm H (EvF (cIfz a b c) yc v) := by
  have hne : Hyp PAm H (∼“!!t = 0”) :=
    Hyp.notI (Hyp.intro_use (fun e => PA_lt_irrefl_eq (PA_eq_symm_syn e) (Hyp.wkAs' hp e)))
  refine ev_cAdd (a := ‘0 * !!yb’) (b := ‘1 * !!yc’)
    (ev_cMul (ev_cEq_f ha (ev_zero v) hne) hb (PA_eq_refl_syn _))
    (ev_cMul (ev_cLt_t (ev_zero v) ha hp) hc (PA_eq_refl_syn _)) ?_
  exact PA_eq_symm_syn (PA_eq_trans_syn (PA_add_congr_syn (PA_zero_mul_syn yb) (PA_one_mul_syn yc)) (PA_zero_add_syn yc))

/-- `rfind` introduction: a zero at `y`, and value `1` at every `z < y`. -/
theorem ev_rfind (c : Code (k + 1)) {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ}
    (h0 : Hyp PAm H (EvF c ‘0’ (y :> v)))
    (hall : Hyp PAm (H.image Rewriting.shift) (“&0 < !!(Rew.shift y)” 🡒
      EvF c ‘1’ (&0 :> fun i => Rew.shift (v i)))) :
    Hyp PAm H (EvF (Code.rfind c) y v) := by
  unfold EvF; simp only [codeAux, LogicalConnective.HomClass.map_and]
  refine Hyp.andI ?_ ?_
  · rw [rfind_A]; simpa [EvF, zt] using h0
  · simp only [Rewriting.smul_ball, ball, Rewriting.app_all]
    refine Hyp.allI ?_
    rw [free_q_bind]
    simp only [LogicalConnective.HomClass.map_imply, Rewriting.app_exs]
    refine Hyp.impI (Hyp.intro_use (fun l0 => ?_))
    have l := Hyp.conv (ψ := “&0 < !!(Rew.shift y)”) (by simp) l0
    have hc := (Hyp.wkAs' hall l0).mp l
    refine Hyp.exI ‘1’ ?_
    simp only [Rewriting.subst, subst_q_bind', LogicalConnective.HomClass.map_and, neg_part]
    rw [rfind_B]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ]
    refine Hyp.andI ?_ (by simpa [EvF] using hc)
    exact Hyp.conv (φ := ∼“1 = 0”) (by simp) (Hyp.notI (Hyp.intro_use (fun e => PA_lt_irrefl_eq (PA_eq_symm_syn e) (Hyp.wkAs' PA_zero_lt_one_syn e))))

lemma bind_codeAux_eq (c : Code k) (τ : Fin (k + 1) → SyntacticTerm ℒₒᵣ) :
    (Rew.bind τ (fun x => &x) ▹ (Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (k + 1)) ![] (fun i => (#i : Semiterm ℒₒᵣ ℕ (k + 1))) ▹
      codeAux c) : Proposition ℒₒᵣ) = Rew.bind ![] τ ▹ codeAux c := by
  rw [app_bind_bind]; simp

/-- Leibniz congruence of the code graph in all its places (output and inputs), via `hyp_leib`. -/
theorem ev_congr_all (c : Code k) {τ1 τ2 : Fin (k + 1) → SyntacticTerm ℒₒᵣ} (he : ∀ i, Hyp PAm H “!!(τ1 i) = !!(τ2 i)”)
    (h : Hyp PAm H (Rew.bind ![] τ1 ▹ codeAux c)) : Hyp PAm H (Rew.bind ![] τ2 ▹ codeAux c) := by
  rw [← bind_codeAux_eq] at h ⊢
  exact hyp_leib (T := PAm) (fun _ h => h) _ τ1 τ2 _ he h

theorem ev_congr (c : Code k) {y y' : SyntacticTerm ℒₒᵣ} {v v' : Fin k → SyntacticTerm ℒₒᵣ}
    (ey : Hyp PAm H “!!y = !!y'”) (ev : ∀ i, Hyp PAm H “!!(v i) = !!(v' i)”) (h : Hyp PAm H (EvF c y v)) :
    Hyp PAm H (EvF c y' v') :=
  ev_congr_all c (τ1 := y :> v) (τ2 := y' :> v') (fun i => by
    cases i using Fin.cases with
    | zero => simpa using ey
    | succ j => simpa using ev j) h

lemma shift_EvF (c : Code k) (y : SyntacticTerm ℒₒᵣ) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (EvF c y v) = EvF c (Rew.shift y) (fun i => Rew.shift (v i)) := by
  unfold EvF; rw [shift_bind0]
  have : (fun x => Rew.shift ((y :> v) x)) = (Rew.shift y :> fun i => Rew.shift (v i)) :=
    funext fun i => by cases i using Fin.cases <;> simp
  rw [this]

theorem ev_shift {c : Code k} {y : SyntacticTerm ℒₒᵣ} {v : Fin k → SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (EvF c y v)) :
    Hyp PAm (H.image Rewriting.shift) (EvF c (Rew.shift y) (fun i => Rew.shift (v i))) := by
  rw [← shift_EvF]; exact Hyp.shift h

theorem ev_lift {d : Code k} {y z : SyntacticTerm ℒₒᵣ} {v : Fin k → SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (EvF d y v)) :
    Hyp PAm H (EvF (lift d) y (z :> v)) :=
  ev_comp d _ v (fun i => by simpa using ev_proj (z :> v) i.succ) h

/-- `a - b` when `A = D + B`. -/
theorem ev_cSub {a b : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A B D : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (EvF a A v)) (hb : Hyp PAm H (EvF b B v)) (e : Hyp PAm H “!!A = !!D + !!B”) :
    Hyp PAm H (EvF (cSub a b) D v) := by
  refine ev_rfind _ ?_ ?_
  · refine ev_cLt_f (a := ‘!!D + !!B’) (ev_cAdd (by simpa using ev_proj (D :> v) 0) (ev_lift hb) (PA_eq_refl_syn _))
      (ev_lift ha) ?_
    exact Hyp.notI (Hyp.intro_use (fun l => PA_lt_irrefl_eq (PA_eq_symm_syn (Hyp.wkAs' e l)) l))
  · refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have ha' := Hyp.wkAs' (ev_shift ha) l
    have hb' := Hyp.wkAs' (ev_shift hb) l
    have e' := Hyp.wkAs' (Hyp.conv (ψ := “!!(Rew.shift A) = !!(Rew.shift D) + !!(Rew.shift B)”) (by simp) (Hyp.shift e)) l
    refine ev_cLt_t (a := ‘&0 + !!(Rew.shift B)’) (ev_cAdd (by simpa using ev_proj (&0 :> fun i => Rew.shift (v i)) 0)
      (ev_lift hb') (PA_eq_refl_syn _)) (ev_lift ha') ?_
    exact PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn e') (PA_add_lt_add_syn _ l)

theorem PA_ne_one_zero : Hyp PAm H (∼“1 = 0”) :=
  Hyp.notI (Hyp.intro_use (fun e => PA_lt_irrefl_eq (PA_eq_symm_syn e) (Hyp.wkAs' PA_zero_lt_one_syn e)))

/-- `Nat.sqrt A = s` when `s·s ≤ A < (s+1)(s+1)`. -/
theorem ev_cSqrt {a : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A s : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (EvF a A v)) (h1 : Hyp PAm H (le ‘!!s * !!s’ A)) (h2 : Hyp PAm H “!!A < (!!s + 1) * (!!s + 1)”) :
    Hyp PAm H (EvF (cSqrt a) s v) := by
  refine ev_rfind _ ?_ ?_
  · have p0 := (by simpa using ev_proj (s :> v) 0 : Hyp PAm H (EvF (Code.proj 0) s (s :> v)))
    have q := ev_cAdd (y := ‘!!s + 1’) p0 (ev_one (s :> v)) (PA_eq_refl_syn _)
    exact ev_cEq_f (ev_cLt_t (ev_lift ha) (ev_cMul q q (PA_eq_refl_syn _)) h2) (ev_zero _) PA_ne_one_zero
  · refine Hyp.impI (Hyp.intro_use (fun l => ?_))
    have ha' := Hyp.wkAs' (ev_shift ha) l
    have h1' := Hyp.wkAs' (Hyp.conv (ψ := le ‘!!(Rew.shift s) * !!(Rew.shift s)’ (Rew.shift A)) (by simp [le]) (Hyp.shift h1)) l
    have p0 := (by simpa using ev_proj (H := insert “&0 < !!(Rew.shift s)” (H.image Rewriting.shift)) (&0 :> fun i => Rew.shift (v i)) 0 :
      Hyp PAm (insert “&0 < !!(Rew.shift s)” (H.image Rewriting.shift)) (EvF (Code.proj 0) &0 (&0 :> fun i => Rew.shift (v i))))
    have q := ev_cAdd (y := ‘&0 + 1’) p0 (ev_one _) (PA_eq_refl_syn _)
    -- (z+1)(z+1) ≤ s·s ≤ A
    have lz : Hyp PAm _ (le ‘&0 + 1’ (Rew.shift s)) := PA_succ_le_syn l
    have m1 := PA_mul_le_mul_syn ‘&0 + 1’ lz
    have m2 := PA_mul_le_mul_syn (Rew.shift s) lz
    have m2' := PA_le_congr_syn (PA_mul_comm_syn _ _) (PA_eq_refl_syn _) m2
    have hle := PA_le_trans_syn (PA_le_trans_syn m1 m2') h1'
    have nl : Hyp PAm _ (∼“!!(Rew.shift A) < (&0 + 1) * (&0 + 1)”) :=
      Hyp.notI (Hyp.intro_use (fun l' => PA_lt_irrefl_eq (PA_eq_refl_syn _) (PA_lt_of_lt_of_le_syn l' (Hyp.wkAs' hle l'))))
    exact ev_cEq_t (ev_cLt_f (ev_lift ha') (ev_cMul q q (PA_eq_refl_syn _)) nl) (ev_zero _) (PA_eq_refl_syn _)

/-- truncated `a - b = 0` when `A ≤ B`. -/
theorem ev_cSub_zero {a b : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A B : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (EvF a A v)) (hb : Hyp PAm H (EvF b B v)) (h : Hyp PAm H (le A B)) :
    Hyp PAm H (EvF (cSub a b) ‘0’ v) := by
  refine ev_rfind _ ?_ ?_
  · have p0 : Hyp PAm H (EvF (Code.proj 0) ‘0’ (‘0’ :> v)) := by simpa using ev_proj (H := H) (‘0’ :> v) 0
    refine ev_cLt_f (a := ‘0 + !!B’) (ev_cAdd p0 (ev_lift hb) (PA_eq_refl_syn _)) (ev_lift ha) ?_
    refine Hyp.notI (Hyp.intro_use (fun l => ?_))
    have l' := PA_lt_congr_syn (PA_zero_add_syn B) (PA_eq_refl_syn _) l
    exact PA_lt_irrefl_eq (PA_eq_refl_syn _) (PA_lt_of_lt_of_le_syn l' (Hyp.wkAs' h l))
  · exact Hyp.impI (Hyp.intro_use (fun l => Hyp.absurd (Hyp.conv (ψ := “&0 < 0”) (by simp) l) (PA_not_lt_zero_syn _)))

end Ev

section Unpair
variable {H : Finset (Proposition ℒₒᵣ)}

theorem PA_add_lt_add_left_syn {t u : SyntacticTerm ℒₒᵣ} (v : SyntacticTerm ℒₒᵣ) (l : Hyp PAm H “!!t < !!u”) :
    Hyp PAm H “!!v + !!t < !!v + !!u” := PA_lt_congr_syn (PA_add_comm_syn _ _) (PA_add_comm_syn _ _) (PA_add_lt_add_syn v l)

/-- `(b+1)(b+1) = (b·b + b) + (b+1)`. -/
theorem PA_sq_succ_syn (b : SyntacticTerm ℒₒᵣ) : Hyp PAm H “(!!b + 1) * (!!b + 1) = (!!b * !!b + !!b) + (!!b + 1)” := by
  have d1 := PA_distr_syn (H := H) ‘!!b + 1’ b ‘1’   -- (b+1)(b+1) = (b+1)b + (b+1)1
  have e1 : Hyp PAm H “(!!b + 1) * !!b = !!b * !!b + !!b” :=
    PA_eq_trans_syn (PA_mul_comm_syn _ _) (PA_eq_trans_syn (PA_distr_syn b b ‘1’)
      (PA_add_congr_syn (PA_eq_refl_syn _) (PA_mul_one_syn b)))
  exact PA_eq_trans_syn d1 (PA_add_congr_syn e1 (PA_mul_one_syn _))

theorem PA_le_of_not_lt_syn {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (∼“!!a < !!b”)) : Hyp PAm H (le b a) := by
  refine Hyp.orE (PA_lt_tri_syn a b) (Hyp.absurd (Hyp.hyp (Finset.mem_insert_self _ _)) (h.wk (Finset.subset_insert _ _))) ?_
  refine Hyp.orE (Hyp.hyp (Finset.mem_insert_self _ _)) ?_ (Hyp.orIR (Hyp.hyp (Finset.mem_insert_self _ _)))
  exact Hyp.orIL (PA_eq_symm_syn (Hyp.hyp (Finset.mem_insert_self _ _)))

/-- `√z` and `z - √z·√z` as codes on one input. -/
abbrev sqC : Code 1 := cSqrt (Code.proj 0)
abbrev dC : Code 1 := cSub (Code.proj 0) (cMul sqC sqC)

lemma U1E_code : Ex.U1E.code = cIfz (cLt dC sqC) sqC dC := rfl
lemma U2E_code : Ex.U2E.code = cIfz (cLt dC sqC) (cSub dC sqC) sqC := rfl

/-- the shared sub-evaluations for an input `z` with `√z = s` and `z - s·s = D`. -/
theorem ev_unpair_parts {z s D : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (le ‘!!s * !!s’ z))
    (h2 : Hyp PAm H “!!z < (!!s + 1) * (!!s + 1)”) (e : Hyp PAm H “!!z = !!D + !!s * !!s”) :
    Hyp PAm H (EvF sqC s ![z]) ∧ Hyp PAm H (EvF dC D ![z]) := by
  have p0 : Hyp PAm H (EvF (Code.proj 0) z ![z]) := by simpa using ev_proj ![z] 0
  have sq := ev_cSqrt p0 h1 h2
  exact ⟨sq, ev_cSub p0 (ev_cMul sq sq (PA_eq_refl_syn _)) e⟩

/-- **cUnpair, first case** (`a < b`, input `b·b + a`): `U1 = a`, `U2 = b`. -/
theorem PA_unpair_lt {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H “!!a < !!b”) :
    Hyp PAm H (EvF Ex.U1E.code a ![‘!!b * !!b + !!a’]) ∧ Hyp PAm H (EvF Ex.U2E.code b ![‘!!b * !!b + !!a’]) := by
  have h1 : Hyp PAm H (le ‘!!b * !!b’ ‘!!b * !!b + !!a’) := PA_le_add_syn _ _
  have h2 : Hyp PAm H “!!b * !!b + !!a < (!!b + 1) * (!!b + 1)” :=
    PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn (PA_sq_succ_syn b))
      (PA_lt_of_lt_of_le_syn (PA_add_lt_add_left_syn _ h) (PA_le_add_syn _ _))
  obtain ⟨sq, sb⟩ := ev_unpair_parts (D := a) h1 h2 (PA_add_comm_syn _ _)
  have tl := ev_cLt_t sb sq h
  rw [U1E_code, U2E_code]
  exact ⟨ev_cIfz_p tl PA_zero_lt_one_syn sq sb, ev_cIfz_p (yb := ‘0’) tl PA_zero_lt_one_syn (ev_cSub_zero sb sq (Hyp.orIR h)) sq⟩

/-- **cUnpair, second case** (`¬ a < b`, input `a·a + a + b`): `U1 = a`, `U2 = b`. -/
theorem PA_unpair_ge {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (∼“!!a < !!b”)) :
    Hyp PAm H (EvF Ex.U1E.code a ![‘(!!a * !!a + !!a) + !!b’]) ∧
    Hyp PAm H (EvF Ex.U2E.code b ![‘(!!a * !!a + !!a) + !!b’]) := by
  have hba := PA_le_of_not_lt_syn h
  have h1 : Hyp PAm H (le ‘!!a * !!a’ ‘(!!a * !!a + !!a) + !!b’) := PA_le_trans_syn (PA_le_add_syn _ _) (PA_le_add_syn _ _)
  have h2 : Hyp PAm H “(!!a * !!a + !!a) + !!b < (!!a + 1) * (!!a + 1)” :=
    PA_lt_congr_syn (PA_eq_refl_syn _) (PA_eq_symm_syn (PA_sq_succ_syn a))
      (PA_add_lt_add_left_syn _ (PA_lt_of_le_of_lt_syn hba (PA_lt_add_pos_syn PA_zero_lt_one_syn)))
  have e : Hyp PAm H “(!!a * !!a + !!a) + !!b = (!!a + !!b) + !!a * !!a” :=
    PA_eq_trans_syn (PA_add_assoc_syn _ _ _) (PA_add_comm_syn _ _)
  obtain ⟨sq, sb⟩ := ev_unpair_parts (D := ‘!!a + !!b’) h1 h2 e
  have nl : Hyp PAm H (∼“!!a + !!b < !!a”) :=
    Hyp.notI (Hyp.intro_use (fun l => PA_lt_irrefl_eq (PA_eq_refl_syn _) (PA_lt_of_lt_of_le_syn l (PA_le_add_syn _ _))))
  have tl := ev_cLt_f sb sq nl
  rw [U1E_code, U2E_code]
  exact ⟨ev_cIfz_z tl sq sb, ev_cIfz_z tl (ev_cSub sb sq (PA_add_comm_syn _ _)) sq⟩

end Unpair

/-! ### `cPair` = `PairE.code` -/

section Pair
variable {H : Finset (Proposition ℒₒᵣ)}

/-- `a < b` ⊢ `code PairE (b·b + a; a, b)`. -/
theorem PA_pair_lt {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H “!!a < !!b”) :
    Hyp PAm H (EvF Ex.PairE.code ‘!!b * !!b + !!a’ ![a, b]) := by
  have p0 : Hyp PAm H (EvF (Code.proj 0) a ![a, b]) := by simpa using ev_proj ![a, b] 0
  have p1 : Hyp PAm H (EvF (Code.proj 1) b ![a, b]) := by simpa using ev_proj ![a, b] 1
  refine ev_cIfz_p (t := ‘1’) (yb := ‘(!!a * !!a + !!a) + !!b’) (ev_cLt_t p0 p1 h) PA_zero_lt_one_syn ?_ ?_
  · exact ev_cAdd (ev_cAdd (ev_cMul p0 p0 (PA_eq_refl_syn _)) p0 (PA_eq_refl_syn _)) p1 (PA_eq_refl_syn _)
  · exact ev_cAdd (ev_cMul p1 p1 (PA_eq_refl_syn _)) p0 (PA_eq_refl_syn _)

/-- `¬ a < b` ⊢ `code PairE (a·a + a + b; a, b)`. -/
theorem PA_pair_ge {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (∼“!!a < !!b”)) :
    Hyp PAm H (EvF Ex.PairE.code ‘(!!a * !!a + !!a) + !!b’ ![a, b]) := by
  have p0 : Hyp PAm H (EvF (Code.proj 0) a ![a, b]) := by simpa using ev_proj ![a, b] 0
  have p1 : Hyp PAm H (EvF (Code.proj 1) b ![a, b]) := by simpa using ev_proj ![a, b] 1
  refine ev_cIfz_z (yc := ‘!!b * !!b + !!a’) (ev_cLt_f p0 p1 h) ?_ ?_
  · exact ev_cAdd (ev_cAdd (ev_cMul p0 p0 (PA_eq_refl_syn _)) p0 (PA_eq_refl_syn _)) p1 (PA_eq_refl_syn _)
  · exact ev_cAdd (ev_cMul p1 p1 (PA_eq_refl_syn _)) p0 (PA_eq_refl_syn _)

/-- **cPair correctness** (𝗣𝗔⁻, LK2): `code PairE (y; a, b)` holds exactly for the Cantor-style value
`y = if a < b then b·b + a else a·a + a + b`: existence in both cases, and every output is that value. -/
theorem PA_pair_graph {a b y : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (EvF Ex.PairE.code y ![a, b])) :
    Hyp PAm H ((“!!a < !!b” ⋏ “!!y = !!b * !!b + !!a”) ⋎ (∼“!!a < !!b” ⋏ “!!y = (!!a * !!a + !!a) + !!b”)) := by
  refine Hyp.cases “!!a < !!b” ?_ ?_
  · refine Hyp.intro_use (fun l => Hyp.orIL (Hyp.andI l ?_))
    exact code_uniq_syn Ex.PairE.code y _ ![a, b] ![a, b] (fun j => PA_eq_refl_syn _)
      (by rw [EvF_code]; exact Hyp.wkAs' h l) (by rw [EvF_code]; exact PA_pair_lt l)
  · refine Hyp.intro_use (fun l => Hyp.orIR (Hyp.andI l ?_))
    exact code_uniq_syn Ex.PairE.code y _ ![a, b] ![a, b] (fun j => PA_eq_refl_syn _)
      (by rw [EvF_code]; exact Hyp.wkAs' h l) (by rw [EvF_code]; exact PA_pair_ge l)

/-- totality of `cPair` in 𝗣𝗔⁻, by cases on `a < b`. -/
theorem PA_pair_total (a b : SyntacticTerm ℒₒᵣ) :
    Hyp PAm H ((“!!a < !!b” ⋏ EvF Ex.PairE.code ‘!!b * !!b + !!a’ ![a, b]) ⋎
      (∼“!!a < !!b” ⋏ EvF Ex.PairE.code ‘(!!a * !!a + !!a) + !!b’ ![a, b])) := by
  refine Hyp.cases “!!a < !!b” ?_ ?_
  · exact Hyp.intro_use (fun l => Hyp.orIL (Hyp.andI l (PA_pair_lt l)))
  · exact Hyp.intro_use (fun l => Hyp.orIR (Hyp.andI l (PA_pair_ge l)))

end Pair

section UP
variable {H : Finset (Proposition ℒₒᵣ)}

/-- **cUnpair ∘ cPair** (𝗣𝗔⁻): from `code PairE (y; a, b)`, `code U1E (a; y)` and `code U2E (b; y)`. -/
theorem PA_unpair_pair {a b y : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (EvF Ex.PairE.code y ![a, b])) :
    Hyp PAm H (EvF Ex.U1E.code a ![y] ⋏ EvF Ex.U2E.code b ![y]) := by
  refine Hyp.orE (PA_pair_graph h) ?_ ?_
  · refine Hyp.intro_use (fun c => ?_)
    obtain ⟨u1, u2⟩ := PA_unpair_lt c.andL
    have ey : ∀ i, Hyp PAm _ “!!(![‘!!b * !!b + !!a’] i) = !!(![y] i)” := fun i => by
      fin_cases i; simpa using PA_eq_symm_syn c.andR
    exact Hyp.andI (ev_congr _ (PA_eq_refl_syn _) ey u1) (ev_congr _ (PA_eq_refl_syn _) ey u2)
  · refine Hyp.intro_use (fun c => ?_)
    obtain ⟨u1, u2⟩ := PA_unpair_ge c.andL
    have ey : ∀ i, Hyp PAm _ “!!(![‘(!!a * !!a + !!a) + !!b’] i) = !!(![y] i)” := fun i => by
      fin_cases i; simpa using PA_eq_symm_syn c.andR
    exact Hyp.andI (ev_congr _ (PA_eq_refl_syn _) ey u1) (ev_congr _ (PA_eq_refl_syn _) ey u2)

end UP

end PCNPStep2.CU
