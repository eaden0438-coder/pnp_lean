import Audit.Clone
/-! (3): toward eliminating hacc. Subformula property of cut-free LK (Foundation) for steps. -/
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable

namespace PCNPStep2

section Hacc

/-- a family of formulas closed under taking immediate sub-instances (the cut-free rule moves). -/
structure SubClosed {L : Language} (F : Proposition L → Prop) : Prop where
  and_l : ∀ φ ψ, F (φ ⋏ ψ) → F φ
  and_r : ∀ φ ψ, F (φ ⋏ ψ) → F ψ
  or_l : ∀ φ ψ, F (φ ⋎ ψ) → F φ
  or_r : ∀ φ ψ, F (φ ⋎ ψ) → F ψ
  all : ∀ φ : Semiproposition L 1, F (∀¹ φ) → F (Rewriting.free φ)
  exs : ∀ (φ : Semiproposition L 1) (t : SyntacticTerm L), F (∃¹ φ) → F (φ/[t])
  shift : ∀ φ, F φ → F (Rewriting.shift φ)

theorem mem_sing {L : Language} {a b : Proposition L} (h : a ∈ (⦃b⦄ : LK.Sequent L)) : a = b := by
  simpa using h

theorem mem_sing' {α : Type*} {a b : α} (h : a ∈ (⦃b⦄ : Multiset α)) : a = b := by
  simpa using h

/-- SUBFORMULA PROPERTY (for steps): in a cut-free derivation of Γ, every formula of every step's sequent lies
  in any sub-closed family containing Γ. -/
theorem stepOf_subClosed {L : Language} {F : Proposition L → Prop} (hF : SubClosed F)
    {Θ : LK.Sequent L} {s : ⊢ᴸᴷ¹ Θ} {Γ : LK.Sequent L} {d : ⊢ᴸᴷ¹ Γ} (h : StepOf s d)
    (hc : LK.Derivation.IsCutFree d) (hΓ : ∀ φ ∈ Γ, F φ) : ∀ φ ∈ Θ, F φ := by
  induction h with
  | refl => exact hΓ
  | cutL d e _ _ => exact absurd hc (LK.Derivation.IsCutFree.not_cut d e)
  | cutR d e _ _ => exact absurd hc (LK.Derivation.IsCutFree.not_cut d e)
  | contraction d _ ih =>
    refine ih (by simpa using hc) fun φ hφ => ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton] at hφ
    rcases hφ with h | h | h
    · exact hΓ φ (by simp [h])
    · rw [mem_sing h]; exact hΓ _ (by simp)
    · rw [mem_sing h]; exact hΓ _ (by simp)
  | weakening d _ ih =>
    exact ih (by simpa using hc) fun φ hφ => hΓ φ (by simp [hφ])
  | @or Γ' φ' ψ' d _ ih =>
    refine ih (by simpa using hc) fun φ hφ => ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton] at hφ
    rcases hφ with h | h | h
    · exact hΓ φ (by simp [h])
    · rw [mem_sing h]; exact hF.or_l φ' ψ' (hΓ _ (by simp))
    · rw [mem_sing h]; exact hF.or_r φ' ψ' (hΓ _ (by simp))
  | @andL Γ' φ' ψ' d e _ ih =>
    refine ih (by simp at hc; exact hc.1) fun φ hφ => ?_
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hφ
    rcases hφ with h | h
    · exact hΓ φ (by simp [h])
    · rw [mem_sing h]; exact hF.and_l φ' ψ' (hΓ _ (by simp))
  | @andR Γ' φ' ψ' d e _ ih =>
    refine ih (by simp at hc; exact hc.2) fun φ hφ => ?_
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hφ
    rcases hφ with h | h
    · exact hΓ φ (by simp [h])
    · rw [mem_sing h]; exact hF.and_r φ' ψ' (hΓ _ (by simp))
  | @all Γ' φ' d _ ih =>
    refine ih (by simpa using hc) fun φ hφ => ?_
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hφ
    rcases hφ with h | h
    · simp only [Rewriting.shifts, Multiset.mem_map] at h
      obtain ⟨ψ, hψ, rfl⟩ := h
      exact hF.shift _ (hΓ ψ (by simp [hψ]))
    · rw [mem_sing h]; exact hF.all φ' (hΓ _ (by simp))
  | @exs Γ' φ' t' d _ ih =>
    refine ih (by simpa using hc) fun φ hφ => ?_
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hφ
    rcases hφ with h | h
    · exact hΓ φ (by simp [h])
    · rw [mem_sing h]; exact hF.exs φ' t' (hΓ _ (by simp))


/-! ### the invariant: no ∃ whose body has the access-matrix top shape at the access-matrix complexity -/

/-- top shape of the access matrix P ⋏ ((∼A ⋎ S) ⋏ (∼S ⋎ A)). -/
def sigB {L : Language} {ξ : Type*} : {n : ℕ} → Semiformula L ξ n → Prop
  | _, .and _ (.and (.or _ _) (.or _ _)) => True
  | _, _ => False

/-- no ∃-subformula whose body has the access-matrix top shape and complexity c0. -/
def NoBad {L : Language} {ξ : Type*} (c0 : ℕ) : {n : ℕ} → Semiformula L ξ n → Prop
  | _, .and φ ψ => NoBad c0 φ ∧ NoBad c0 ψ
  | _, .or φ ψ => NoBad c0 φ ∧ NoBad c0 ψ
  | _, .all φ => NoBad c0 φ
  | _, .exs φ => ¬ (sigB φ ∧ φ.complexity = c0) ∧ NoBad c0 φ
  | _, _ => True

theorem sigB_rew {L : Language} {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ n₁) :
    sigB (ω ▹ φ) ↔ sigB φ := by
  rcases φ with _ | _ | _ | _ | ⟨a, b⟩ | _ | _ | _
  all_goals try (simp [sigB]; done)
  all_goals try rfl
  rcases b with _ | _ | _ | _ | ⟨c, d⟩ | _ | _ | _
  all_goals try rfl
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ <;> rcases d with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem noBad_rew {L : Language} {ξ₁ ξ₂ : Type*} (c0 : ℕ) {n₁ : ℕ} (φ : Semiformula L ξ₁ n₁) :
    ∀ {n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂), NoBad c0 (ω ▹ φ) ↔ NoBad c0 φ := by
  induction φ with
  | verum => intros; rfl
  | falsum => intros; rfl
  | rel => intros; rfl
  | nrel => intros; rfl
  | and φ ψ ihφ ihψ => intro n₂ ω; exact and_congr (ihφ ω) (ihψ ω)
  | or φ ψ ihφ ihψ => intro n₂ ω; exact and_congr (ihφ ω) (ihψ ω)
  | all φ ih => intro n₂ ω; exact ih ω.q
  | exs φ ih =>
    intro n₂ ω
    show (¬ (sigB (ω.q ▹ φ) ∧ (ω.q ▹ φ).complexity = c0) ∧ NoBad c0 (ω.q ▹ φ)) ↔ _
    rw [sigB_rew, Semiformula.complexity_rew, ih ω.q]
    rfl

theorem noBad_subClosed (c0 : ℕ) {L : Language} : SubClosed (NoBad (L := L) (ξ := ℕ) c0 (n := 0)) where
  and_l _ _ h := h.1
  and_r _ _ h := h.2
  or_l _ _ h := h.1
  or_r _ _ h := h.2
  all φ h := (noBad_rew c0 φ _).2 h
  exs φ t h := (noBad_rew c0 φ _).2 h.2
  shift φ h := (noBad_rew c0 φ _).2 h


theorem noBad_of_complexity {L : Language} {ξ : Type*} {c0 : ℕ} {n : ℕ} (φ : Semiformula L ξ n)
    (h : φ.complexity ≤ c0) : NoBad c0 φ := by
  induction φ with
  | verum => trivial
  | falsum => trivial
  | rel => trivial
  | nrel => trivial
  | and φ ψ ihφ ihψ =>
    have h' : max φ.complexity ψ.complexity + 1 ≤ c0 := h
    exact ⟨ihφ (by omega), ihψ (by omega)⟩
  | or φ ψ ihφ ihψ =>
    have h' : max φ.complexity ψ.complexity + 1 ≤ c0 := h
    exact ⟨ihφ (by omega), ihψ (by omega)⟩
  | all φ ih =>
    have h' : φ.complexity + 1 ≤ c0 := h
    exact ih (by omega)
  | exs φ ih =>
    have h' : φ.complexity + 1 ≤ c0 := h
    exact ⟨fun hh => by omega, ih (by omega)⟩

/-- the access matrix has the top shape. -/
theorem sigB_accessMatrix (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1) :
    sigB (accessMatrix P A S) := by
  simp only [accessMatrix, LogicalConnective.iff, Semiformula.imp_eq]
  exact trivial

/-- a step introducing ∃t over the access matrix (any rewriting of it) violates the invariant at
  c0 = complexity of the access matrix. -/
theorem not_noBad_access (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1) {n : ℕ}
    (ω : Rew ℒₒᵣ Empty 4 ℕ (n + 1)) :
    ¬ NoBad (accessMatrix P A S).complexity (∃¹ (ω ▹ accessMatrix P A S) : Semiformula ℒₒᵣ ℕ n) := by
  intro h
  exact h.1 ⟨(sigB_rew ω _).2 (sigB_accessMatrix P A S), Semiformula.complexity_rew ω _⟩

/-! ### the marking: every ∃-body ends in ⋏ ⊤ and every ∀-body in ⋎ ⊥ (semantically the identity) -/

def mark {L : Language} {ξ : Type*} : {n : ℕ} → Semiformula L ξ n → Semiformula L ξ n
  | _, .verum => .verum
  | _, .falsum => .falsum
  | _, .rel r v => .rel r v
  | _, .nrel r v => .nrel r v
  | _, .and φ ψ => .and (mark φ) (mark ψ)
  | _, .or φ ψ => .or (mark φ) (mark ψ)
  | _, .all φ => .all (.or (mark φ) .falsum)
  | _, .exs φ => .exs (.and (mark φ) .verum)

theorem noBad_mark {L : Language} {ξ : Type*} (c0 : ℕ) {n : ℕ} (φ : Semiformula L ξ n) :
    NoBad c0 (mark φ) ∧ NoBad c0 (∼mark φ) := by
  induction φ with
  | verum => exact ⟨trivial, trivial⟩
  | falsum => exact ⟨trivial, trivial⟩
  | rel => exact ⟨trivial, trivial⟩
  | nrel => exact ⟨trivial, trivial⟩
  | and φ ψ ihφ ihψ => exact ⟨⟨ihφ.1, ihψ.1⟩, ⟨ihφ.2, ihψ.2⟩⟩
  | or φ ψ ihφ ihψ => exact ⟨⟨ihφ.1, ihψ.1⟩, ⟨ihφ.2, ihψ.2⟩⟩
  | all φ ih => exact ⟨⟨ih.1, trivial⟩, ⟨fun h => h.1, ih.2, trivial⟩⟩
  | exs φ ih => exact ⟨⟨fun h => h.1, ih.1, trivial⟩, ⟨ih.2, trivial⟩⟩

theorem eval_mark {L : Language} {ξ : Type*} {M : Type*} [s : Tarski.Structure L M] {n : ℕ}
    (φ : Semiformula L ξ n) : ∀ (e : Fin n → M) (ε : ξ → M),
    Semiformula.Eval (s := s) e ε (mark φ) ↔ Semiformula.Eval (s := s) e ε φ := by
  induction φ with
  | verum => intros; rfl
  | falsum => intros; rfl
  | rel => intros; rfl
  | nrel => intros; rfl
  | and φ ψ ihφ ihψ => intro e ε; exact and_congr (ihφ e ε) (ihψ e ε)
  | or φ ψ ihφ ihψ => intro e ε; exact or_congr (ihφ e ε) (ihψ e ε)
  | all φ ih =>
    intro e ε
    show (∀ x, Semiformula.Eval (s := s) (x :> e) ε (mark φ) ∨ False) ↔ ∀ x, Semiformula.Eval (s := s) (x :> e) ε φ
    simp [ih]
  | exs φ ih =>
    intro e ε
    show (∃ x, Semiformula.Eval (s := s) (x :> e) ε (mark φ) ∧ True) ↔ ∃ x, Semiformula.Eval (s := s) (x :> e) ε φ
    simp [ih]


/-! ### the concrete PA⁻ / EQ axioms: no ∃ with the access top shape at all (checked by `decide`) -/

def sigBb {L : Language} {ξ : Type*} : {n : ℕ} → Semiformula L ξ n → Bool
  | _, .and _ (.and (.or _ _) (.or _ _)) => true
  | _, _ => false

def noSig {L : Language} {ξ : Type*} : {n : ℕ} → Semiformula L ξ n → Bool
  | _, .and φ ψ => noSig φ && noSig ψ
  | _, .or φ ψ => noSig φ && noSig ψ
  | _, .all φ => noSig φ
  | _, .exs φ => !sigBb φ && noSig φ
  | _, _ => true

theorem sigB_of_sigBb {L : Language} {ξ : Type*} {n : ℕ} (φ : Semiformula L ξ n) (h : sigB φ) :
    sigBb φ = true := by
  rcases φ with _ | _ | _ | _ | ⟨a, b⟩ | _ | _ | _
  all_goals try exact absurd h id
  rcases b with _ | _ | _ | _ | ⟨c, d⟩ | _ | _ | _
  all_goals try exact absurd h id
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ <;> rcases d with _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | rfl | exact absurd h id

theorem noBad_of_noSig {L : Language} {ξ : Type*} (c0 : ℕ) {n : ℕ} (φ : Semiformula L ξ n)
    (h : noSig φ = true) : NoBad c0 φ := by
  induction φ with
  | verum => trivial
  | falsum => trivial
  | rel => trivial
  | nrel => trivial
  | and φ ψ ihφ ihψ =>
    have h' : (noSig φ && noSig ψ) = true := h
    simp only [Bool.and_eq_true] at h'; exact ⟨ihφ h'.1, ihψ h'.2⟩
  | or φ ψ ihφ ihψ =>
    have h' : (noSig φ && noSig ψ) = true := h
    simp only [Bool.and_eq_true] at h'; exact ⟨ihφ h'.1, ihψ h'.2⟩
  | all φ ih => exact ih h
  | exs φ ih =>
    have h' : (!sigBb φ && noSig φ) = true := h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h'
    refine ⟨fun hh => ?_, ih h'.2⟩
    have := sigB_of_sigBb φ hh.1; rw [h'.1] at this; exact absurd this (by decide)

theorem noSig_PAminus {σ : Sentence ℒₒᵣ} (h : σ ∈ 𝗣𝗔⁻) : noSig (∼σ) = true := by
  cases h with
  | equal φ hφ =>
    cases hφ with
    | refl => decide
    | symm => decide
    | trans => decide
    | funcExt f => cases f <;> decide
    | relExt r => cases r <;> decide
  | addZero => decide
  | addAssoc => decide
  | addComm => decide
  | addEqOfLt => decide
  | zeroLe => decide
  | zeroLtOne => decide
  | oneLeOfZeroLt => decide
  | addLtAdd => decide
  | mulZero => decide
  | mulOne => decide
  | mulAssoc => decide
  | mulComm => decide
  | mulLtMul => decide
  | distr => decide
  | ltIrrefl => decide
  | ltTrans => decide
  | ltTri => decide

/-! ### the marked induction axioms -/

theorem noBad_exClosure {L : Language} {ξ : Type*} (c0 : ℕ) :
    ∀ {k : ℕ} (Y : Semiformula L ξ k), NoBad c0 Y → ¬ sigB Y → NoBad c0 (∃¹* Y)
  | 0, _, h, _ => h
  | k + 1, Y, h, hs => noBad_exClosure c0 (k := k) (∃¹ Y) ⟨fun hh => hs hh.1, h⟩ (fun h => h)

theorem noBad_neg_succInd_mark (c0 : ℕ) (ψ : Semiformula ℒₒᵣ ℕ 1) :
    NoBad c0 (∼ succInd (mark ψ ⋏ ⊤)) ∧ ¬ sigB (∼ succInd (mark ψ ⋏ ⊤)) := by
  simp [succInd, Semiformula.imp_eq]
  exact ⟨⟨⟨(noBad_rew c0 _ _).2 (noBad_mark c0 ψ).1, trivial⟩,
    ⟨⟨(noBad_mark c0 ψ).2, trivial⟩, (noBad_rew c0 _ _).2 (noBad_mark c0 ψ).1, trivial⟩,
    fun h => h.1, (noBad_mark c0 ψ).2, trivial⟩, fun h => h⟩

theorem noBad_marked_axiom (c0 : ℕ) (ψ : Semiformula ℒₒᵣ ℕ 1) :
    NoBad c0 (∼(Rewriting.emb (Semiformula.univCl (succInd (mark ψ ⋏ ⊤))) : Proposition ℒₒᵣ)) := by
  have e : (Rewriting.emb (Semiformula.univCl (succInd (mark ψ ⋏ ⊤))) : Proposition ℒₒᵣ) =
      Semiformula.univCl' (succInd (mark ψ ⋏ ⊤)) := Semiformula.coe_univCl_eq_univCl' _
  rw [e, Semiformula.univCl', Semiformula.neg_allClosure]
  obtain ⟨h1, h2⟩ := noBad_neg_succInd_mark c0 ψ
  refine noBad_exClosure c0 _ ?_ ?_
  · rw [← LogicalConnective.HomClass.map_neg]; exact (noBad_rew c0 _ _).2 h1
  · rw [← LogicalConnective.HomClass.map_neg, sigB_rew]; exact h2

/-! ### the marked theory: PA⁻ plus induction on marked formulas; it proves every theorem of PA -/

def Tm : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ {σ | ∃ ψ : Semiformula ℒₒᵣ ℕ 1, σ = Semiformula.univCl (succInd (mark ψ ⋏ ⊤))}

theorem Tm_sub : Tm ⊆ 𝗣𝗔 := by
  rintro σ (h | ⟨ψ, rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨_, trivial, rfl⟩

instance : 𝗘𝗤 ℒₒᵣ ⪯ Tm :=
  Entailment.WeakerThan.ofSubset (fun φ h => Or.inl (IsPeanoMinusAxiom.equal φ h))

/-! ### B: syntactic translation PA → Tm -/

/-- φ' is a marked variant of φ (⋏ ⊤ / ⋎ ⊥ inserted anywhere). -/
inductive Rm {L : Language} {ξ : Type*} : {n : ℕ} → Semiformula L ξ n → Semiformula L ξ n → Prop
  | refl {n} (φ : Semiformula L ξ n) : Rm φ φ
  | and {n} {a a' b b' : Semiformula L ξ n} : Rm a a' → Rm b b' → Rm (a ⋏ b) (a' ⋏ b')
  | or {n} {a a' b b' : Semiformula L ξ n} : Rm a a' → Rm b b' → Rm (a ⋎ b) (a' ⋎ b')
  | all {n} {a a' : Semiformula L ξ (n + 1)} : Rm a a' → Rm (∀¹ a) (∀¹ a')
  | exs {n} {a a' : Semiformula L ξ (n + 1)} : Rm a a' → Rm (∃¹ a) (∃¹ a')
  | top {n} {a a' : Semiformula L ξ n} : Rm a a' → Rm a (a' ⋏ ⊤)
  | bot {n} {a a' : Semiformula L ξ n} : Rm a a' → Rm a (a' ⋎ ⊥)

theorem Rm.rew {L : Language} {ξ₁ ξ₂ : Type*} {n₁ : ℕ} {φ φ' : Semiformula L ξ₁ n₁} (h : Rm φ φ') :
    ∀ {n₂} (ω : Rew L ξ₁ n₁ ξ₂ n₂), Rm (ω ▹ φ) (ω ▹ φ') := by
  induction h with
  | refl φ => intros; exact Rm.refl _
  | and _ _ ih1 ih2 => intro _ ω; simp only [LogicalConnective.HomClass.map_and]; exact Rm.and (ih1 ω) (ih2 ω)
  | or _ _ ih1 ih2 => intro _ ω; simp only [LogicalConnective.HomClass.map_or]; exact Rm.or (ih1 ω) (ih2 ω)
  | all _ ih => intro _ ω; simp only [Rewriting.app_all]; exact Rm.all (ih ω.q)
  | exs _ ih => intro _ ω; simp only [Rewriting.app_exs]; exact Rm.exs (ih ω.q)
  | top _ ih => intro _ ω; simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_top]; exact Rm.top (ih ω)
  | bot _ ih => intro _ ω; simp only [LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_bot]; exact Rm.bot (ih ω)

theorem Rm.neg {L : Language} {ξ : Type*} {n : ℕ} {φ φ' : Semiformula L ξ n} (h : Rm φ φ') : Rm (∼φ) (∼φ') := by
  induction h with
  | refl φ => exact Rm.refl _
  | and _ _ ih1 ih2 => exact Rm.or ih1 ih2
  | or _ _ ih1 ih2 => exact Rm.and ih1 ih2
  | all _ ih => exact Rm.exs ih
  | exs _ ih => exact Rm.all ih
  | top _ ih => exact Rm.bot ih
  | bot _ ih => exact Rm.top ih

theorem rm_mark {L : Language} {ξ : Type*} {n : ℕ} (φ : Semiformula L ξ n) : Rm φ (mark φ) := by
  induction φ with
  | verum => exact Rm.refl _
  | falsum => exact Rm.refl _
  | rel => exact Rm.refl _
  | nrel => exact Rm.refl _
  | and _ _ ih1 ih2 => exact Rm.and ih1 ih2
  | or _ _ ih1 ih2 => exact Rm.or ih1 ih2
  | all _ ih => exact Rm.all (Rm.bot ih)
  | exs _ ih => exact Rm.exs (Rm.top ih)

open LK.Derivation in
/-- a marked variant is LK-equivalent: ⊢ φ', ∼φ (by induction on the complexity of φ'). -/
theorem Rm.deriv {L : Language} : ∀ (c : ℕ) {φ φ' : Proposition L}, φ'.complexity ≤ c → Rm φ φ' →
    Nonempty (⊢ᴸᴷ¹ ⦃φ', ∼φ⦄) := by
  intro c
  induction c with
  | zero =>
    intro φ φ' hc h
    cases h with
    | refl => exact ⟨LK.Derivation.eta _⟩
    | and _ _ => simp at hc
    | or _ _ => simp at hc
    | all _ => simp at hc
    | exs _ => simp at hc
    | top _ => simp at hc
    | bot _ => simp at hc
  | succ c ih =>
    intro φ φ' hc h
    cases h with
    | refl => exact ⟨LK.Derivation.eta _⟩
    | @and _ a a' b b' h1 h2 =>
      simp at hc
      obtain ⟨d1⟩ := ih hc.1 h1; obtain ⟨d2⟩ := ih hc.2 h2
      exact ⟨(LK.Derivation.or (Γ := ⦃a' ⋏ b'⦄) (φ := ∼a) (ψ := ∼b)
        (LK.Derivation.tensor (Γ := ⦃∼a⦄) (Δ := ⦃∼b⦄) (φ := a') (ψ := b')
          (Multiset.Traversal.atom _) (Multiset.Traversal.atom _)
          (d1.cast (by simp [add_comm])) (d2.cast (by simp [add_comm]))).cast).cast (by simp [add_comm])⟩
    | @or _ a a' b b' h1 h2 =>
      simp at hc
      obtain ⟨d1⟩ := ih hc.1 h1; obtain ⟨d2⟩ := ih hc.2 h2
      exact ⟨(LK.Derivation.or (Γ := ⦃∼a ⋏ ∼b⦄) (φ := a') (ψ := b')
        (LK.Derivation.tensor (Γ := ⦃a'⦄) (Δ := ⦃b'⦄) (φ := ∼a) (ψ := ∼b)
          (Multiset.Traversal.atom _) (Multiset.Traversal.atom _) d1 d2).cast).cast (by simp [add_comm])⟩
    | @all _ a a' h1 =>
      simp at hc
      obtain ⟨d⟩ := ih (φ := a.free) (φ' := a'.free) (by simpa using hc) (h1.rew _)
      exact ⟨(LK.Derivation.all (Γ := ⦃∃¹ ∼a⦄) (φ := a')
        ((LK.Derivation.exs (Γ := ⦃Rewriting.free a'⦄) (φ := ∼Rewriting.shift a) (t := &0)
          (d.cast (by simp))).cast (by simp; rw [add_comm]))).cast (by simp [add_comm])⟩
    | @exs _ a a' h1 =>
      simp at hc
      obtain ⟨d⟩ := ih (φ := a.free) (φ' := a'.free) (by simpa using hc) (h1.rew _)
      exact ⟨(LK.Derivation.all (Γ := ⦃∃¹ a'⦄) (φ := ∼a) (LK.Derivation.cast
        (LK.Derivation.exs (Γ := ⦃Rewriting.free (∼a)⦄) (φ := Rewriting.shift a') (t := &0)
          (d.cast (by simp [add_comm])))
        (by simp [add_comm]))).cast (by simp)⟩
    | @top _ _ a' h1 =>
      simp at hc
      obtain ⟨d⟩ := ih (by omega) h1
      exact ⟨(LK.Derivation.and (Γ := ⦃∼φ⦄) (φ := a') (ψ := ⊤) (d.cast (by simp [add_comm]))
        ((LK.Derivation.verum.weakening (φ := ∼φ)).cast (by simp [add_comm]))).cast (by simp [add_comm])⟩
    | @bot _ _ a' h1 =>
      simp at hc
      obtain ⟨d⟩ := ih (by omega) h1
      exact ⟨(LK.Derivation.or (Γ := ⦃∼φ⦄) (φ := a') (ψ := ⊥)
        ((d.weakening (φ := ⊥)).cast (by abel))).cast (by simp [add_comm])⟩

theorem Rm.freeVariables {L : Language} {ξ : Type*} [DecidableEq ξ] {n : ℕ} {φ φ' : Semiformula L ξ n}
    (h : Rm φ φ') : φ'.freeVariables = φ.freeVariables := by
  induction h <;> simp [*]

theorem Rm.allClosure {L : Language} {ξ : Type*} : ∀ {n : ℕ} {φ φ' : Semiformula L ξ n},
    Rm φ φ' → Rm (∀¹* φ) (∀¹* φ')
  | 0, _, _, h => h
  | n + 1, _, _, h => Rm.allClosure (n := n) (Rm.all h)

theorem Rm.univCl' {L : Language} {φ φ' : Proposition L} (h : Rm φ φ') :
    Rm φ.univCl' φ'.univCl' := by
  have hf : φ'.fvSup = φ.fvSup := by simp [Semiformula.fvSup, h.freeVariables]
  unfold Semiformula.univCl'
  rw [hf]
  exact Rm.allClosure (h.rew _)

theorem rm_succInd (ψ : Semiformula ℒₒᵣ ℕ 1) : Rm (succInd ψ) (succInd (mark ψ ⋏ ⊤)) := by
  have h : Rm ψ (mark ψ ⋏ ⊤) := Rm.top (rm_mark ψ)
  unfold succInd
  simp only [Semiformula.imp_eq]
  exact Rm.or (Rm.neg (h.rew _)) (Rm.or (Rm.neg (Rm.all (Rm.or (Rm.neg (h.rew _)) (h.rew _))))
    (Rm.all (h.rew _)))

/-- each ordinary induction axiom is derivable (purely in LK) from its marked instance. -/
theorem Tm_ind (ψ : Semiformula ℒₒᵣ ℕ 1) : Tm ⊢ Semiformula.univCl (succInd ψ) := by
  have hr : Rm (Rewriting.emb (Semiformula.univCl (succInd ψ)) : Proposition ℒₒᵣ)
      (Rewriting.emb (Semiformula.univCl (succInd (mark ψ ⋏ ⊤)))) := by
    have := (rm_succInd ψ).univCl'
    simpa [Semiformula.coe_univCl_eq_univCl'] using this
  obtain ⟨d⟩ := Rm.deriv _ le_rfl hr.neg
  refine ⟨⟨⦃Semiformula.univCl (succInd (mark ψ ⋏ ⊤))⦄, ?_, ?_⟩⟩
  · intro σ hσ
    rw [Multiset.mem_singleton.1 hσ]; exact Or.inr ⟨ψ, rfl⟩
  · change ⊢ᴸᴷ¹ (⦃_⦄ + ∼(⦃_⦄ : Multiset (Sentence ℒₒᵣ))).map Rewriting.emb
    exact d.cast (by simp [Multiset.tilde_def, add_comm])

theorem Tm_PA : Tm ⊢* 𝗣𝗔 := by
  intro σ hσ
  rcases hσ with h | ⟨φ, -, rfl⟩
  · exact Entailment.by_axm (Or.inl h)
  · exact Tm_ind φ

/-- every theorem of PA is a theorem of the marked theory, by syntactic cut (`Theory.Proof.cut`): no soundness, no completeness, no models. -/
theorem Tm_proves {φ : ArithmeticSentence} (h : 𝗣𝗔 ⊢ φ) : Tm ⊢ φ :=
  Theory.Proof.cut Tm_PA h

theorem noBad_Tm (c0 : ℕ) {σ : Sentence ℒₒᵣ} (h : σ ∈ Tm) :
    NoBad c0 (Rewriting.emb (∼σ) : Proposition ℒₒᵣ) := by
  rcases h with h | ⟨ψ, rfl⟩
  · exact (noBad_rew c0 _ _).2 (noBad_of_noSig c0 _ (noSig_PAminus h))
  · rw [LogicalConnective.HomClass.map_neg]; exact noBad_marked_axiom c0 ψ

/-- ∼σOf ρ has no ∃ with the access top shape at the access complexity (everything below the prefix is smaller). -/
theorem noBad_negSigma (ρ : ArithmeticSemisentence 1) :
    NoBad (matOf ρ).complexity (Rewriting.emb (∼σOf ρ) : Proposition ℒₒᵣ) := by
  refine (noBad_rew _ _ _).2 ?_
  simp only [σOf, Semiformula.neg_ex, Semiformula.neg_all]
  have hc : NoBad (matOf ρ).complexity (∼matOf ρ) := noBad_of_complexity _ (by simp)
  exact ⟨fun h => h.1, hc⟩


/-- every formula of the end sequent of a Tm-proof of ∼σOf ρ satisfies the invariant. -/
theorem noBad_endSequent (ρ : ArithmeticSemisentence 1) (axs : Multiset (Sentence ℒₒᵣ)) (hax : ∀ σ ∈ axs, σ ∈ Tm) :
    ∀ φ ∈ (⦃∼σOf ρ⦄ + ∼axs : Multiset (Sentence ℒₒᵣ)).map (Rewriting.emb : Sentence ℒₒᵣ →ˡᶜ Proposition ℒₒᵣ),
      NoBad (matOf ρ).complexity φ := by
  intro φ hφ
  simp only [Multiset.mem_map, Multiset.mem_add] at hφ
  obtain ⟨a, ha | ha, rfl⟩ := hφ
  · rw [mem_sing' ha]; exact noBad_negSigma ρ
  · simp at ha
    have := noBad_Tm (matOf ρ).complexity (hax _ ha)
    simpa using this


/-- HACC ELIMINATED. For any window predicate ρ off every CSP presentation: if PA proves ∼σOf ρ at all, then
  ∼σOf ρ is rule-derivable, with no hypothesis on the steps. The PA proof is replaced by a proof from the marked axioms,
  whose cut-free form never introduces ∃t over the access matrix (subformula property; window clause met vacuously);
  the target-negating steps meet the rules at a k fixed once (∅ leaves at most m + 2 candidates, `empty_kept`). -/
theorem transfer_free {ρ : ArithmeticSemisentence 1} (h : ∀ Γ : LangS, ¬ ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x)
    (hp : 𝗣𝗔 ⊢ ∼σOf ρ) : ClayDerivesOf envOfFormulaP ρ (∼σOf ρ) := by
  have hΓ : ∀ m, (keptCands (envOfFormulaP ρ) m).card ≤ m + 2 := by
    rw [envOfFormulaP_unpresented h]; exact empty_kept
  obtain ⟨b⟩ := Tm_proves hp
  let p : 𝗣𝗔.Proof (∼σOf ρ) := ⟨b.axioms, fun ψ hψ => Tm_sub (b.axioms_mem ψ hψ), b.derivation⟩
  let q := hauptsatzForm p
  refine ⟨p, q, fun Δ w m τ _ d hd => ?_, fun _ w _ _ _ => target_fitRule hΓ (w 0)⟩
  exfalso
  have hax : ∀ σ ∈ q.val.axioms, σ ∈ Tm := by
    rw [q.property.2]; exact fun σ hσ => b.axioms_mem σ hσ
  have := stepOf_subClosed (noBad_subClosed (matOf ρ).complexity) hd q.property.1
    (noBad_endSequent ρ q.val.axioms hax)
    (∃¹ (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ accessMatrix polyBoundGraph acceptsWithinFormula ρ))
    (Multiset.mem_add.2 (Or.inr (Multiset.mem_singleton_self _)))
  exact not_noBad_access polyBoundGraph acceptsWithinFormula ρ _ this

/-- the time-hierarchy sentence for D: no hacc. -/
theorem diag_transfer_free (hp : 𝗣𝗔 ⊢ ∼σOf ρDiag) : ClayDerivesOf envOfFormulaP ρDiag (∼σOf ρDiag) :=
  transfer_free ρDiag_unpresented hp

end Hacc
end PCNPStep2
