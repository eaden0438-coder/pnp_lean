import Audit.SelectionTask
/-! The cslib list-encoding count in the arithmetic alternation, and the data fixed before ∀x in the delivery ∃-step
  identified with the official pair (machine, k) of the polynomial-time definition.

  * `race_of_ge`: any count c on cslib CNFs with c φ ≥ (m+1)·2^m (m = varC φ) has the same alternation as
    `race_official` against the window |w|^k + k. Only the lower bound is used.
  * `race_of_sandwich`: the same for any c with (m+1)·2^m ≤ c φ ≤ K·(m+1)·2^m for a fixed K.
  * `race_official_encList`: the least cslib `encList` length over the settling sets, (4m + 5)·2^m, and the same
    alternation with it in place of (m+1)·2^m.
  * `deliveryStep_machine_k_fixed`: in the delivery ∃-step of every cut-free PA proof of σ_SAT (PA consistent) neither
    the k term nor the machine term contains the instance variable.
  * `deliveryStep_official_k`: the values of these two terms are the same at every instance; at every assignment the
    step's formula says exactly that the machine of the step accepts the instance within |x|^k + k iff σ_SAT's
    predicate holds, with k the step's k value; if it holds at every instance, the pair (machine, k) meets `FitsWith`,
    which at cslib CNF inputs reads acceptsWithin e (encode (encCNF φ)) ((encCNF φ).length ^ k + k) ↔ φ.Satisfiable;
    and some pair meeting `FitsWith` exists iff the official `Millennium.ClayPVersusNP` holds.
  Pure arithmetic and statements about derivation steps; nothing is stated about any machine's steps; neither end is
  asserted. -/

open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section OfficialK

/-- Any count c on cslib CNFs at least (m+1)·2^m (m = varC φ) has the alternation of `race_official`: after every k a
  CNF φ with c φ past k's window |w|^k + k; for that φ a larger k' whose window covers c φ; for k' again a CNF past its
  window. Also every φ has a covering k', and no single k covers every φ. Arithmetic only. -/
theorem race_of_ge (c : CNF ℕ → ℕ) (hc : ∀ φ : CNF ℕ, (varC φ + 1) * 2 ^ varC φ ≤ c φ) :
    (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < c φ ∧
      ∃ k' : ℕ, k < k' ∧ c φ ≤ (encCNF φ).length ^ k' + k' ∧
        ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < c φ') ∧
    (∀ φ : CNF ℕ, ∃ k' : ℕ, c φ ≤ (encCNF φ).length ^ k' + k') ∧
    ¬ ∃ k : ℕ, ∀ φ : CNF ℕ, c φ ≤ (encCNF φ).length ^ k + k := by
  have hex : ∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < c φ := fun k => by
    obtain ⟨φ, hφ⟩ := window_exceeded k
    exact ⟨φ, lt_of_lt_of_le hφ (hc φ)⟩
  refine ⟨fun k => ?_, fun φ => ⟨c φ, Nat.le_add_left _ _⟩, ?_⟩
  · obtain ⟨φ, hφ⟩ := hex k
    refine ⟨φ, hφ, k + 1 + c φ, by omega, ?_, hex _⟩
    exact le_trans (by omega) (Nat.le_add_left _ _ : k + 1 + c φ ≤
      (encCNF φ).length ^ (k + 1 + c φ) + (k + 1 + c φ))
  · rintro ⟨k, hk⟩
    obtain ⟨φ, hφ⟩ := hex k
    exact absurd (hk φ) (not_le.2 hφ)

/-- The alternation of `race_official` for any count c with (m+1)·2^m ≤ c φ ≤ K·(m+1)·2^m, K fixed. -/
theorem race_of_sandwich (K : ℕ) (c : CNF ℕ → ℕ)
    (hc : ∀ φ : CNF ℕ, (varC φ + 1) * 2 ^ varC φ ≤ c φ ∧ c φ ≤ K * ((varC φ + 1) * 2 ^ varC φ)) :
    (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < c φ ∧
      ∃ k' : ℕ, k < k' ∧ c φ ≤ (encCNF φ).length ^ k' + k' ∧
        ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < c φ') ∧
    (∀ φ : CNF ℕ, ∃ k' : ℕ, c φ ≤ (encCNF φ).length ^ k' + k') ∧
    ¬ ∃ k : ℕ, ∀ φ : CNF ℕ, c φ ≤ (encCNF φ).length ^ k + k :=
  race_of_ge c fun φ => (hc φ).1

/-- At every cslib CNF φ (m = varC φ), the least length of cslib's list encoding `encList (encProd encFintype encBool)`
  of the pairs (t, verdict) over the settling candidate sets is (4m + 5)·2^m, between (m+1)·2^m and 5·(m+1)·2^m; and
  this count has the alternation of `race_official` against |w|^k + k. Arithmetic only. -/
theorem race_official_encList :
    (∀ φ : CNF ℕ, IsLeast {c | ∃ R : Finset (Fin (varCount (encode (encCNF φ))) → Bool), SettlesAt envOfSat R ∧
        c = (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin (varCount (encode (encCNF φ))) → Bool))
          Encoding.encBool) (R.toList.map fun t => (t, verdict (encode (encCNF φ)) t))).length}
      ((4 * varC φ + 5) * 2 ^ varC φ)) ∧
    (∀ φ : CNF ℕ, (varC φ + 1) * 2 ^ varC φ ≤ (4 * varC φ + 5) * 2 ^ varC φ ∧
      (4 * varC φ + 5) * 2 ^ varC φ ≤ 5 * ((varC φ + 1) * 2 ^ varC φ)) ∧
    (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < (4 * varC φ + 5) * 2 ^ varC φ ∧
      ∃ k' : ℕ, k < k' ∧ (4 * varC φ + 5) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k' ∧
        ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < (4 * varC φ' + 5) * 2 ^ varC φ') ∧
    (∀ φ : CNF ℕ, ∃ k' : ℕ, (4 * varC φ + 5) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k') ∧
    ¬ ∃ k : ℕ, ∀ φ : CNF ℕ, (4 * varC φ + 5) * 2 ^ varC φ ≤ (encCNF φ).length ^ k + k := by
  have hb : ∀ φ : CNF ℕ, (varC φ + 1) * 2 ^ varC φ ≤ (4 * varC φ + 5) * 2 ^ varC φ ∧
      (4 * varC φ + 5) * 2 ^ varC φ ≤ 5 * ((varC φ + 1) * 2 ^ varC φ) := fun φ =>
    ⟨Nat.mul_le_mul_right _ (by omega), by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)⟩
  obtain ⟨r1, r2, r3⟩ := race_of_sandwich 5 (fun φ => (4 * varC φ + 5) * 2 ^ varC φ) hb
  refine ⟨fun φ => ?_, hb, r1, r2, r3⟩
  have h := (taskCells_encList (encode (encCNF φ))).2.1
  have hval : taskCells envOfSat (encode (encCNF φ)) =
      (varCount (encode (encCNF φ)) + 1) * 2 ^ varCount (encode (encCNF φ)) := firstSteps_envOfSat _
  have e : 4 * taskCells envOfSat (encode (encCNF φ)) + 2 ^ varCount (encode (encCNF φ)) =
      (4 * varC φ + 5) * 2 ^ varC φ := by
    rw [hval, varCount_encCNF]; ring
  rwa [e] at h

/-- In every cut-free PA proof of σ_SAT (PA consistent) there is a delivery ∃-step whose instance term is a free
  variable m that occurs neither in the step's k term nor in its machine term: both are fixed before ∀x, read off
  σ_SAT's quantifier order ∃e ∃k ∀x and the eigenvariable condition. -/
theorem deliveryStep_machine_k_fixed (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
      m ∉ (w 1).freeVariables ∧ m ∉ (w 2).freeVariables ∧
      ∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
        StepOf (LK.Derivation.exs d) p.derivation := by
  classical
  let M : Proposition ℒₒᵣ → Prop := fun φ =>
    (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
    (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
      φ = (Rew.embSubsts w ▹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
    (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
      φ = (Rew.embSubsts w ▹ (∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
    (∃ w : Fin 3 → SyntacticTerm ℒₒᵣ, (∃ m, w 0 = &m ∧ m ∉ (w 1).freeVariables ∧ m ∉ (w 2).freeVariables) ∧
      φ = (Rew.embSubsts w ▹ (∃¹ σ_SAT_matrix : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))
  let StopE : Semiproposition ℒₒᵣ 1 → Prop := fun ψ =>
    ∃ (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ), w 0 = &m ∧ m ∉ (w 1).freeVariables ∧ m ∉ (w 2).freeVariables ∧
      ψ = (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ σ_SAT_matrix : Semiproposition ℒₒᵣ 1)
  have hq : ∀ θ, M θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ) := by
    rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, -, rfl⟩)
    · left; rw [σ_SAT_unfold, embSubsts_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_all]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
  have hsh : ∀ θ, M θ → M (Rewriting.shift θ) := by
    rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, ⟨m, hm, hk, he⟩, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨m + 1, by simp [hm], succ_nmem_fv_shift hk, succ_nmem_fv_shift he⟩,
        app_embSubsts Rew.shift w _⟩))
  have hex : ∀ ψ : Semiproposition ℒₒᵣ 1, M (∃¹ ψ) → StopE ψ ∨ ∀ t : SyntacticTerm ℒₒᵣ, M (ψ/[t]) := by
    rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, ⟨m, hm, hk, he⟩, h⟩)
    · rw [σ_SAT_unfold, embSubsts_exs] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inl ⟨_, app_embSubsts (Rew.subst ![t]) _ _⟩)
    · rw [embSubsts_exs] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts (Rew.subst ![t]) _ _⟩))
    · rw [embSubsts_all] at h; simp at h
    · rw [embSubsts_exs] at h
      injection h with h0 h'
      left; subst h'
      exact ⟨w, m, hm, hk, he, rfl⟩
  have hal : ∀ ψ : Semiproposition ℒₒᵣ 1, M (∀¹ ψ) → False ∨ M (Rewriting.free ψ) := by
    rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, -, h⟩)
    · rw [σ_SAT_unfold, embSubsts_exs] at h; simp at h
    · rw [embSubsts_exs] at h; simp at h
    · rw [embSubsts_all] at h
      injection h with h0 h'
      right; subst h'
      refine Or.inr (Or.inr (Or.inr ⟨_, ⟨0, by simp, ?_, ?_⟩, app_embSubsts Rew.free _ _⟩))
      · simpa using zero_nmem_fv_shift (w 0)
      · simpa using zero_nmem_fv_shift (w 1)
    · rw [embSubsts_exs] at h; simp at h
  rcases family_or_drop M StopE (fun _ => False) hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, ⟨w, m, h0, hk, he, rfl⟩, hs⟩ | ⟨Δ, ψ, s, hF, hs⟩ | ⟨e⟩
  · exact ⟨Δ, w, m, t, h0, hk, he, s, hs⟩
  · exact hF.elim
  · exact (not_drop_family hCon p M (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim

/-- In the delivery ∃-step of every cut-free PA proof of σ_SAT (PA consistent), with k f the value of the step's k
  term and e f the value of its machine term at assignment f: both are the same at every instance (k and the machine
  are fixed before ∀x); at every assignment the step's formula holds iff the delivered value is |x|^k + k and
  (e accepts x within |x|^k + k ↔ σ_SAT's predicate at x), x the instance; if it holds at every instance, the pair
  (e, k) meets `FitsWith SatNat`, which at cslib CNF inputs is acceptance within the official (encCNF φ).length ^ k + k
  exactly at the satisfiable φ; and some pair meeting `FitsWith SatNat` exists iff `Millennium.ClayPVersusNP`. -/
theorem deliveryStep_official_k (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
      (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
        StepOf (LK.Derivation.exs d) p.derivation) ∧
      (∀ f x, Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 1) =
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)) ∧
      (∀ f x, Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 2) =
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2)) ∧
      (∀ f : ℕ → ℕ, Semiformula.Evalf (M := ℕ) f (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔
        (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ =
            polyBound (f m) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)) ∧
          (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2)) (f m)
              (polyBound (f m) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1))) ↔ SatNat (f m)))) ∧
      (∀ g : ℕ → ℕ, (∀ x, Semiformula.Evalf (M := ℕ) (Function.update g m x)
          (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ)) →
        FitsWith SatNat (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] g (w 2))
          (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] g (w 1))) ∧
      (∀ e k : ℕ, FitsWith SatNat e k →
        ∀ φ : CNF ℕ, acceptsWithin e (encode (encCNF φ)) ((encCNF φ).length ^ k + k) ↔ φ.Satisfiable) ∧
      ((∃ e k : ℕ, FitsWith SatNat e k) ↔ Millennium.ClayPVersusNP) := by
  obtain ⟨Δ, w, m, τ, h0, hk, he, d, hd⟩ := deliveryStep_machine_k_fixed hCon p hp
  have hconst : ∀ (u : SyntacticTerm ℒₒᵣ), m ∉ u.freeVariables → ∀ f x,
      Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) u =
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f u := by
    intro u hu f x
    apply Semiterm.val_eq_of_funEqOn
    intro i hi
    have : i ≠ m := fun h => hu (h ▸ hi)
    simp [Function.update, this]
  have hev : ∀ f : ℕ → ℕ, Semiformula.Evalf (M := ℕ) f (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔
      (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ =
          polyBound (f m) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)) ∧
        (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2)) (f m)
            (polyBound (f m) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1))) ↔ SatNat (f m))) := by
    intro f
    have h := (accessForm_official w τ f)
    rw [h, h0]
    simp
  refine ⟨Δ, w, m, τ, h0, ⟨d, hd⟩, hconst _ hk, hconst _ he, hev, fun g hg x => ?_, fun e k hf φ => ?_,
    Iff.rfl.trans window_clay_iff⟩
  · have h := ((hev _).1 (hg x)).2
    simp only [Function.update_self, hconst _ hk, hconst _ he] at h
    exact h
  · rw [← polyBound_encCNF, hf, SatNat_encCNF]

/-- In the delivery ∃-step of every cut-free PA proof of σ_SAT (PA consistent): for every assignment f of the variables
  other than the instance variable m, there is ONE pair (e, k), the values of the step's machine term and k term at f
  (the same at every instance x, of every length), such that at every instance x the step's formula says exactly that
  the delivered time is |x|^k + k (`inputLen x ^ k + k`) and (e accepts x within |x|^k + k ↔ σ_SAT's predicate at x).
  The instance enters only through x itself, through the length `inputLen x` in the window, and through what e does on x.
  Consequently any data that is a function of the pair (machine, k) -- in particular any candidate set that is a
  function of them -- takes the same value at every instance, of every length; and every length occurs as the length of
  an instance. Statement about derivation steps only; it does not say the candidate set is a function of (machine, k)
  (that is the reading of rule 1.3); nothing is stated about any machine's steps; neither end is asserted. -/
theorem deliveryStep_data_length_free (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
      (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
        StepOf (LK.Derivation.exs d) p.derivation) ∧
      (∀ f : ℕ → ℕ, ∃ e k : ℕ, ∀ x : ℕ,
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 2) = e ∧
        Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 1) = k ∧
        (Semiformula.Evalf (M := ℕ) (Function.update f m x)
            (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔
          (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) τ = inputLen x ^ k + k ∧
            (acceptsWithin e x (inputLen x ^ k + k) ↔ SatNat x)))) ∧
      (∀ (X : Type) (G : ℕ → ℕ → X) (f : ℕ → ℕ) (x x' : ℕ),
        G (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 2))
            (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 1)) =
          G (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x') (w 2))
            (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x') (w 1))) ∧
      (∀ n : ℕ, ∃ x : ℕ, inputLen x = n) := by
  obtain ⟨Δ, w, m, τ, h0, hd, hk, he, hev, -, -, -⟩ := deliveryStep_official_k hCon p hp
  refine ⟨Δ, w, m, τ, h0, hd, fun f => ⟨Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2),
    Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1), fun x => ⟨he f x, hk f x, ?_⟩⟩, ?_, fun n => ?_⟩
  · rw [hev (Function.update f m x)]
    simp only [Function.update_self, hk f x, he f x, polyBound]
  · intro X G f x x'
    rw [he f x, he f x', hk f x, hk f x']
  · exact ⟨Encodable.encode (List.replicate n false), by simp [inputLen_encode]⟩

end OfficialK
end PCNPStep2
