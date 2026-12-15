import Audit.OfficialMatch
/-! Two structural points of the count, examined against the rules.

  Shared read set. The delivery ∃-step of a cut-free proof of σ_SAT (the step `ClayStepsRuleM` constrains) delivers,
  under σ_SAT's quantifier order ∃e ∃k ∀x, the time value t of the matrix at the instance x; its k slot is fixed before
  ∀x. The theorems below prove: (a) in that step the instance ranges freely while the k value is the same at every
  instance (`deliveryStep_k_fixed`); (b) any candidate set that is a function of a value fixed before ∀x, and that
  settles each instance it is used at, is one set settling every instance with m distinct variables, which is exactly
  `SettlesAt` (`shared_iff_settlesAt`, `deliveryStep_shared_iff_settlesAt`). The formula of the step carries no
  candidate set, so these theorems do not show that the candidate set is a function of values fixed before ∀x.

  Per-candidate sum. The list of (candidate, verdict) pairs: (c) written with cslib's per-pair codes (`encFintype` of
  the candidate followed by `encBool` of the verdict) at fixed width, the code is injective and its length is exactly
  the sum Σ (m + 1) (`fixedWidth_pairs`); (d) cslib's own list encoding `encList (encProd encFintype encBool)` delimits
  every element and doubles the first component of each pair, so its length is (4m + 5) per pair, that is
  4·(the sum) + (number of pairs) (`encList_pairs_length`); (e) the least value of each over the settling sets
  (`taskCells_fixedWidth`, `taskCells_encList`). Neither end is asserted; nothing is stated about any machine. -/

open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section DeriveShared

/-- In every cut-free PA proof of σ_SAT (PA consistent), the delivery ∃-step has data whose instance is the value of
  the free variable m (so it ranges over every natural number) while its k value does not change when the instance
  changes: k is fixed before ∀x, read off σ_SAT's quantifier order. -/
theorem deliveryStep_k_fixed (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
      (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
        StepOf (LK.Derivation.exs d) p.derivation) ∧
      (∀ f, (exsData &m (Rew.bShift (w 1)) τ).1 f = f m) ∧
      (∀ f x, (exsData &m (Rew.bShift (w 1)) τ).2.1 (Function.update f m x) =
        (exsData &m (Rew.bShift (w 1)) τ).2.1 f) := by
  obtain ⟨Δ, w, m, τ, h0, hk, d, hd⟩ := deliveryStep_access hCon p hp
  refine ⟨Δ, w, m, τ, h0, ⟨d, hd⟩, fun f => by simp [exsData], fun g x => ?_⟩
  simp only [exsData]
  rw [Semiterm.val_bShift', Semiterm.val_bShift']
  apply Semiterm.val_eq_of_funEqOn
  intro i hi
  have : i ≠ m := fun h => hk (h ▸ hi)
  simp [Function.update, this]

/-- A candidate set G(kb f) that is a function of a value kb fixed before ∀x (kb does not change when coordinate i,
  the instance, changes) settles every instance it is used at (σ_SAT's predicate at a cslib CNF φ with M distinct
  variables holds iff some candidate of the set satisfies φ) exactly when it meets `SettlesAt`; in σ_SAT's
  environment this means it is all of {0,1}^M. -/
theorem shared_iff_settlesAt {M i : ℕ} (kb : (ℕ → ℕ) → ℕ) (hk : ∀ f x, kb (Function.update f i x) = kb f)
    (G : ℕ → Finset (Fin M → Bool)) :
    ((∀ f (φ : CNF ℕ), varC φ = M → f i = encode (encCNF φ) →
        (SatNat (f i) ↔ ∃ t ∈ G (kb f), φ.eval (extendL φ.vars.dedup t) = true)) ↔
      ∀ f, SettlesAt envOfSat (G (kb f))) ∧
    ((∀ f, SettlesAt envOfSat (G (kb f))) ↔ ∀ f, G (kb f) = Finset.univ) := by
  refine ⟨⟨fun h f => (settlesAt_official _).2 fun φ hφ => ?_, fun h f φ hφ hfi => ?_⟩,
    forall_congr' fun f => settlesAt_envOfSat_iff _⟩
  · have e1 := h (Function.update f i (encode (encCNF φ))) φ hφ (by simp)
    rw [hk] at e1
    simpa using e1
  · rw [hfi]; exact (settlesAt_official _).1 (h f) φ hφ

/-- The delivery ∃-step of every cut-free PA proof of σ_SAT (PA consistent): a candidate set that is a function of the
  step's k value settles every instance it is used at exactly when it meets `SettlesAt`, that is, exactly when it is
  all of {0,1}^M in σ_SAT's environment. -/
theorem deliveryStep_shared_iff_settlesAt (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
      (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
        StepOf (LK.Derivation.exs d) p.derivation) ∧
      ∀ (M : ℕ) (G : ℕ → Finset (Fin M → Bool)),
        ((∀ f (φ : CNF ℕ), varC φ = M → (exsData &m (Rew.bShift (w 1)) τ).1 f = encode (encCNF φ) →
            (SatNat ((exsData &m (Rew.bShift (w 1)) τ).1 f) ↔
              ∃ t ∈ G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f), φ.eval (extendL φ.vars.dedup t) = true)) ↔
          ∀ f, G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = Finset.univ) := by
  obtain ⟨Δ, w, m, τ, h0, hd, hx, hk⟩ := deliveryStep_k_fixed hCon p hp
  refine ⟨Δ, w, m, τ, h0, hd, fun M G => ?_⟩
  obtain ⟨h1, h2⟩ := shared_iff_settlesAt (i := m) _ hk G
  simp only [hx] at h1 ⊢
  exact h1.trans h2

/-- The (candidate, verdict) pairs over m variables written with cslib's per-pair codes at fixed width (`encFintype` of
  the candidate, then `encBool` of the verdict, no separator): the code is injective, and its length is the sum of the
  per-pair cslib code lengths, (m + 1) per pair. -/
theorem fixedWidth_pairs {m : ℕ} :
    (∀ l : List ((Fin m → Bool) × Bool),
      (l.flatMap fun p => Encoding.encFintype (Fin m → Bool) p.1 ++ Encoding.encBool p.2).length =
          (l.map fun p => (Encoding.encFintype (Fin m → Bool) p.1).length + (Encoding.encBool p.2).length).sum ∧
        (l.flatMap fun p => Encoding.encFintype (Fin m → Bool) p.1 ++ Encoding.encBool p.2).length =
          (m + 1) * l.length) ∧
    Function.Injective fun l : List ((Fin m → Bool) × Bool) =>
      l.flatMap fun p => Encoding.encFintype (Fin m → Bool) p.1 ++ Encoding.encBool p.2 := by
  have hw : ∀ p : (Fin m → Bool) × Bool,
      (Encoding.encFintype (Fin m → Bool) p.1 ++ Encoding.encBool p.2).length = m + 1 := fun p => by
    rw [List.length_append, encFintype_cand_length]; simp [Encoding.encBool]
  refine ⟨fun l => ⟨by simp [List.length_flatMap], ?_⟩, ?_⟩
  · induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, List.length_append, hw, ih, List.length_cons]; ring
  · intro l l' h
    induction l generalizing l' with
    | nil =>
      cases l' with
      | nil => rfl
      | cons a l' =>
        have := congrArg List.length h
        simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append, hw] at this
        omega
    | cons a l ih =>
      cases l' with
      | nil =>
        have := congrArg List.length h
        simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append, hw] at this
        omega
      | cons a' l' =>
        simp only [List.flatMap_cons] at h
        obtain ⟨hh, ht⟩ := List.append_inj h (by rw [hw, hw])
        obtain ⟨h1, h2⟩ := List.append_inj hh (by rw [encFintype_cand_length, encFintype_cand_length])
        have e1 := (Encoding.encFintype (Fin m → Bool)).injective h1
        have e2 : a.2 = a'.2 := by simpa [Encoding.encBool] using h2
        rw [ih ht, Prod.ext e1 e2]

/-- cslib's own list encoding of the (candidate, verdict) pairs (`encList` of `encProd encFintype encBool`) delimits
  each pair and doubles the candidate's code inside the pair: its length is (4m + 5) per pair, that is 4 times the
  fixed-width sum of the previous theorem plus one bit per pair. -/
theorem encList_pairs_length {m : ℕ} (l : List ((Fin m → Bool) × Bool)) :
    (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin m → Bool)) Encoding.encBool) l).length =
        (4 * m + 5) * l.length ∧
      (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin m → Bool)) Encoding.encBool) l).length =
        4 * (l.map fun p => (Encoding.encFintype (Fin m → Bool) p.1).length + (Encoding.encBool p.2).length).sum +
          l.length := by
  have hp : ∀ p : (Fin m → Bool) × Bool,
      ((Encoding.encProd (Encoding.encFintype (Fin m → Bool)) Encoding.encBool) p).length = 2 * m + 2 := fun p => by
    rw [Encoding.length_encProd, encFintype_cand_length]; simp [Encoding.encBool]
  have hs : ∀ l : List ((Fin m → Bool) × Bool),
      (l.map fun p => (Encoding.encFintype (Fin m → Bool) p.1).length + (Encoding.encBool p.2).length).sum =
        (m + 1) * l.length := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, encFintype_cand_length, List.length_cons]
      simp [Encoding.encBool]; ring
  have hL : (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin m → Bool)) Encoding.encBool) l).length =
      (4 * m + 5) * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [Encoding.encList_cons, List.length_append, Encoding.length_delimit, hp, ih, List.length_cons]; ring
  refine ⟨hL, ?_⟩
  rw [hL, hs]; ring

/-- At every datum x, the fixed-width code of the pairs (t, verdict x t), t in a candidate set R, has length
  Σ_{t ∈ R} candTotalCells x t, and its least value over the sets R that settle the target (`SettlesAt`, in σ_SAT's
  environment) is attained and equals `taskCells envOfSat x`. -/
theorem taskCells_fixedWidth (x : ℕ) :
    (∀ R : Finset (Fin (varCount x) → Bool),
      ((R.toList.map fun t => (t, verdict x t)).flatMap
          fun p => Encoding.encFintype (Fin (varCount x) → Bool) p.1 ++ Encoding.encBool p.2).length =
        ∑ t ∈ R, candTotalCells x t) ∧
    IsLeast {c | ∃ R : Finset (Fin (varCount x) → Bool), SettlesAt envOfSat R ∧
        c = ((R.toList.map fun t => (t, verdict x t)).flatMap
          fun p => Encoding.encFintype (Fin (varCount x) → Bool) p.1 ++ Encoding.encBool p.2).length}
      (taskCells envOfSat x) := by
  have hR : ∀ R : Finset (Fin (varCount x) → Bool),
      ((R.toList.map fun t => (t, verdict x t)).flatMap
          fun p => Encoding.encFintype (Fin (varCount x) → Bool) p.1 ++ Encoding.encBool p.2).length =
        ∑ t ∈ R, candTotalCells x t := fun R => by
    rw [(fixedWidth_pairs.1 _).2, List.length_map, Finset.length_toList,
      Finset.sum_congr rfl (fun t _ => candTotalCells_eq x t), Finset.sum_const, smul_eq_mul, mul_comm]
  have hval : taskCells envOfSat x = (varCount x + 1) * 2 ^ varCount x := firstSteps_envOfSat x
  refine ⟨hR, ⟨⟨Finset.univ, (settlesAt_envOfSat_iff _).2 rfl, ?_⟩, ?_⟩⟩
  · rw [hR, hval, Finset.sum_congr rfl (fun t _ => candTotalCells_eq x t)]; simp [mul_comm]
  · rintro c ⟨R, hS, rfl⟩
    rw [(settlesAt_envOfSat_iff R).1 hS, hR, hval, Finset.sum_congr rfl (fun t _ => candTotalCells_eq x t)]
    simp [mul_comm]

/-- At every datum x, cslib's own list encoding of the pairs (t, verdict x t), t in a candidate set R, has length
  4·Σ_{t ∈ R} candTotalCells x t + |R|; its least value over the settling sets is attained and equals
  4·taskCells envOfSat x + 2^m, which lies between taskCells envOfSat x and 5·taskCells envOfSat x. -/
theorem taskCells_encList (x : ℕ) :
    (∀ R : Finset (Fin (varCount x) → Bool),
      (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin (varCount x) → Bool)) Encoding.encBool)
          (R.toList.map fun t => (t, verdict x t))).length =
        4 * ∑ t ∈ R, candTotalCells x t + R.card) ∧
    IsLeast {c | ∃ R : Finset (Fin (varCount x) → Bool), SettlesAt envOfSat R ∧
        c = (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin (varCount x) → Bool)) Encoding.encBool)
          (R.toList.map fun t => (t, verdict x t))).length}
      (4 * taskCells envOfSat x + 2 ^ varCount x) ∧
    taskCells envOfSat x ≤ 4 * taskCells envOfSat x + 2 ^ varCount x ∧
    4 * taskCells envOfSat x + 2 ^ varCount x ≤ 5 * taskCells envOfSat x := by
  have hR : ∀ R : Finset (Fin (varCount x) → Bool),
      (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin (varCount x) → Bool)) Encoding.encBool)
          (R.toList.map fun t => (t, verdict x t))).length =
        4 * ∑ t ∈ R, candTotalCells x t + R.card := fun R => by
    rw [(encList_pairs_length _).1, List.length_map, Finset.length_toList,
      Finset.sum_congr rfl (fun t _ => candTotalCells_eq x t), Finset.sum_const, smul_eq_mul]; ring
  have hval : taskCells envOfSat x = (varCount x + 1) * 2 ^ varCount x := firstSteps_envOfSat x
  have huniv : ∑ t ∈ (Finset.univ : Finset (Fin (varCount x) → Bool)), candTotalCells x t = taskCells envOfSat x := by
    rw [hval, Finset.sum_congr rfl (fun t _ => candTotalCells_eq x t)]; simp [mul_comm]
  have hcard : (Finset.univ : Finset (Fin (varCount x) → Bool)).card = 2 ^ varCount x := by simp
  refine ⟨hR, ⟨⟨Finset.univ, (settlesAt_envOfSat_iff _).2 rfl, by rw [hR, huniv, hcard]⟩, ?_⟩, by omega, ?_⟩
  · rintro c ⟨R, hS, rfl⟩
    rw [(settlesAt_envOfSat_iff R).1 hS, hR, huniv, hcard]
  · rw [hval]
    have : 2 ^ varCount x ≤ (varCount x + 1) * 2 ^ varCount x := Nat.le_mul_of_pos_left _ (by omega)
    omega

end DeriveShared
end PCNPStep2
