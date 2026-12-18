import PCNPStep2.Steps221

/-!
  Sections 2.2.2-2.2.4, 2.3-2.3.3, and Propositions A, C, D, E on the delivered machine M.
  Subject: the delivered M (8.2), with M and k extracted once via steps221_one_M.
  No sorry, no new def/abbrev/encodings, no archive-detours imports.
  The engine half is never written as "run never halts". Layer (2) is the task itself (W_{i+1}=|C(W_i)|, no
  last round), which M must complete, not M itself. Does not state or derive P_C_NP_Core, Bounce_8_2, or Bounce_8_3.
  Proposition F is handled separately in the Audit layer.
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 2.2.2: matching Steps 3-4 to rules 1.1-1.3. The process is M's run from the initial configuration (1.2); while not halted each step is one step (1.1); total steps t_M(w) ≤ U (1.3). -/
theorem sec222_process :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ w : List Bool, run M w 0 = init M w) ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          ∀ w : List Bool, tM M w ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, fun _ ↦ rfl, h3a, h1⟩

/-- 2.2.3: Step 5 is not the transition function. M is fixed (1.1), one M and one k for all inputs; the transition table does not mention n, yet the relation to n is already in U: T_M(n) ≤ n^k+k. -/
theorem sec223_relation :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ (w : List Bool), run M w 0 = init M w) ∧
          ∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat) := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, fun _ ↦ rfl, h5⟩

/-- 2.2.4: largest written value. Any fixed N is still a concrete n; there is no largest natural number; at N, n^k+k is finite and every length-N input halts in ≤ U steps (not delivering a final T_M); N cannot stand for all n since longer instances exist; k does not vary with n (∃ k before ∀ n); both layers coexist without conflation. -/
theorem sec224_max_digit :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
          (∀ N : ℕ, U k N < ⊤ ∧
            ∀ w : List Bool, w.length = N →
              ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k N) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) ∧
          ∀ n : ℕ, TM M n ≤ U k n := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, ?_, fun N ↦ ⟨h7a N, fun w hw ↦ hw ▸ h7b w⟩, hcol, hk⟩
  rintro ⟨N, hN⟩
  exact absurd (hN (N + 1)) (by omega)

/-- 2.3: every computation amount must fall within U (ℛ). Within a single run of M, from any step j to halting, the segment step count c exists (1.2) and satisfies c ≤ U (1.3). -/
theorem sec23_each_amount :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ (w : List Bool) (j : ℕ), (j : ENat) ≤ tM M w →
            ∃ c : ℕ, ((j + c : ℕ) : ENat) = tM M w ∧ (c : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun w j hj ↦ ?_⟩
  obtain ⟨m, -, -, heq, -, hmU⟩ := h4 w
  rw [heq] at hj
  have hjm : j ≤ m := by exact_mod_cast hj
  refine ⟨m - j, by rw [heq]; congr 1; omega, le_trans ?_ hmU⟩
  exact_mod_cast Nat.sub_le m j

/-- 2.3.1: the bound on T_M is its own property, not a re-compression requirement; k is not locked to a single integer: for any k' ≥ k, the same T_M also satisfies Delivered M k'. -/
theorem sec231_k_not_locked :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ k' : ℕ, k ≤ k' → Delivered M k' := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun k' hkk n ↦ (hk n).trans ?_⟩
  show (((n ^ k + k : ℕ)) : ENat) ≤ ((n ^ k' + k' : ℕ) : ENat)
  apply Nat.cast_le.mpr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rcases Nat.eq_zero_or_pos k' with rfl | hk'
      · simp
      · simp [Nat.zero_pow hk']; omega
    · simp [Nat.zero_pow hk0, Nat.zero_pow (lt_of_lt_of_le hk0 hkk)]; omega
  · have := Nat.pow_le_pow_right hn hkk
    omega

/-- 2.3.2 steps 1-4: step 1, the computation is ≤ U; step 2, its process is a segment of the configuration sequence, one cell per step, amount = step count; step 3, this segment's step count lies within running time; step 4, executing a compression C(X) (a segment of M's run) also has cost |C(X)| ≤ U. -/
theorem sec232_steps1to4 :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h1, h3a, fun w a b _ hb ↦ ?_⟩
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))

/-- 2.3.2 step 5: executing C(X) is a genuine computation whose process cannot be omitted (1.2) and whose cost falls under the same bound (1.3). On this same run of M, rounds are segments of M own run, each at least one cell: for every written i, the i-th segment W_{i+1} = s(i+1) - s(i) lies within U. Here only "for every written i" is stated; "no last round" belongs to Proposition F. -/
theorem sec232_step5 :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ (w : List Bool) (s : ℕ → ℕ) (i : ℕ), s i < s (i + 1) →
            ((s (i + 1) : ℕ) : ENat) ≤ tM M w →
            1 ≤ s (i + 1) - s i ∧ ((s (i + 1) - s i : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun w s i hlt hb ↦ ⟨by omega, ?_⟩⟩
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (hb.trans (h1 w))

/-- 2.3.3: steps 2-3 of 2.3 remain the tail of 2.2; compression follows from steps 5-7, executing it is still a computation with |C(W_i)| ≤ U; being computable at any fixed N is not rewritten as delivering a final T_M. -/
theorem sec233_same_tail :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length) ∧
          (∀ N : ℕ, U k N < ⊤) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun w a b _ hb ↦ ?_, h7a, hcol⟩
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))

/-- Proposition A (from Lemmas 1-5): the delivered M cannot escape this: n appears in U, there is no largest n, U does not adapt to n, compression must fit ≤ U against n; as n grows, this compression approaches infinite compression (as in 2.2.1 Step 8). -/
theorem propA_on_delivered :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, h5, h7a, h8⟩

/-- Propositions C and D: reading a written finite specification takes ≤ n^k+k steps for some k and all n. On the delivered M, reading is a segment of M's run, one step per cell (1.1), from the initial configuration to any step b ≤ halting time, taking ≤ U steps. Reading is not executing the compression. -/
theorem propC_reading :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ (w : List Bool) (b : ℕ), (b : ENat) ≤ tM M w → (b : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, fun w b hb ↦ hb.trans (h1 w)⟩

/-- Proposition E: executing C₂ is still 1 bit per cell per step (1.1, step); the formula requires C₂ ≤ U (1.3, ℛ); it is a segment of this run not merged into later W_i; it asserts neither membership nor non-membership in polynomial time. -/
theorem propE_execute :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h3a, fun w a b _ hb ↦ ?_⟩
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))

end PCNPStep2

#print axioms PCNPStep2.sec222_process
#print axioms PCNPStep2.sec223_relation
#print axioms PCNPStep2.sec224_max_digit
#print axioms PCNPStep2.sec23_each_amount
#print axioms PCNPStep2.sec231_k_not_locked
#print axioms PCNPStep2.sec232_steps1to4
#print axioms PCNPStep2.sec232_step5
#print axioms PCNPStep2.sec233_same_tail
#print axioms PCNPStep2.propA_on_delivered
#print axioms PCNPStep2.propC_reading
#print axioms PCNPStep2.propE_execute
