import PCNPStep2.Steps222

/-!
  Section 2.4 and Inferences 1-6 verified on the delivered machine M (with M, k extracted once via steps221_one_M).
  No sorry, no new def/abbrev/encodings, no archive-detours imports.
  The engine half is never written as "run never halts". Layer (2) (computation rounds W_{i+1}=|C(W_i)|, no last round, and the two-rule loop) is the task itself,
  which M must complete, not M itself; those stop at stuck_at_delivery and are handled in the Audit layer.
  Lemmas 1-5 follow directly from Inferences 1-4 and are not duplicated as separate theorems.
  Does not state or derive P_C_NP_Core, Bounce_8_2, or Bounce_8_3.
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 2.4: in order, without reversal. On the delivered M: first comes the n to compress against (input in initial configuration, run 0 = init, state q0); thereafter each step is a step; reading R and segments C₁, C₂ are segments of this run, each ≤ U. The Layer-2 round task is handled separately. -/
theorem sec24_order :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ w : List Bool, run M w 0 = init M w ∧ (run M w 0).state = M.q0) ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun w ↦ ⟨rfl, ?_⟩, h3a, fun w a b _ hb ↦ le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))⟩
  show (init M w).state = M.q0
  unfold init; split <;> rfl

/-- Inference 1: any shortcut, if it exists, remains in environment E and cannot escape to another mathematics. It is delivered by the same 𝗭𝗙𝗖 proof and satisfies the Clay statement in the same mathematics (delivery_is_shortcut). -/
theorem reasoning1_in_E :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (𝗭𝗙𝗖 ⊢ φ_Clay) ∧ Millennium.ClayPVersusNP := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, ⟨p⟩, delivery_is_shortcut ⟨p⟩⟩

/-- Inference 2 ("n remains a white box", "approaching infinite compression", "behavior at one n is not all n"): n appears in U = n^k+k for all n; n ranges over ℕ with no maximum; at every concrete n, U is finite; for every finished N there is a longer instance on which M still halts in ≤ U steps. -/
theorem reasoning2_n_appears :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h5, ?_, h7a, h8⟩
  rintro ⟨N, hN⟩
  exact absurd (hN (N + 1)) (by omega)

/-- Inference 3 ("not rewritten as already fitting", "no largest natural number vs largest written value"): U does not adapt, k is independent of n (∃ k before ∀ n), one step is always one step; no largest natural number; at any single n, U is finite rather than already fitting all n; every input halts in ≤ U steps. -/
theorem reasoning3_no_adapt :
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
          (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h3a, ?_, h7a, h7b⟩
  rintro ⟨N, hN⟩
  exact absurd (hN (N + 1)) (by omega)

/-- Inference 4: the compression amount depends strictly on n, written ≤ U (right-hand side n^k+k depends only on n); proportional or non-proportional both fit, and k is not locked: for any k' ≥ k, ≤ n^{k'}+k' also holds. -/
theorem reasoning4_le_U :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          ∀ k' : ℕ, k ≤ k' → ∀ n : ℕ, TM M n ≤ ((n ^ k' + k' : ℕ) : ENat) := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h5, fun k' hkk n ↦ (hk n).trans ?_⟩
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

/-- Inference 5 ("approaching, not already instantaneous"; omitting 1-bit computation violates 1.1, 1.2): computation amount is step count t_M, bounded by ≤ U; instantaneous would mean zero steps, conflicting with one cell per step: since M initial state is non-halting, every input takes at least one step, 0 < t_M(w) ≤ U. -/
theorem reasoning5_not_instant :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ¬ M.IsHaltingState M.q0 ∧
          ∀ w : List Bool, 1 ≤ tM M w ∧ tM M w ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  have hq : ¬ M.IsHaltingState M.q0 := by
    intro hq0
    have hst : ∀ w : List Bool, (init M w).state = M.q0 := by
      intro w; unfold init; split <;> rfl
    have hstay : ∀ (w : List Bool) (n : ℕ), run M w n = init M w := by
      intro w n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hh : (run M w n).IsHalting := by
          show M.IsHaltingState (run M w n).state
          rw [ih, hst]; exact hq0
        change (if h' : (run M w n).IsHalting then run M w n else step M (run M w n) h') = _
        rw [dif_pos hh, ih]
    have hacc : ∀ w : List Bool, Accepts M w ↔ M.q0 = M.qaccept := by
      intro w
      constructor
      · rintro ⟨n, hn⟩; rw [hstay, hst] at hn; exact hn
      · intro h; exact ⟨0, by rw [hstay, hst]; exact h⟩
    have hsat : ([] : Cslib.Logic.PL.CNF ℕ) ∈ Cslib.Complexity.SAT := ⟨fun _ => true, rfl⟩
    have hunsat : ([[]] : Cslib.Logic.PL.CNF ℕ) ∉ Cslib.Complexity.SAT := by
      rintro ⟨σ, h⟩; simp [Cslib.Logic.PL.CNF.eval, Cslib.Logic.PL.Clause.eval] at h
    exact hunsat ((hdec _).mp ((hacc _).mpr ((hacc _).mp ((hdec _).mpr hsat))))
  refine ⟨M, k, hdec, hk, hq, fun w ↦ ⟨?_, h1 w⟩⟩
  obtain ⟨m, hm, -, heq, -, -⟩ := h4 w
  rw [heq]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exfalso
    apply hq
    have : (run M w 0).state = M.q0 := by
      show (init M w).state = M.q0
      unfold init; split <;> rfl
    rw [← this]; exact hm
  · exact_mod_cast hpos

/-- Inference 6: two rules. R₁ (1-bit step-by-step reading, one cell per step) on the delivered M is: while not halted the next configuration is one step; ℛ(R₁) (bounding the reading time within ≤ U) is: t_M(w) ≤ U and every segment of the run is ≤ U; execution remains step. Both hold on M without conflict; the Layer-2 loop is handled separately. -/
theorem reasoning6_two_rules :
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
          (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, h3a, h1, fun w a b _ hb ↦ le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))⟩

/-- Five Links: the parts that fall on the delivered machine M:
  Link 1: the delivered M must compress — fitting within U for all n (steps221_one_M), with arbitrarily long instances still halting in ≤ U;
  Link 2: execution remains a computation, one cell per step (step), amount = step count t_M(w);
  Link 3 (mathematical half): the actual computation falls within U, every input halting in ≤ U steps;
  Link 4 (two rules): R₁ is step, ℛ(R₁) is t_M(w) ≤ U.
  The Layer-2 tasks and loops (Link 3 no-last-round, Link 4 loop, Link 5 no halting exit,
  Propositions H, I, K, Region C) are handled in the Audit layer rather than written as machine non-termination.
  Here we record only the verified machine-level conjuncts.
  Link 5 explicitly notes "this is neither non-terminating computation nor halting after some fixed step count", so non-termination is not written here. -/
theorem five_rings_on_delivered :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          -- Link 1
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- Link 2
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧ tM M w = (m : ENat)) ∧
          -- Link 3 (mathematical half)
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          -- Link 4 (two rules)
          (∀ w : List Bool, tM M w ≤ U k w.length) := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h8, h3a, fun w ↦ ?_, h7b, h1⟩
  obtain ⟨m, hm, hmin, heq, -, -⟩ := h4 w
  exact ⟨m, hm, hmin, heq⟩

end PCNPStep2

#print axioms PCNPStep2.sec24_order
#print axioms PCNPStep2.reasoning1_in_E
#print axioms PCNPStep2.reasoning2_n_appears
#print axioms PCNPStep2.reasoning3_no_adapt
#print axioms PCNPStep2.reasoning4_le_U
#print axioms PCNPStep2.reasoning5_not_instant
#print axioms PCNPStep2.reasoning6_two_rules
#print axioms PCNPStep2.five_rings_on_delivered
