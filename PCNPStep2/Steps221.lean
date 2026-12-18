import PCNPStep2.HybridStop

/-!
  Item-by-item check of the eight steps of 2.2.1.
  Subject: the delivered machine M (8.2: delivering it delivers a shortcut), with M and k extracted via delivery_is_shortcut
  and satDeciderOfClay. Every lemma starts purely from the delivery step without introducing new objects.
  No sorry, no new def/abbrev/encodings, no archive-detours imports.
  Does not state or derive P_C_NP_Core, Bounce_8_2, or Bounce_8_3.
  The engine half is never written as "run never halts". Layer (2) is the task itself, which M must complete, not M itself.
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Step 1 (Cook 1.3, 2.1): on the delivered M, the running time of the computation does not exceed U = n^k+k. -/
theorem step221_first :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ w : List Bool, tM M w ≤ U k w.length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  exact ⟨M, k, hdec, hk, fun w ↦
    (le_sSup ⟨w, rfl, rfl⟩ : tM M w ≤ TM M w.length).trans (hk w.length)⟩

/-- Step 2 (1.6): no extra object introduced. This M is the shortcut delivered at 8.2 (deciding SAT); on it,
  `Delivered` is literally Cook 1.3's `RunsInPolynomialTime` for its own T_M (Layer 1).
  The two layers are kept separate: this property is not conflated with compression or with the Layer-2 task. -/
theorem step221_second :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧ RunsInPolynomialTime M := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  exact ⟨M, k, hdec, hk, (runsInPolynomialTime_iff_delivered M).mpr ⟨k, hk⟩⟩

/-- Step 3 (Cook 1.2, 1.1): the process is M's own run; while not halted, the next configuration is one
  step (one cell per step); once halted, the configuration sequence stays stationary. -/
theorem step221_third :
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
          (∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
            (run M w (m + j)).IsHalting) := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, ?_, ?_⟩
  · intro w m h
    show (if h' : (run M w m).IsHalting then run M w m else step M (run M w m) h') = _
    rw [dif_neg h]
  · intro w m j hm
    induction j with
    | zero => simpa using hm
    | succ j ih =>
      have e : run M w (m + (j + 1)) = run M w (m + j) := by
        change run M w ((m + j) + 1) = _
        simp only [run, ih, dite_true]
      rw [e]; exact ih

/-- Step 4 (Cook 1.3): the step count of this process is t_M(w) (first halting step of run), bounded by
  T_M(|w|), which by Delivered must be ≤ U. -/
theorem step221_fourth :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧
            tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, fun w ↦ ?_⟩
  have hle : tM M w ≤ TM M w.length := le_sSup ⟨w, rfl, rfl⟩
  have hfin : tM M w ≤ U k w.length := hle.trans (hk w.length)
  have hne : ∃ n, (run M w n).IsHalting := by
    by_contra h
    push Not at h
    have : tM M w = ⊤ := by
      unfold tM
      have e : {n : ℕ | (run M w n).IsHalting} = ∅ := by ext n; simp [h n]
      rw [e, Set.image_empty, sInf_empty]
    rw [this] at hfin
    exact absurd (lt_of_le_of_lt hfin (ENat.natCast_lt_top _)) (lt_irrefl _)
  classical
  have heq : tM M w = (Nat.find hne : ENat) := by
    apply le_antisymm
    · exact sInf_le ⟨Nat.find hne, Nat.find_spec hne, rfl⟩
    · unfold tM
      refine le_sInf ?_
      rintro _ ⟨j, hj, rfl⟩
      exact Nat.cast_le.mpr (Nat.find_min' hne hj)
  refine ⟨Nat.find hne, Nat.find_spec hne, fun j hj ↦ Nat.find_min hne hj, heq, hle, ?_⟩
  rw [← heq]; exact hfin

/-- Step 5: n already appears in U = n^k+k and holds for all n (written verbatim as n^k+k). -/
theorem step221_fifth :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          ∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat) := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  exact ⟨M, k, hdec, hk⟩

/-- Step 6 (Lemmas 2-3): "for all n" means ℕ has no largest element: for any finished N,
  N+1 is still in ℕ, and there is a SAT instance longer than N on which the delivered M must still run in ≤ U steps. -/
theorem step221_sixth :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ N : ℕ, N < N + 1) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            tM M (Cslib.Complexity.encCNF φ) ≤ U k (Cslib.Complexity.encCNF φ).length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, fun N ↦ Nat.lt_succ_self N, fun N ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := encCNF_length_unbounded N
  exact ⟨φ, hφ, (le_sSup ⟨_, rfl, rfl⟩ : tM M _ ≤ TM M _).trans (hk _)⟩

/-- Step 7 (1.1, 1.3): once k is fixed it does not vary with n (∃ k before ∀ n); at each n, n^k+k is finite;
  one step is always one step; thus for every n (every input w), this computation is compressed to halt within ≤ U steps.
  Compression follows from this step rather than being added as an external object. -/
theorem step221_seventh :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, fun n ↦ ENat.natCast_lt_top _, ?_, propA_run M k hk⟩
  intro w m h
  show (if h' : (run M w m).IsHalting then run M w m else step M (run M w m) h') = _
  rw [dif_neg h]

/-- Step 8 (from Steps 6 and 7): every n is a concrete finite length;
  fitting into U at that n acts on that finite length (U k n < ⊤: approaching, not already infinite compression);
  n has no fixed upper bound: for every finished N there is a longer instance on which the delivered M
  still halts and decides within ≤ U steps at the same fixed k. As n grows, this compression approaches
  infinite compression; the subject is this compression, not n. -/
theorem step221_eighth :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, fun n ↦ ENat.natCast_lt_top _, fun N ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := encCNF_length_unbounded N
  exact ⟨φ, hφ, propA_run M k hk _⟩

/-- Collision: on the same delivered M and fixed k, the two sides meet.
  Mathematical side (Step 6): no largest natural number; for every N there is a longer SAT instance.
  Clay rules side (1.1-1.3): one step per cell is step (1.1); configuration sequence stationary after halting (1.2);
  for all n, T_M(n) ≤ n^k+k (1.3). Together (Steps 3, 4, 7): on every input, this computation
  halts within ≤ U steps with step count t_M(w). Compression is not an external object (Step 7). -/
theorem collision_221 :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          -- Mathematical side
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) ∧
          -- Clay rules side
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
            (run M w (m + j)).IsHalting) ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          -- Where both sides meet
          ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ tM M w = (m : ENat) ∧
            (m : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, encCNF_length_unbounded, ?_, ?_, hk, fun w ↦ ?_⟩
  · intro w m h
    show (if h' : (run M w m).IsHalting then run M w m else step M (run M w m) h') = _
    rw [dif_neg h]
  · intro w m j hm
    induction j with
    | zero => simpa using hm
    | succ j ih =>
      have e : run M w (m + (j + 1)) = run M w (m + j) := by
        change run M w ((m + j) + 1) = _
        simp only [run, ih, dite_true]
      rw [e]; exact ih
  · have hle : tM M w ≤ TM M w.length := le_sSup ⟨w, rfl, rfl⟩
    have hfin : tM M w ≤ U k w.length := hle.trans (hk w.length)
    have hne : ∃ n, (run M w n).IsHalting := by
      obtain ⟨m, hm, _⟩ := propA_run M k hk w
      exact ⟨m, hm⟩
    classical
    have heq : tM M w = (Nat.find hne : ENat) := by
      apply le_antisymm
      · exact sInf_le ⟨Nat.find hne, Nat.find_spec hne, rfl⟩
      · unfold tM
        refine le_sInf ?_
        rintro _ ⟨j, hj, rfl⟩
        exact Nat.cast_le.mpr (Nat.find_min' hne hj)
    exact ⟨Nat.find hne, Nat.find_spec hne, heq, heq ▸ hfin⟩

end PCNPStep2

#print axioms PCNPStep2.step221_first
#print axioms PCNPStep2.step221_second
#print axioms PCNPStep2.step221_third
#print axioms PCNPStep2.step221_fourth
#print axioms PCNPStep2.step221_fifth
#print axioms PCNPStep2.step221_sixth
#print axioms PCNPStep2.step221_seventh
#print axioms PCNPStep2.step221_eighth
#print axioms PCNPStep2.collision_221

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- All eight steps of 2.2.1 and the collision on the same delivered M and fixed k (extracted once).
  Steps 1 through 8 and collision assembled together.
  All conjuncts share the same M and k. -/
theorem steps221_one_M :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          -- Step 1
          Delivered M k ∧ (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          -- Step 2
          RunsInPolynomialTime M ∧
          -- Step 3
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
            (run M w (m + j)).IsHalting) ∧
          -- Step 4
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧
            tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length) ∧
          -- Step 5
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          -- Step 6
          (∀ N : ℕ, N < N + 1) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            tM M (Cslib.Complexity.encCNF φ) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- Step 7
          (∀ n : ℕ, U k n < ⊤) ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          -- Step 8
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- Collision: mathematical side
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  have h1 : ∀ w : List Bool, tM M w ≤ U k w.length := fun w ↦
    (le_sSup ⟨w, rfl, rfl⟩ : tM M w ≤ TM M w.length).trans (hk w.length)
  have h3a : ∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
      run M w (m + 1) = step M (run M w m) h := by
    intro w m h
    show (if h' : (run M w m).IsHalting then run M w m else step M (run M w m) h') = _
    rw [dif_neg h]
  have h3b : ∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
      (run M w (m + j)).IsHalting := by
    intro w m j hm
    induction j with
    | zero => simpa using hm
    | succ j ih =>
      have e : run M w (m + (j + 1)) = run M w (m + j) := by
        change run M w ((m + j) + 1) = _
        simp only [run, ih, dite_true]
      rw [e]; exact ih
  have h4 : ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
      (∀ j < m, ¬ (run M w j).IsHalting) ∧
      tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length := by
    intro w
    have hle : tM M w ≤ TM M w.length := le_sSup ⟨w, rfl, rfl⟩
    have hne : ∃ n, (run M w n).IsHalting := by
      obtain ⟨m, hm, _⟩ := propA_run M k hk w
      exact ⟨m, hm⟩
    classical
    have heq : tM M w = (Nat.find hne : ENat) := by
      apply le_antisymm
      · exact sInf_le ⟨Nat.find hne, Nat.find_spec hne, rfl⟩
      · unfold tM
        refine le_sInf ?_
        rintro _ ⟨j, hj, rfl⟩
        exact Nat.cast_le.mpr (Nat.find_min' hne hj)
    exact ⟨Nat.find hne, Nat.find_spec hne, fun j hj ↦ Nat.find_min hne hj, heq, hle,
      heq ▸ h1 w⟩
  refine ⟨M, k, hdec, hk, h1, (runsInPolynomialTime_iff_delivered M).mpr ⟨k, hk⟩, h3a, h3b,
    h4, hk, fun N ↦ Nat.lt_succ_self N, fun N ↦ ?_, fun n ↦ ENat.natCast_lt_top _,
    propA_run M k hk, fun N ↦ ?_, encCNF_length_unbounded⟩
  · obtain ⟨φ, hφ⟩ := encCNF_length_unbounded N
    exact ⟨φ, hφ, h1 _⟩
  · obtain ⟨φ, hφ⟩ := encCNF_length_unbounded N
    exact ⟨φ, hφ, propA_run M k hk _⟩

end PCNPStep2

#print axioms PCNPStep2.steps221_one_M
