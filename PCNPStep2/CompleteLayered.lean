/-
  pcnp_lean_complete split into three layers.
  Layer 1: derived purely from the Clay rules (RuleTheorems.lean), without p.
  Layer 2: under the "= proved" hypothesis (∀ p: 𝗭𝗙𝗖.Proof φ_Clay ...), conjuncts genuinely depending on the delivered M, k.
  Layer 3: under the "≠ proved" / ≠ sub-hypothesis, any judgement step s judges ∼T (Link 4), plus the ≠ side of stuck_at_delivery.
  pcnp_lean_complete is kept intact; no conjunct is dropped: the six items moved to Layer 1 (no largest n, unbounded instance length, finite U, one step per cell,
  stationary after halting, initial configuration) are stated for all machines / all k in Layer 1.
  No new def/abbrev/encodings.
-/
import PCNPStep2.RuleTheorems
import PCNPStep2.Complete

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Layer 1: derived purely from the rules, with no p and no =/≠ proved hypothesis (hCon only in Link 1). -/
theorem layer1_rules (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    -- No largest n
    (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
    -- Unbounded SAT instance length
    (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) ∧
    -- U is finite for every k and n
    (∀ k n : ℕ, U k n < ⊤) ∧
    -- One step per cell, for any machine
    (∀ (M : TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
      run M w (m + 1) = step M (run M w m) h) ∧
    -- Stationary after halting
    (∀ (M : TuringMachine Bool) (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
      (run M w (m + j)).IsHalting) ∧
    -- Initial configuration
    (∀ (M : TuringMachine Bool) (w : List Bool), run M w 0 = init M w ∧ (run M w 0).state = M.q0) ∧
    -- Does not lock k, for any machine
    (∀ (M : TuringMachine Bool) (k k' : ℕ), k ≤ k' → Delivered M k → Delivered M k') ∧
    -- stmtF_task: every n fits in U; numerical form of Propositions A/A'/B
    (∀ k : ℕ, ∀ x W : ℕ, ∃ r : ℚ, 0 < r ∧ r * (W : ℚ) ≤ (polyBound x k : ℚ)) ∧
    (∀ k : ℕ, ∀ r : ℚ, 0 < r → ∀ N : ℕ, ∃ x W : ℕ, N ≤ inputLen x ∧ (polyBound x k : ℚ) < r * (W : ℚ)) ∧
    -- Link 1 framework
    (¬ ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ (𝗭𝗙𝗖 ⊢ ∼φ_Clay))) ∧
    -- Link 3: φ_Clay is literally ∃e T(e)
    (Rewriting.emb φ_Clay =
      (∃¹ Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) : Proposition ℒₛₑₜ)) ∧
    -- Link 6 numerical layer and this step t
    (∀ t x k e, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) ∧
    (∀ k x : ℕ, ∃ t, t = polyBound x k ∧ polyBoundGraph.Evalb (t :> ![x, k])) :=
  ⟨rule_no_largest_n, rule_instances_unbounded, rule_U_finite, rule_one_step_per_cell,
    rule_halting_persists, rule_run_start, rule_delivered_mono,
    fun k => (rule_every_n_fits k).1, fun k => (rule_propA k).2.2,
    rule_frame hCon, rule_target_is_rules_target, formula_step_t_is_target, target_requirement_holds⟩

/-- Layer 2: under the "= proved" hypothesis, the conjuncts genuinely depending on the delivered M, k (from pcnp_lean_complete). -/
theorem layer2_eq_assumption (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          RunsInPolynomialTime M ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧
            tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length) ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            tM M (Cslib.Complexity.encCNF φ) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          (∀ N : ℕ, ∀ w : List Bool, w.length = N →
            ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k N) ∧
          (∀ (w : List Bool) (j : ℕ), (j : ENat) ≤ tM M w →
            ∃ c : ℕ, ((j + c : ℕ) : ENat) = tM M w ∧ (c : ENat) ≤ U k w.length) ∧
          (∀ k' : ℕ, k ≤ k' → Delivered M k') ∧
          (∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length) ∧
          (∀ (w : List Bool) (s : ℕ → ℕ) (i : ℕ), s i < s (i + 1) →
            ((s (i + 1) : ℕ) : ENat) ≤ tM M w →
            1 ≤ s (i + 1) - s i ∧ ((s (i + 1) - s i : ℕ) : ENat) ≤ U k w.length) ∧
          ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ Millennium.ClayPVersusNP) ∧
          (¬ M.IsHaltingState M.q0 ∧ ∀ w : List Bool, 1 ≤ tM M w ∧ tM M w ≤ U k w.length) ∧
          (∀ (w : List Bool) (b : ℕ), (b : ENat) ≤ tM M w → (b : ENat) ≤ U k w.length) := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, -, -, h4, h5, -, h6b, -, h7b, h8, -, -, hlen, h23, hkm, hseg,
    h5s, hZ, hR5, hCD⟩ := (pcnp_lean_complete hCon).1 p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, h1, hP, h4, h5, h6b, h7b, h8, hlen, h23, hkm, hseg, h5s, hZ, hR5, hCD⟩

/-- Layer 3: under the "≠ proved" / ≠ sub-hypothesis: every judgement step s judges ∼T (Link 4), plus the ≠ side of stuck_at_delivery. -/
theorem layer3_ne_assumption (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (∀ {ψ : Semiproposition ℒₛₑₜ 1}, ∀¹ ψ = Rewriting.emb (∼φ_Clay) →
      ψ = ∼(Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)) ∧
    (∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),
      ∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧
        (∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
          (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
          (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) q.derivation) ∧
        (𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP)) :=
  ⟨fun hψ => link4_judged_is_negT hψ, (stuck_at_delivery hCon).2⟩

/-- All three layers combined (no conjuncts dropped). -/
theorem pcnp_lean_layered (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    type_of% (layer1_rules hCon) ∧ type_of% (layer2_eq_assumption hCon) ∧
    type_of% (stuck_at_delivery hCon).1 ∧ type_of% (layer3_ne_assumption hCon) :=
  ⟨layer1_rules hCon, layer2_eq_assumption hCon, (stuck_at_delivery hCon).1, layer3_ne_assumption hCon⟩

end PCNPStep2

#print axioms PCNPStep2.layer1_rules
#print axioms PCNPStep2.layer2_eq_assumption
#print axioms PCNPStep2.layer3_ne_assumption
#print axioms PCNPStep2.pcnp_lean_layered
