import PCNPStep2.Steps24R
import PCNPStep2.StuckAtDelivery

/-!
  Streamlined version: keeps only the steps that genuinely derive results, omitting repetitions.
  The core of the eight steps is steps 3, 4, 6, 8; plus Inference 5 (not already instantaneous),
  2.3.1 (not locking k: a genuine arithmetic derivation), and stuck_at_delivery (both ends stop at the delivery step).
  Step 8 collects the unbounded-length, fixed-k compression statement.
  Assembles only proved lemmas and their proofs; no sorry, no new def/abbrev/encodings, no archive-detours imports.
  Records stuck_at_delivery as a proved step along the derivation chain.
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem pcnp_lean_simplified (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          -- 2.2.1 item 3 (1.1-1.2): one step per cell, stationary after halting
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
            (run M w (m + j)).IsHalting) ∧
          -- 2.2.1 item 4: step count is t_M(w), within T_M, ≤ U
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧
            tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length) ∧
          -- 2.2.1 item 6: no largest n
          (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
          -- 2.2.1 item 8: U is always finite, instances can be arbitrarily long,
          -- still halting in ≤ U steps at the same k
          (∀ n : ℕ, U k n < ⊤) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- 2.3.1: does not lock k
          (∀ k' : ℕ, k ≤ k' → Delivered M k') ∧
          -- Inference 5: not already instantaneous, 0 < t_M ≤ U
          (¬ M.IsHaltingState M.q0 ∧ ∀ w : List Bool, 1 ≤ tM M w ∧ tM M w ≤ U k w.length)
    ) ∧ (
    -- 8.1–8.3(L817–829):stuck_at_delivery
    (
    -- (= end)
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay,
      -- 8.1: there exists a cut-free proof (exists_cutFree_proof),
      ∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧
        -- 8.2: containing an exs step delivering term t (delivery_8_2)
        ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
          (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
          (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs d) q.derivation ∧
          -- From this step (delivery_two_halves): delivering it delivers a shortcut
          ∃ (M : TuringMachine Bool) (k : ℕ),
            (∀ φ : Cslib.Logic.PL.CNF ℕ,
              Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
            -- Delivering the final T_M satisfying U
            Delivered M k ∧
            -- Mathematical half
            (∀ w : List Bool, ∃ m : ℕ,
              (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
            -- The engine half does not collapse onto run ("not non-terminating computation");
            -- this stopping point is the exact content proved here
            (∀ φ : Cslib.Logic.PL.CNF ℕ, φ ∈ Cslib.Complexity.SAT →
              ∃ n : ℕ, (run M (Cslib.Complexity.encCNF φ) n).IsHalting)) ∧
    -- (≠ end)
    (∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),
      -- 8.1: there exists a cut-free proof (exists_cutFree_proof),
      ∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧
        -- 8.3: containing an all step making the final judgement "no such k" for arbitrary machine (delivery_8_3)
        (∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
          (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
          (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) q.derivation) ∧
        -- Content of this judgement is that the Clay P=NP statement fails (delivery_ne_is_judgement;
        -- records only the delivered content without asserting that it holds)
        (𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP))
    )) := by
  refine ⟨?_, stuck_at_delivery hCon⟩
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  have hnomax : ¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N := by
    rintro ⟨N, hN⟩; exact absurd (hN (N + 1)) (by omega)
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
  have hpos : ∀ w : List Bool, 1 ≤ tM M w := by
    intro w
    obtain ⟨m, hm, -, heq, -, -⟩ := h4 w
    rw [heq]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exfalso; apply hq
      have : (run M w 0).state = M.q0 := by
        show (init M w).state = M.q0
        unfold init; split <;> rfl
      rw [← this]; exact hm
    · exact_mod_cast hm0
  have hkmono : ∀ k' : ℕ, k ≤ k' → Delivered M k' := by
    intro k' hkk n
    refine (hk n).trans ?_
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
  exact ⟨M, k, hdec, hk, h3a, h3b, h4, hnomax, h7a, h8, hkmono, hq, fun w ↦ ⟨hpos w, h1 w⟩⟩

end PCNPStep2

#print axioms PCNPStep2.pcnp_lean_simplified
