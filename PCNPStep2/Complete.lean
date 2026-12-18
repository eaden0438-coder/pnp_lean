import PCNPStep2.Steps24R
import PCNPStep2.StuckAtDelivery

/-!
  Complete assembly: collects the verified items in manuscript order into a single theorem.
  First half: on the single delivered M and k (extracted once via steps221_one_M). Second half: stuck_at_delivery
  (8.1-8.3, where Propositions F/G and the loop items stop).
  Assembles only proved lemmas and their proofs; no sorry, no new def/abbrev/encodings, no archive-detours imports.
  Records stuck_at_delivery as a proved step along the derivation chain.
  Items from 2.2.3, Inferences 2-4, Lemmas 1-5, Proposition A, and the five links on M match the conjuncts noted in comments below.
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem pcnp_lean_complete (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          -- 2.2.1 item 1
          (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          -- 2.2.1 item 2
          RunsInPolynomialTime M ∧
          -- 2.2.1 item 3; Five Links, link 2
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
            (run M w (m + j)).IsHalting) ∧
          -- 2.2.1 item 4; Five Links, link 2
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧
            tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length) ∧
          -- 2.2.1 item 5; 2.2.3; Inferences 2, 4
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          -- 2.2.1 item 6; 2.2.4 item 2; Inferences 2, 3
          (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            tM M (Cslib.Complexity.encCNF φ) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- 2.2.1 item 7; Inference 3; math half of Five Links, link 3
          (∀ n : ℕ, U k n < ⊤) ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          -- 2.2.1 item 8
          -- Proposition A; Five Links, link 1
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- Collision, mathematical side
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) ∧
          -- 2.2.2; 2.4: n comes first, initial configuration, state q0
          (∀ w : List Bool, run M w 0 = init M w ∧ (run M w 0).state = M.q0) ∧
          -- 2.2.4 item 3
          (∀ N : ℕ, ∀ w : List Bool, w.length = N →
            ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k N) ∧
          -- 2.3(L289–299)
          (∀ (w : List Bool) (j : ℕ), (j : ENat) ≤ tM M w →
            ∃ c : ℕ, ((j + c : ℕ) : ENat) = tM M w ∧ (c : ENat) ≤ U k w.length) ∧
          -- 2.3.1; Inference 4
          (∀ k' : ℕ, k ≤ k' → Delivered M k') ∧
          -- 2.3.2 steps 1-4; 2.3.3; 2.4 C₁, C₂; Proposition E;
          -- ℛ(R₁) of Inference 6
          (∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length) ∧
          -- 2.3.2 step 5, up to each written i; "no last round" is at stuck_at_delivery
          (∀ (w : List Bool) (s : ℕ → ℕ) (i : ℕ), s i < s (i + 1) →
            ((s (i + 1) : ℕ) : ENat) ≤ tM M w →
            1 ≤ s (i + 1) - s i ∧ ((s (i + 1) - s i : ℕ) : ENat) ≤ U k w.length) ∧
          -- Inference 1; Lemma 1
          ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ Millennium.ClayPVersusNP) ∧
          -- Inference 5: not already instantaneous
          (¬ M.IsHaltingState M.q0 ∧ ∀ w : List Bool, 1 ≤ tM M w ∧ tM M w ≤ U k w.length) ∧
          -- Propositions C, D
          (∀ (w : List Bool) (b : ℕ), (b : ENat) ≤ tM M w → (b : ENat) ≤ U k w.length)
    ) ∧ (
    -- 8.1-8.3: stuck_at_delivery; Propositions F, G, H, loop of I,
    -- Five Links link 3 ("no last round") through link 5, Propositions K, B stop here
    (
    -- (= end)
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay,
      -- 8.1: there exists a cut-free proof (exists_cutFree_proof),
      ∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧
        -- 8.2: containing an exs step delivering term t (delivery_8_2)
        ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
          (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
          (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs d) q.derivation ∧
          -- From this step (delivery_two_halves): delivering it delivers a shortcut deciding SAT
          ∃ (M : TuringMachine Bool) (k : ℕ),
            (∀ φ : Cslib.Logic.PL.CNF ℕ,
              Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
            -- Delivering the final T_M satisfying U
            Delivered M k ∧
            -- Mathematical half
            (∀ w : List Bool, ∃ m : ℕ,
              (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
            -- The engine half does not collapse to "run never halts" (not non-termination of the machine);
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
  have hseg : ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length :=
    fun w a b _ hb ↦ le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))
  refine ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, hnomax, h6b, h7a, h7b, h8, hcol,
    fun w ↦ ⟨rfl, ?_⟩, fun N w hw ↦ hw ▸ h7b w, fun w j hj ↦ ?_, hkmono, hseg,
    fun w s i hlt hb ↦ ⟨by omega, ?_⟩, ⟨⟨p⟩, delivery_is_shortcut ⟨p⟩⟩,
    ⟨hq, fun w ↦ ⟨hpos w, h1 w⟩⟩, fun w b hb ↦ hb.trans (h1 w)⟩
  · show (init M w).state = M.q0
    unfold init; split <;> rfl
  · obtain ⟨m, -, -, heq, -, hmU⟩ := h4 w
    rw [heq] at hj
    have hjm : j ≤ m := by exact_mod_cast hj
    refine ⟨m - j, by rw [heq]; congr 1; omega, le_trans ?_ hmU⟩
    exact_mod_cast Nat.sub_le m j
  · exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (hb.trans (h1 w))

end PCNPStep2

#print axioms PCNPStep2.pcnp_lean_complete
