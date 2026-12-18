import PCNPStep2.ClayBound
import PCNPStep2.Delivery

/-!
  Two halves at the delivery step (hybrid environment E). Follows solely from delivery, reusing proved
  delivery_is_shortcut, satDeciderOfClay, propA_run, and the halting lemma.
  Does not claim to derive Bounce_8_2.
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- On the M and k given by the delivery step, both halves hold:
  the math half (1.3) bounds this computation within U; the engine half (1.1/1.2) "no last round" does not collapse onto run. -/
theorem delivery_two_halves :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          -- 8.2: the delivered machine remains in E; giving it gives a shortcut deciding SAT
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          -- 8.2: delivering the final T_M satisfying U
          Delivered M k ∧
          -- Mathematical half (1.3):
          -- On every w, the configuration sequence itself halts in ≤ U steps
          (∀ w : List Bool, ∃ m : ℕ,
            (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          -- The engine half does not collapse onto run ("layer 2 is not non-terminating computation";
          -- purely from definitions 1.1/1.2 and hdec, run halts on satisfiable instances)
          (∀ φ : Cslib.Logic.PL.CNF ℕ, φ ∈ Cslib.Complexity.SAT →
            ∃ n : ℕ, (run M (Cslib.Complexity.encCNF φ) n).IsHalting) := by
  intro p _ Γ ψ t d _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, propA_run M k hk, fun φ hφ => ?_⟩
  obtain ⟨n, hn⟩ := (hdec φ).mpr hφ
  exact ⟨n, Or.inl hn⟩

/- Remaining goal between this theorem and Bounce_8_2 (literally, after intro p hp Γ ψ t d hψ hs and extracting
   M k hdec hk hmath hengine from delivery_two_halves):

p : Theory.Proof 𝗭𝗙𝗖 φ_Clay
hp : LK.Derivation.IsCutFree p.derivation
Γ : LK.Sequent ℒₛₑₜ
ψ : Semiproposition ℒₛₑₜ 1
t : SyntacticTerm ℒₛₑₜ
d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄
hψ : ∃¹ ψ = Rewriting.emb φ_Clay
hs : StepOf d.exs p.derivation
M : TuringMachine Bool
k : ℕ
hdec : ∀ (φ : Cslib.Logic.PL.CNF ℕ), Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT
hk : Delivered M k
hmath : ∀ (w : List Bool), ∃ m, (run M w m).IsHalting ∧ ↑m ≤ U k w.length
hengine : ∀ φ ∈ Cslib.Complexity.SAT, ∃ n, (run M (Cslib.Complexity.encCNF φ) n).IsHalting
⊢ False
-/

end PCNPStep2

#print axioms PCNPStep2.delivery_two_halves
