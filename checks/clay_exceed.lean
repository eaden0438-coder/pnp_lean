/- statement file (checks, not in build). STOPPED at the trigger: see `trigger_stop`.
   W₀(n): the paper names it but gives no formula: L590 “设 W₀ 是计算环节里的一个计算量”, L192 “真正去做那件事的
   计算的运行时间”, L70 “真正去做那件事的格局序列（1.2）的步数”. The t-cell step data (a, b, τ, ρ) carries only the
   clock slot t (= U on the line, formula_step_t_is_target) and acceptsWithin e x t (a run cut off at fuel t);
   no run-time quantity of "the work" is in the data or in the build's arithmetic side. So W₀ appears below as a
   parameter `W0 : ℕ → ℕ`, explicitly NOT derived from the data. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-- one reading suffices at white-box instance x (. -/
def fitsU (W0 : ℕ → ℕ) (x k : ℕ) : Prop := W0 x ≤ polyBound x k

/-- 命题 F chain at x, k (L590–603): started only when W₀ exceeds U; 1.2 (L598 “C(W_i) 自己是一次计算”) and
    1.3 (“又要求 C(W_{i+1}) ≤ U”) give round i+1 from round i. -/
inductive FChain (W0 : ℕ → ℕ) (x k : ℕ) : ℕ → Prop
  | start : polyBound x k < W0 x → FChain W0 x k 0
  | next {i : ℕ} : FChain W0 x k i → FChain W0 x k (i + 1)

/-- a last round: a round with no next round. -/
def lastRound (W0 : ℕ → ℕ) (x k : ℕ) : Prop := ∃ i, FChain W0 x k i ∧ ¬ FChain W0 x k (i + 1)

/-- 命题 F (once triggered, no last round). Proof is the `next` constructor: see self-check. -/
theorem no_lastRound (W0 : ℕ → ℕ) (x k : ℕ) : ¬ lastRound W0 x k :=
  fun ⟨_, h, hn⟩ => hn (.next h)

/-- the chain is really triggered when W₀ exceeds U (not empty). -/
theorem fchain_of_exceed (W0 : ℕ → ℕ) (x k : ℕ) (h : polyBound x k < W0 x) : ∀ i, FChain W0 x k i
  | 0 => .start h
  | i + 1 => .next (fchain_of_exceed W0 x k h i)

/-- “这一格 t 算完” at x, k: one reading (W₀ ≤ U), or a last round of the 命题 F chain. -/
def cellDone (W0 : ℕ → ℕ) (x k : ℕ) : Prop := fitsU W0 x k ∨ lastRound W0 x k

theorem cellDone_iff (W0 : ℕ → ℕ) (x k : ℕ) : cellDone W0 x k ↔ fitsU W0 x k :=
  ⟨fun h => h.resolve_right (no_lastRound W0 x k), Or.inl⟩

/-- N2 at n = 1 needs W₀(1) ≤ U(1,k) = 1 + k: a fact about W₀, which the data does not supply. -/
theorem n1_finishes (W0 : ℕ → ℕ) (x k : ℕ) (hx : inputLen x = 1) (h : W0 x ≤ 1 + k) : cellDone W0 x k :=
  Or.inl (by unfold fitsU polyBound; rw [hx]; simpa using h)

/-- Trigger (n 超出上限): for each k some white-box n has W₀(n) > U(n,k). STOP: for a parameter W₀
    this is not provable (W0 := fun _ => 0 refutes it); proving it for the run time of a given SAT decider is a
    lower bound (SAT ∉ P shape), excluded. -/
theorem trigger_stop (W0 : ℕ → ℕ) : ∀ k, ∃ x, polyBound x k < W0 x := by
  sorry

/-- Clay-rule derivability with this clause (exs / all t-cell steps as in the earlier file, values of a, b). -/
def ClayDerivesX (W0 : ℕ → ℕ) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ,
    LK.Derivation.IsCutFree p.derivation ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∀ (e : Fin 1 → ℕ) (f : ℕ → ℕ),
            cellDone W0 (Semiterm.val (M := ℕ) e f a) (Semiterm.val (M := ℕ) e f b)) ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation →
          ∀ (e : Fin 1 → ℕ) (f : ℕ → ℕ),
            cellDone W0 (Semiterm.val (M := ℕ) e f a) (Semiterm.val (M := ℕ) e f b))

/-- endpoints: STOPPED (need the trigger at the step's own instances val a, val b; see report). -/
theorem clayX_eq_end (W0 : ℕ → ℕ) (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesX W0 σ_SAT := by
  sorry
theorem clayX_ne_end (W0 : ℕ → ℕ) (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesX W0 (∼σ_SAT) := by
  sorry

end PCNPStep2
#print axioms PCNPStep2.no_lastRound
#print axioms PCNPStep2.fchain_of_exceed
#print axioms PCNPStep2.cellDone_iff
#print axioms PCNPStep2.n1_finishes
