/- draft (not in build): Clay-rule derivability, under .
   A derivation under Clay rules = a cut-free LK derivation from 𝗣𝗔's axioms (math base rules; 𝗣𝗔 is my encoding)
   in which completing any step that fills or judges a t cell (a quantifier over t whose body begins with the
   clock U = |x|^k + k, Clay 1.3) carries that cell's computation to completion under 1-bit stepping and 1-bit reading
   with the time compression (1.1, 1.2; 命题 I, paper L51/L851).
   The definition names no σ_SAT, T or φ_Clay. It names only the clock graph polyBoundGraph (Clay 1.3's U), and
   polyBound inside the completion clause. φ_Clay / acceptsWithin unchanged. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-- “这一格 t 算完”: the cell's computation ends inside U with no reading left, at an amount j short of U. -/
def tCellCompleted : Prop := ∃ x k j : ℕ, j < polyBound x k ∧ polyBound x k - j = 0

/-- Clay-rule derivability. -/
def ClayDerives (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ,
    -- math base rules: a derivation from 𝗣𝗔's axioms (p.axioms ⊆ 𝗣𝗔); cut-free (Hauptsatz normal form, L817–819)
    LK.Derivation.IsCutFree p.derivation ∧
    -- Clay 1.3 + 1.1/1.2 (paper 8.2 L821–823 “交出最后的 T_M”; 命题 I L51/L851): an exs step filling a t cell
    -- (∃t (U(t,a,b) ⋏ ρ)) is completed only with the cell computed to completion
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → tCellCompleted) ∧
    -- Clay 1.3 + 1.1/1.2 (paper 8.3 L825–827 “最后判定”; 命题 I): an all step judging a t cell
    -- (∀t ∼(U(t,a,b) ⋏ ρ)) is completed only with the cell computed to completion
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation → tCellCompleted)

/-! ### Sanity checks -/

/-- (completion clause) the 命题 I loop refutes completion: j < U leaves U − j > 0. Note: false by arithmetic alone. -/
theorem tCellCompleted_false : ¬ tCellCompleted := by
  rintro ⟨x, k, j, hj, h0⟩; omega

/-- tag for the one-step ⊤ derivation -/
def isVerumStep {Γ : LK.Sequent ℒₒᵣ} : ⊢ᴸᴷ¹ Γ → Bool
  | .verum => true
  | _ => false

theorem isVerumStep_of_stepOf {Θ Γ : LK.Sequent ℒₒᵣ} {s : ⊢ᴸᴷ¹ Θ} {D : ⊢ᴸᴷ¹ Γ}
    (h : StepOf s D) (hD : isVerumStep D = true) : isVerumStep s = true := by
  induction h with
  | refl => exact hD
  | _ => simp [isVerumStep] at hD

/-- the derivation of ⊤ from no axioms -/
def verumProof : 𝗣𝗔.Proof ⊤ := ⟨0, by simp, (LK.Derivation.verum : ⊢ᴸᴷ¹ ⦃(⊤ : Proposition ℒₒᵣ)⦄)⟩

/-- (a) not empty: ⊤ is Clay-derivable (no axioms, the one-step verum derivation, no t cell). -/
theorem clayDerives_verum : ClayDerives ⊤ := by
  refine ⟨verumProof, LK.Derivation.IsCutFree.verum, ?_, ?_⟩
  · intro Γ a b ρ τ d h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this
  · intro Γ a b ρ s h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this

/-! ### Endpoints (the weak conclusion and the old ¬(𝗣𝗔 ⊢ …) endpoints are related only in comments:
    ClayDerives φ → 𝗣𝗔 ⊢ φ, so ¬(𝗣𝗔 ⊢ φ) → ¬ClayDerives φ; the converse is not claimed.) -/

theorem clay_ne_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerives (∼σ_SAT) := by
  rintro ⟨p, hp, hExs, hAll⟩
  -- proved first descent (8.3 in the Clay environment): the outer ∀e judgement step of ∼σ_SAT
  obtain ⟨Γ₀, ψ₀, s₀, hψ₀, hs₀⟩ := clay_delivery_8_3 hCon p hp
  -- needed: a completed all step of p judging the innermost t cell of ∼σ_SAT (∀e ∀k ∃x ∀t ∼(U ⋏ ρ))
  have hStep : ∃ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
      (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
            Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
      StepOf (LK.Derivation.all s) p.derivation := by
    trace_state
    sorry
  obtain ⟨Γ, a, b, ρ, s, hs⟩ := hStep
  exact tCellCompleted_false (hAll Γ a b ρ s hs)

theorem clay_eq_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerives σ_SAT := by
  rintro ⟨p, hp, hExs, hAll⟩
  -- proved first descent (8.2 in the Clay environment): the outer ∃e delivery step of σ_SAT
  obtain ⟨Γ₀, ψ₀, t₀, d₀, hψ₀, hd₀⟩ := clay_delivery_8_2 hCon p hp
  -- needed: a completed exs step filling the innermost t cell (∃e ∃k ∀x ∃t (U ⋏ ρ))
  have hStep : ∃ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
      (τ : SyntacticTerm ℒₒᵣ)
      (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
      StepOf (LK.Derivation.exs d) p.derivation := by
    trace_state
    sorry
  obtain ⟨Γ, a, b, ρ, τ, d, hs⟩ := hStep
  exact tCellCompleted_false (hExs Γ a b ρ τ d hs)

theorem clay_core (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerives σ_SAT ∧ ¬ ClayDerives (∼σ_SAT) :=
  ⟨clay_eq_end hCon, clay_ne_end hCon⟩
#print axioms clayDerives_verum
#print axioms tCellCompleted_false
end PCNPStep2
