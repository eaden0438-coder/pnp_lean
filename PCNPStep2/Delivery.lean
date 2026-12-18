/-
  Position of the 8.1 "delivery step" in derivations of E (statements only).
  8.1: a proof within E that reaches the step delivering = or ≠ must speak against U.
  8.2: a proof aiming at = meets the step delivering the final T_M; giving it gives a shortcut.
  8.3: a proof aiming at ≠ meets the step making the final judgement that no such machine exists.
  The derivation tree is an object of the proof system itself, with no extra objects introduced.
  Here `StepOf` says only that s is a step inside derivation D, built from Foundation's nine LK rules;
  all other items are Prop abbreviations. No sorry, no axioms, no proofs.
-/
import PCNPStep2.Statements

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

universe u

/-- "s is a step inside derivation D": follows Foundation `LK.Derivation` rules from D to a premise.
  Uses only the proof rules of E, introducing no external objects. -/
inductive StepOf {L : Language.{u}} {Θ : LK.Sequent L} (s : ⊢ᴸᴷ¹ Θ) :
    {Γ : LK.Sequent L} → ⊢ᴸᴷ¹ Γ → Prop
  | refl : StepOf s s
  | cutL {Γ Δ : LK.Sequent L} {φ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (e : ⊢ᴸᴷ¹ Δ + ⦃∼φ⦄) :
      StepOf s d → StepOf s (LK.Derivation.cut d e)
  | cutR {Γ Δ : LK.Sequent L} {φ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (e : ⊢ᴸᴷ¹ Δ + ⦃∼φ⦄) :
      StepOf s e → StepOf s (LK.Derivation.cut d e)
  | contraction {Γ : LK.Sequent L} {φ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ, φ⦄) :
      StepOf s d → StepOf s (LK.Derivation.contraction d)
  | weakening {Γ : LK.Sequent L} {φ : Proposition L} (d : ⊢ᴸᴷ¹ Γ) :
      StepOf s d → StepOf s (LK.Derivation.weakening (φ := φ) d)
  | or {Γ : LK.Sequent L} {φ ψ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ, ψ⦄) :
      StepOf s d → StepOf s (LK.Derivation.or d)
  | andL {Γ : LK.Sequent L} {φ ψ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (e : ⊢ᴸᴷ¹ Γ + ⦃ψ⦄) :
      StepOf s d → StepOf s (LK.Derivation.and d e)
  | andR {Γ : LK.Sequent L} {φ ψ : Proposition L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (e : ⊢ᴸᴷ¹ Γ + ⦃ψ⦄) :
      StepOf s e → StepOf s (LK.Derivation.and d e)
  | all {Γ : LK.Sequent L} {φ : Semiproposition L 1} (d : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free φ⦄) :
      StepOf s d → StepOf s (LK.Derivation.all d)
  | exs {Γ : LK.Sequent L} {φ : Semiproposition L 1} {t : SyntacticTerm L}
      (d : ⊢ᴸᴷ¹ Γ + ⦃φ/[t]⦄) :
      StepOf s d → StepOf s (LK.Derivation.exs d)

/-- 8.1/8.2 delivery step (towards =): every cut-free proof of φ_Clay in E contains an exs step
  introducing the leading existential quantifier of φ_Clay with a delivered term t (the machine). -/
abbrev Delivery_8_2 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
    ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
      (s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs s) p.derivation

/-- 8.2 bounce-back: no such step can occur. The delivered t together with its premise is the shortcut delivery position
  (addressed by Propositions A/A', B, F, I). -/
abbrev Bounce_8_2 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
    ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
      (s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      ∃¹ ψ = Rewriting.emb φ_Clay → ¬ StepOf (LK.Derivation.exs s) p.derivation

/-- 8.1/8.3 final-judgement step (towards ≠): every cut-free proof of ∼φ_Clay in E contains an all step
  making the final judgement "no such k" for an arbitrary machine. -/
abbrev Delivery_8_3 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →
    ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
      (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
      (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) p.derivation

/-- 8.3 bounce-back: no such step can occur (still bounded by U, with the contrasted machine falling under Proposition A, Proposition G layer 2, H). -/
abbrev Bounce_8_3 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →
    ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
      (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
      ∀¹ ψ = Rewriting.emb (∼φ_Clay) → ¬ StepOf (LK.Derivation.all s) p.derivation

end PCNPStep2
