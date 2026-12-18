/-
   
  Environment = the Clay environment itself: Peano arithmetic over ℕ (Foundation's 𝗣𝗔, no new definitions) + Clay rules 1.1-1.3.
  Rules 1.1-1.3 are not added as axioms: they are acceptsWithinFormula (fixed machine, one step per cell, 1.1/1.2)
  and polyBoundGraph (U = n^k+k, k independent of n, 1.3) inside σ_SAT_matrix. The target T(e) := ∃k∀x∃t σ_SAT_matrix is the "posed target",
  not an axiom; the problem sentence σ_SAT is literally ∃e T(e) (rfl). Neither T nor σ_SAT is assumed as an axiom.
  Framework: hCon : Entailment.Consistent 𝗣𝗔 (consistency of the rules, explicit hypothesis, not an axiom).
  This file contains only the proved results in the Clay PA environment.
-/
import PCNPStep2.CompleteLayered
import PCNPStep2.CutFreeConsistency
import Foundation.FirstOrder.Arithmetic.Schemata

open FFL FFL.FirstOrder

namespace PCNPStep2

/-- Layer 1 (Link 3 in the Clay environment): the problem sentence is literally ∃e T(e). -/
theorem clay_target_is_sigma :
    σ_SAT = ∃¹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) := rfl

/-- Layer 1 (Links 2/6 in the Clay environment): the matrix of T has t = U on the same t against SAT (no premises). -/
alias clay_target_matrix := formula_step_t_is_target

/-- Layer 3 (Link 4 in the Clay environment): an all-step introducing ∼σ_SAT judges ∼T itself. -/
theorem clay_link4 {ψ : Semiproposition ℒₒᵣ 1}
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT)) :
    ψ = Rewriting.emb (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1)) := by
  have : (∼σ_SAT : ArithmeticSentence) = ∀¹ ∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) := by
    rw [clay_target_is_sigma]; simp
  rw [this] at hψ
  simpa using hψ

/-- In the Clay environment: whenever 𝗣𝗔 ⊢ σ, there is a cut-free proof (Hauptsatz). -/
theorem clay_exists_cutFree_proof {σ : Sentence ℒₒᵣ} (h : 𝗣𝗔 ⊢ σ) :
    ∃ p : 𝗣𝗔.Proof σ, LK.Derivation.IsCutFree p.derivation := by
  obtain ⟨p⟩ := h
  exact ⟨⟨p.axioms, p.axioms_mem, (LK.Derivation.Canonical.hauptsatz p.derivation).val⟩,
    (LK.Derivation.Canonical.hauptsatz p.derivation).property⟩

/-- In the Clay environment: if deleting the conclusion remains derivable, this contradicts hCon. -/
lemma clay_not_drop_conclusion (hCon : Entailment.Consistent 𝗣𝗔) {σ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof σ)
    (e : ⊢ᴸᴷ¹ ((⦃σ⦄ + ∼p.axioms).map Rewriting.emb).filter (· ≠ Rewriting.emb σ)) : False := by
  have hle : ((⦃σ⦄ + ∼p.axioms).map Rewriting.emb).filter (· ≠ Rewriting.emb σ) ≤
      ∼LK.Sequent.embed p.axioms := by
    rw [Multiset.map_add, Multiset.filter_add]
    have h0 : (((⦃σ⦄ : Multiset (Sentence ℒₒᵣ)).map Rewriting.emb : LK.Sequent ℒₒᵣ)).filter
        (· ≠ Rewriting.emb σ) = 0 := by
      rw [Multiset.filter_eq_nil]; intro x hx; simpa [seq_one] using hx
    rw [h0, zero_add, LK.Sequent.embed, Multiset.map_tilde_comm]
    exact Multiset.filter_le _ _
  obtain ⟨e'⟩ := nonempty_derivation_of_le hle ⟨e⟩
  have hinc : Entailment.Inconsistent 𝗣𝗔 :=
    Theory.Proof.inconsistent_iff.mpr ⟨p.axioms, p.axioms_mem, ⟨e'⟩⟩
  exact hCon.not_inc hinc

/-- Layer 1, Link 1 in the Clay environment: under hCon, both ends cannot be derived simultaneously. -/
theorem clay_frame (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ((𝗣𝗔 ⊢ σ_SAT) ∧ (𝗣𝗔 ⊢ ∼σ_SAT)) := by
  rintro ⟨h1, h2⟩
  exact hCon.not_inc (Entailment.inconsistent_of_provable_of_unprovable h1 h2)

lemma emb_neg_σ_SAT_eq :
    Rewriting.emb (∼σ_SAT) =
      (∀¹ Rewriting.emb (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1)) : Proposition ℒₒᵣ) := by
  rw [clay_target_is_sigma]; simp

lemma emb_σ_SAT_eq :
    Rewriting.emb σ_SAT =
      (∃¹ Rewriting.emb (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) : Proposition ℒₒᵣ) := by
  rw [clay_target_is_sigma]; simp

/-- 8.2 in the Clay environment: every cut-free proof of σ_SAT contains an exs delivery step. -/
theorem clay_delivery_8_2 (hCon : Entailment.Consistent 𝗣𝗔) :
    ∀ p : 𝗣𝗔.Proof σ_SAT, LK.Derivation.IsCutFree p.derivation →
      ∃ (Γ : LK.Sequent ℒₒᵣ) (ψ : Semiproposition ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb σ_SAT ∧ StepOf (LK.Derivation.exs d) p.derivation := by
  intro p hp
  rcases principal_or_drop (Rewriting.emb σ_SAT) (by simp) (Or.inl ⟨_, emb_σ_SAT_eq⟩)
      (p.derivation : ⊢ᴸᴷ¹ (⦃σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, h, hs⟩ | ⟨Δ, ψ, s, h, hs⟩ | ⟨e⟩
  · exact ⟨Δ, ψ, t, s, h, hs⟩
  · rw [emb_σ_SAT_eq] at h; simp at h
  · exact (clay_not_drop_conclusion hCon p (Classical.choice e)).elim

/-- 8.3 in the Clay environment: every cut-free proof of ∼σ_SAT contains an all final-judgement step. -/
theorem clay_delivery_8_3 (hCon : Entailment.Consistent 𝗣𝗔) :
    ∀ p : 𝗣𝗔.Proof (∼σ_SAT), LK.Derivation.IsCutFree p.derivation →
      ∃ (Γ : LK.Sequent ℒₒᵣ) (ψ : Semiproposition ℒₒᵣ 1) (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
        ∀¹ ψ = Rewriting.emb (∼σ_SAT) ∧ StepOf (LK.Derivation.all s) p.derivation := by
  intro p hp
  rcases principal_or_drop (Rewriting.emb (∼σ_SAT)) (by simp) (Or.inr ⟨_, emb_neg_σ_SAT_eq⟩)
      (p.derivation : ⊢ᴸᴷ¹ (⦃∼σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, h, hs⟩ | ⟨Δ, ψ, s, h, hs⟩ | ⟨e⟩
  · rw [emb_neg_σ_SAT_eq] at h; simp at h
  · exact ⟨Δ, ψ, s, h, hs⟩
  · exact (clay_not_drop_conclusion hCon p (Classical.choice e)).elim

/-- Mutual lock in the Clay environment: if the = end is derivable, the ≠ end is not (under hCon). -/
theorem clay_ne_blocked_of_eq_end (hCon : Entailment.Consistent 𝗣𝗔) (h : 𝗣𝗔 ⊢ σ_SAT) :
    ¬ 𝗣𝗔 ⊢ ∼σ_SAT := fun h' => clay_frame hCon ⟨h, h'⟩

/-- Mutual lock in the Clay environment: if the ≠ end is derivable, the = end is not. -/
theorem clay_eq_blocked_of_ne_end (hCon : Entailment.Consistent 𝗣𝗔) (h : 𝗣𝗔 ⊢ ∼σ_SAT) :
    ¬ 𝗣𝗔 ⊢ σ_SAT := fun h' => clay_frame hCon ⟨h', h⟩

/-- A completed all-step inside a cut-free derivation is itself cut-free (reusing isCutFree_of_stepOf). -/
theorem clay_step_cutFree (p : 𝗣𝗔.Proof (∼σ_SAT)) (hp : LK.Derivation.IsCutFree p.derivation)
    {Γ : LK.Sequent ℒₒᵣ} {ψ : Semiproposition ℒₒᵣ 1} (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄)
    (hSub : StepOf (LK.Derivation.all s) p.derivation) : LK.Derivation.IsCutFree (LK.Derivation.all s) :=
  isCutFree_of_stepOf hSub hp

end PCNPStep2

#print axioms PCNPStep2.clay_target_is_sigma
#print axioms PCNPStep2.clay_target_matrix
#print axioms PCNPStep2.clay_link4
#print axioms PCNPStep2.clay_exists_cutFree_proof
#print axioms PCNPStep2.clay_frame
#print axioms PCNPStep2.clay_delivery_8_2
#print axioms PCNPStep2.clay_delivery_8_3
#print axioms PCNPStep2.clay_ne_blocked_of_eq_end
#print axioms PCNPStep2.clay_eq_blocked_of_ne_end
#print axioms PCNPStep2.clay_step_cutFree
