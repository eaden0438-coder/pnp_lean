/-
   
  环境 = 克莱环境本身：数学底层规则（ℕ 上的 Peano，Foundation 的 𝗣𝗔，不新建定义）+ 克莱 1.1–1.3。
  1.1–1.3 不作为公理加入：它们就是 σ_SAT_matrix 里的 acceptsWithinFormula（固定机器一步一格的格局序列，1.1/1.2）
  与 polyBoundGraph（U = n^k+k，k 不随 n，1.3）。题目的目标 T(e):= ∃k∀x∃t σ_SAT_matrix 是“提出的目标”，
  不是公理；题目句子 σ_SAT 逐字就是 ∃e T(e)（rfl）。不把 T 或 σ_SAT 加为公理（那等于交出 = 端）。
  框架：hCon : Entailment.Consistent 𝗣𝗔（克莱环境的规则合法，假设，不是公理）。
  本文件只放已证的部分；第 5 环的停点见 checks/clay_env.lean。
-/
import PCNPStep2.CompleteLayered
import PCNPStep2.CutFreeConsistency
import Foundation.FirstOrder.Arithmetic.Schemata

open FFL FFL.FirstOrder

namespace PCNPStep2

/-- 第 1 层（第 3 环在克莱环境里）：题目句子逐字是 ∃e T(e)。 -/
theorem clay_target_is_sigma :
    σ_SAT = ∃¹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) := rfl

/-- 第 1 层（第 2/6 环在克莱环境里）：T 的矩阵就是这一步 t = U，在同一个 t 上对着 SAT（无前提）。 -/
alias clay_target_matrix := formula_step_t_is_target

/-- 第 3 层（第 4 环在克莱环境里）：引入 ∼σ_SAT 的 all 步判定的就是 ∼T 本身。 -/
theorem clay_link4 {ψ : Semiproposition ℒₒᵣ 1}
    (hψ : ∀¹ ψ = Rewriting.emb (∼σ_SAT)) :
    ψ = Rewriting.emb (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1)) := by
  have : (∼σ_SAT : ArithmeticSentence) = ∀¹ ∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) := by
    rw [clay_target_is_sigma]; simp
  rw [this] at hψ
  simpa using hψ

/-- 克莱环境里：𝗣𝗔 ⊢ σ 时有不含切的证明（Hauptsatz）。 -/
theorem clay_exists_cutFree_proof {σ : Sentence ℒₒᵣ} (h : 𝗣𝗔 ⊢ σ) :
    ∃ p : 𝗣𝗔.Proof σ, LK.Derivation.IsCutFree p.derivation := by
  obtain ⟨p⟩ := h
  exact ⟨⟨p.axioms, p.axioms_mem, (LK.Derivation.Canonical.hauptsatz p.derivation).val⟩,
    (LK.Derivation.Canonical.hauptsatz p.derivation).property⟩

/-- 克莱环境里：删去结论后若仍可推导，则规则不合法，与框架 hCon 矛盾。 -/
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

/-- 第 1 层第 1 环在克莱环境里：规则合法时两端不能同时被推出。 -/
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

/-- 8.2 在克莱环境里：任何不含切的 σ_SAT 证明里都有 exs 交出的一步。 -/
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

/-- 8.3 在克莱环境里：任何不含切的 ∼σ_SAT 证明里都有 all 作最后判定的一步。 -/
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

/-- 互锁在克莱环境里：= 端被推出时 ≠ 端推不出（规则合法）。 -/
theorem clay_ne_blocked_of_eq_end (hCon : Entailment.Consistent 𝗣𝗔) (h : 𝗣𝗔 ⊢ σ_SAT) :
    ¬ 𝗣𝗔 ⊢ ∼σ_SAT := fun h' => clay_frame hCon ⟨h, h'⟩

/-- 互锁在克莱环境里：≠ 端被推出时 = 端推不出。 -/
theorem clay_eq_blocked_of_ne_end (hCon : Entailment.Consistent 𝗣𝗔) (h : 𝗣𝗔 ⊢ ∼σ_SAT) :
    ¬ 𝗣𝗔 ⊢ σ_SAT := fun h' => clay_frame hCon ⟨h', h⟩

/-- 不含切推导里已完成的 all 步自身不含切（克莱环境，复用 isCutFree_of_stepOf）。 -/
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
