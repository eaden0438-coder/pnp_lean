/-
   撤回的三条，原陈述不变，不借任何模型重证
  （不用 zfc_consistent / Universe / consistent_of_model / 可靠性；只用库里不含切 LK 的规则和 Hauptsatz）。
  旧证明经 bounce_8_x_iff_bridge / delivery_8_2 用了 Foundation 的 zfc_consistent 实例——那是我们编码时
  顺手借的，不是 定理需要的。这里直接构造：
  𝗭𝗙𝗖 若不相容，取用到的公理 A 的一个 ∼A 推导（不相容的定义本身），Hauptsatz 去切，
  弱化出 ψ[&0]，用 exs（或 all）把 φ_Clay（∼φ_Clay）交出 / 判定——这就是一个不含切的 φ_Clay（∼φ_Clay）证明，
  交出步（判定步）就是它的最后一步。
-/
import PCNPStep2.BounceAttempt

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2

lemma stepOf_cast {L : Language} {Θ : LK.Sequent L} {s : ⊢ᴸᴷ¹ Θ} {Γ Γ' : LK.Sequent L}
    (h : Γ = Γ') (d : ⊢ᴸᴷ¹ Γ) (hs : StepOf s d) : StepOf s (h ▸ d) := by
  subst h; exact hs

lemma isCutFree_cast {L : Language} {Γ Γ' : LK.Sequent L}
    (h : Γ = Γ') (d : ⊢ᴸᴷ¹ Γ) (hd : LK.Derivation.IsCutFree d) :
    LK.Derivation.IsCutFree (h ▸ d) := by
  subst h; exact hd

/-- 不含切推导里已完成的一步，自身也不含切（出现层面，对 StepOf 归纳）。 -/
theorem isCutFree_of_stepOf {L : Language} {Θ : LK.Sequent L} {s : ⊢ᴸᴷ¹ Θ} {Γ : LK.Sequent L}
    {d : ⊢ᴸᴷ¹ Γ} (h : StepOf s d) (hd : LK.Derivation.IsCutFree d) : LK.Derivation.IsCutFree s := by
  induction h with
  | refl => exact hd
  | cutL d e _ _ => exact absurd hd (LK.Derivation.IsCutFree.not_cut d e)
  | cutR d e _ _ => exact absurd hd (LK.Derivation.IsCutFree.not_cut d e)
  | contraction d _ ih => exact ih (by simpa using hd)
  | weakening d _ ih => exact ih (by simpa using hd)
  | or d _ ih => exact ih (by simpa using hd)
  | andL d e _ ih => exact ih (by simp at hd; exact hd.1)
  | andR d e _ ih => exact ih (by simp at hd; exact hd.2)
  | all d _ ih => exact ih (by simpa using hd)
  | exs d _ ih => exact ih (by simpa using hd)

/-- 𝗭𝗙𝗖 不相容（不借模型）：有公理 A ⊆ 𝗭𝗙𝗖 和一个不含切的 ∼A 推导。 -/
lemma cutFree_neg_axioms_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :
    ∃ A : Multiset (Sentence ℒₛₑₜ), (∀ a ∈ A, a ∈ 𝗭𝗙𝗖) ∧
      ∃ d : ⊢ᴸᴷ¹ (∼A).map Rewriting.emb, LK.Derivation.IsCutFree d := by
  obtain ⟨A, hA, ⟨e⟩⟩ := Theory.Proof.inconsistent_iff.mp hinc
  have hEq : ∼LK.Sequent.embed A = (∼A).map Rewriting.emb := by
    rw [LK.Sequent.embed, Multiset.map_tilde_comm]
  exact ⟨A, hA, (LK.Derivation.Canonical.hauptsatz (hEq ▸ e)).val,
    (LK.Derivation.Canonical.hauptsatz (hEq ▸ e)).property⟩

/-- 𝗭𝗙𝗖 不相容时，存在一个不含切的 φ_Clay 证明，里面确有交出步（原陈述，不借模型）。 -/
theorem delivery_step_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :
    ∃ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation ∧
      ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
        (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs s) p.derivation := by
  obtain ⟨A, hA, d, hd⟩ := cutFree_neg_axioms_of_inconsistent hinc
  let ψ0 : Semiproposition ℒₛₑₜ 1 :=
    Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))
  let s : ⊢ᴸᴷ¹ (∼A).map Rewriting.emb + ⦃ψ0/[&0]⦄ := d.weakening
  have hseq : (∼A).map Rewriting.emb + ⦃∃¹ ψ0⦄ = (⦃φ_Clay⦄ + ∼A).map Rewriting.emb := by
    rw [Multiset.map_add, add_comm, emb_φ_Clay_eq.symm]; rfl
  let D : ⊢ᴸᴷ¹ (⦃φ_Clay⦄ + ∼A).map Rewriting.emb := hseq ▸ s.exs
  exact ⟨⟨A, hA, D⟩,
    isCutFree_cast hseq _ (LK.Derivation.IsCutFree.exs _ (LK.Derivation.IsCutFree.weakening hd)),
    _, ψ0, &0, s, emb_φ_Clay_eq.symm, stepOf_cast hseq _ StepOf.refl⟩

/-- 𝗭𝗙𝗖 不相容时，存在一个不含切的 ∼φ_Clay 证明，里面确有判定步（all，不借模型）。 -/
theorem judgement_step_of_inconsistent (hinc : Entailment.Inconsistent 𝗭𝗙𝗖) :
    ∃ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation ∧
      ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
        (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) p.derivation := by
  obtain ⟨A, hA, d, hd⟩ := cutFree_neg_axioms_of_inconsistent hinc
  let ψ0 : Semiproposition ℒₛₑₜ 1 :=
    Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)))
  have hsh : ((∼A).map Rewriting.emb : LK.Sequent ℒₛₑₜ)⁺ = (∼A).map Rewriting.emb := by
    simp [Rewriting.shifts, Multiset.map_map]
  let d' : ⊢ᴸᴷ¹ ((∼A).map Rewriting.emb : LK.Sequent ℒₛₑₜ)⁺ := hsh.symm ▸ d
  let s : ⊢ᴸᴷ¹ ((∼A).map Rewriting.emb : LK.Sequent ℒₛₑₜ)⁺ + ⦃Rewriting.free ψ0⦄ :=
    d'.weakening
  have hseq : (∼A).map Rewriting.emb + ⦃∀¹ ψ0⦄ = (⦃∼φ_Clay⦄ + ∼A).map Rewriting.emb := by
    rw [Multiset.map_add, add_comm, emb_neg_φ_Clay_eq.symm]; rfl
  have hs : LK.Derivation.IsCutFree s :=
    LK.Derivation.IsCutFree.weakening (isCutFree_cast hsh.symm d hd)
  let D : ⊢ᴸᴷ¹ (⦃∼φ_Clay⦄ + ∼A).map Rewriting.emb := hseq ▸ s.all
  exact ⟨⟨A, hA, D⟩,
    isCutFree_cast hseq _ (LK.Derivation.IsCutFree.all hs),
    _, ψ0, s, emb_neg_φ_Clay_eq.symm, stepOf_cast hseq _ StepOf.refl⟩

/-- 8.2 撞回要求 𝗭𝗙𝗖 一致（原陈述，不借模型）。 -/
theorem consistent_of_bounce_8_2 (h : Bounce_8_2) : Entailment.Consistent 𝗭𝗙𝗖 := by
  refine ⟨fun hinc => ?_⟩
  obtain ⟨p, hp, Γ, ψ, t, s, hψ, hs⟩ := delivery_step_of_inconsistent hinc
  exact h p hp Γ ψ t s hψ hs

/-- 8.3 撞回要求 𝗭𝗙𝗖 一致（原陈述，不借模型）。 -/
theorem consistent_of_bounce_8_3 (h : Bounce_8_3) : Entailment.Consistent 𝗭𝗙𝗖 := by
  refine ⟨fun hinc => ?_⟩
  obtain ⟨p, hp, Γ, ψ, s, hψ, hs⟩ := judgement_step_of_inconsistent hinc
  exact h p hp Γ ψ s hψ hs

end PCNPStep2

#print axioms PCNPStep2.isCutFree_of_stepOf
#print axioms PCNPStep2.delivery_step_of_inconsistent
#print axioms PCNPStep2.judgement_step_of_inconsistent
#print axioms PCNPStep2.consistent_of_bounce_8_2
#print axioms PCNPStep2.consistent_of_bounce_8_3
