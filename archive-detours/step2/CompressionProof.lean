/-
  Compression.lean 里能直接在 E 里合上的几条（命题 F、没有最后一次），
  以及接桥与 8.2 撞回之间的关系。无 sorry、无自加公理。
-/
import PCNPStep2.Compression

namespace PCNPStep2.Compression

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open PCNPStep2 (StepOf Bounce_8_2)

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- |C(X)| ≥ 1：开始格局不是停机格局，则 t_M(w) ≥ 1。 -/
theorem one_le_amount (r : Run σ) (h : Works r) : 1 ≤ amount r := by
  unfold amount tM
  apply le_sInf
  rintro m ⟨j, hj, rfl⟩
  cases j with
  | zero => exact absurd hj h
  | succ j => show (1 : ENat) ≤ ((j + 1 : ℕ) : ENat); exact_mod_cast Nat.succ_pos j

theorem propF : PropF (σ := σ) := by
  intro M w exec hw k n i
  exact ⟨rfl, one_le_amount _ (hw i), Iff.rfl⟩

/- 起 LastAt:= Req i ∧ ¬ Req (i+1)；原来的 `noLast`（靠旧定义里 ¬(A ↔ A) 由 Iff.rfl 得到）
  在新定义下不再成立于 Iff.rfl，已移出；NoLast 现在作为前提出现。见 STEP2_FI_DESIGN.md §31。 -/

/-- 接桥加上“没有最后一次”，就是 8.2 撞回。 -/
theorem bounce_of_link (hN : NoLast (σ := σ)) (hL : Link_8_2 (σ := σ)) : Bounce_8_2 := by
  intro p hp Γ ψ t s hψ hstep
  obtain ⟨M, w, exec, k, n, i, h⟩ := hL p hp Γ ψ t s hψ hstep
  exact hN M w exec k n i h

/-- 反过来，8.2 撞回也给出接桥（前提不可能出现）。两者在 E 里是同一句。 -/
theorem link_of_bounce (hB : Bounce_8_2) : Link_8_2 (σ := σ) := by
  intro p hp Γ ψ t s hψ hstep
  exact absurd hstep (hB p hp Γ ψ t s hψ)

theorem link_iff_bounce (hN : NoLast (σ := σ)) : Link_8_2 (σ := σ) ↔ Bounce_8_2 :=
  ⟨bounce_of_link hN, link_of_bounce⟩

end PCNPStep2.Compression
