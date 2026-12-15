import PCNPStep2.TaskFact

/-!
   命题 A（L536–538）、A′（L550–552）、B（L749–751），只用题目对象
  （polyBound = σ_SAT_matrix 里 PolyBound 的界 n^k+k、inputLen），与 stmtF_task_holds 一致。
  命题 A（引理 2–4 → 第八步）：对任一 k（U 不随 n 自适应），
    · n 没有最大（任给 N，有更长的输入）；
    · 每个 n 上 U 有限，任何量都压得进 U（r·W ≤ U，stmtF (i)）；
    · 任何一个固定的压缩比 r 都不够：对每个 N，在 n ≥ N 处有要压得比 r 更狠的量 ——
      随着 n 的数值越大，这一压缩趋近于无限压缩（不是已经无限压缩）。
  A′/B：不论哪一种写法、取哪一个 k，都含这一条（∀ k）。
  不加定义、前提、公理；不用可靠性；不取机器；不写运行性质。
-/

namespace PCNPStep2

theorem inputLen_unbounded (N : ℕ) : ∃ x, N ≤ inputLen x :=
  ⟨Encodable.encode (List.replicate N false), by simp [inputLen_encode]⟩

/-- 命题 A（L536–538），并 A′（L550–552）/B（L749–751）：对一切 k（一切写法）成立。 -/
theorem propA_compression (k : ℕ) :
    (∀ N : ℕ, ∃ x, N ≤ inputLen x) ∧
    (∀ x W : ℕ, ∃ r : ℚ, 0 < r ∧ r * (W : ℚ) ≤ (polyBound x k : ℚ)) ∧
    (∀ r : ℚ, 0 < r → ∀ N : ℕ, ∃ x W : ℕ, N ≤ inputLen x ∧ (polyBound x k : ℚ) < r * (W : ℚ)) := by
  refine ⟨inputLen_unbounded, (stmtF_task_holds k).1, fun r hr N => ?_⟩
  obtain ⟨x, hx⟩ := inputLen_unbounded N
  obtain ⟨W, hW⟩ := exists_nat_gt ((polyBound x k : ℚ) / r)
  refine ⟨x, W, hx, ?_⟩
  rw [div_lt_iff₀ hr] at hW
  linarith

/-- L782/L609/L774 的区分：“≤ U 成立”不是“已经交出最后的 T_M”。由命题 A (iii)：
  对任一 k，U = polyBound x k 不是对一切量的最后的界（总有量超出它）。 -/
theorem no_final_U (k : ℕ) : ¬ ∀ x W : ℕ, W ≤ polyBound x k := by
  intro h
  obtain ⟨x, W, -, hlt⟩ := (propA_compression k).2.2 1 one_pos 0
  have := h x W
  have : (W : ℚ) ≤ polyBound x k := by exact_mod_cast this
  linarith

end PCNPStep2

#print axioms PCNPStep2.inputLen_unbounded
#print axioms PCNPStep2.propA_compression
#print axioms PCNPStep2.no_final_U
