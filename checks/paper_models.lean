/- draft (not in build): what the paper borrows — “数学本身” and “现实物理逻辑” —
   as Lean statements, and their link to the Clay-environment endpoints (ClayEnv.lean; 𝗣𝗔 = my encoding
   of the math base rules). No new def: each piece is a theorem about existing objects.
   Paper: /workspace/artifacts/pnp_derivation/paper_P_C_NP.md (line numbers in comments). -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-! ### 数学本身（L202、L226、L272、L373、L383、L419） -/

/-- L272/L419“由数学本身，不存在最大的自然数”。 -/
theorem paper_math_itself_no_largest : ¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N := rule_no_largest_n

/-- L202/L226/L383“这个 n 取遍一切自然数”：SAT 实例长度没有上界。 -/
theorem paper_math_itself_n_unbounded :
    ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length := rule_instances_unbounded

/-- （not in the paper text; the paper says at L835 “不是纯数学环境里的 P=NP”）：
  without the unit lock, SAT is decided outright — no step count, no U. -/
theorem pure_math_decides : ∃ f : ℕ → Bool, ∀ x, f x = true ↔ SatNat x := by
  classical
  exact ⟨fun x => decide (SatNat x), fun x => by simp⟩

/-! ### 克莱规则一边（L228）与碰撞（L232） -/

/-- L228/L232：在 1.1–1.3 之下，T 的矩阵就是 t = U = n^k+k（k 不随 n）。 -/
alias paper_clay_side := formula_step_t_is_target

/-! ### 现实物理逻辑（第二层；L630、L632、L636、L786、L788、L849、L859） -/

/-- L630“一步一格之下的上限装不下 n 的无限”：对固定的 k ≥ 1，任何已经写完的数 T 都被某个 n 的 U 超过。 -/
theorem paper_physics_layer_overrun (k e : ℕ) (hk : 1 ≤ k) : ∀ T : ℕ, ∃ x, T < polyBound x k :=
  (step_t_not_written_out k e).2.2 hk

/-- L634“在数学环境里，公式本身含着压进多项式时间 … 写死为仍要求不超过 U”：时钟子句在 t = U 处对一切 k、x 成立。 -/
alias paper_math_env_still_requires_U := target_requirement_holds

/-! ### 带到终点（L634–L636：不是 P=NP；L636、L788、L849–L859：不是 P≠NP） -/

/-- ≠ 端：L636“若把现实物理逻辑里『一定超时并且永远不会结束』当成这个最后判定，就是把第二层并成数学环境里
  已经走出来的一步 … 故导向的不是 P≠NP”。 -/
theorem paper_ne_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ ∼σ_SAT) := by
  have hMath := paper_math_itself_n_unbounded
  have hPhys := paper_physics_layer_overrun
  have hReq := paper_math_env_still_requires_U
  have hClay := paper_clay_side
  intro hNe
  trace_state
  sorry

/-- = 端：L634“不是已经交出最后的 T_M。不能改写成对一切 n 已经等于，也不能写成 P=NP”、L788。 -/
theorem paper_eq_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) := by
  have hMath := paper_math_itself_n_unbounded
  have hPure := pure_math_decides
  have hReq := paper_math_env_still_requires_U
  intro hEq
  trace_state
  sorry

/-- Core（克莱环境）由两端拼成。 -/
theorem paper_core (hCon : Entailment.Consistent 𝗣𝗔) : ¬ (𝗣𝗔 ⊢ σ_SAT) ∧ ¬ (𝗣𝗔 ⊢ ∼σ_SAT) :=
  ⟨paper_eq_end hCon, paper_ne_end hCon⟩
end PCNPStep2

#print axioms PCNPStep2.pure_math_decides
#print axioms PCNPStep2.paper_physics_layer_overrun
