/-
   三层分开写：
  第 1 层：只由克莱规则推出的定理。没有 p，没有“= 已证”也没有“≠ 已证”的假设；只有第 1 环用到框架 hCon。
  复用已证的引理与证明，无新 def/abbrev/编码。注释注明原稿行。
-/
import PCNPStep2.NeEndChain
import PCNPStep2.ClayBound

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 2.2.1 第六（L202）；2.2.4 第二（L272）；推理 2、3（L415–419）：没有最大的自然数。 -/
theorem rule_no_largest_n : ¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N := by
  rintro ⟨N, hN⟩; exact absurd (hN (N + 1)) (by omega)

/-- 碰撞（L220–234）数学本身一边；引理 2–3（L520–526）：任给 N，有编码更长的 SAT 实例。 -/
theorem rule_instances_unbounded :
    ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length :=
  encCNF_length_unbounded

/-- 2.2.1 第七（L204–214）；推理 3（L407）：对每个 k、每个 n，U = n^k+k 有限（趋近于，不是已经无限）。 -/
theorem rule_U_finite : ∀ k n : ℕ, U k n < ⊤ := fun _ _ => ENat.natCast_lt_top _

/-- 1.1/1.2（2.2.1 第三 L196；五环第二环 L673）：任何机器，没停机时下一格局就是一步 step（一步一格）。 -/
theorem rule_one_step_per_cell :
    ∀ (M : TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
      run M w (m + 1) = step M (run M w m) h :=
  (stmtF_task_holds 0).2.2

/-- 1.2（2.2.1 第三 L196）：任何机器，停机以后格局序列不再动。 -/
theorem rule_halting_persists :
    ∀ (M : TuringMachine Bool) (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
      (run M w (m + j)).IsHalting := by
  intro M w m j hm
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    have e : run M w (m + (j + 1)) = run M w (m + j) := by
      change run M w ((m + j) + 1) = _
      simp only [run, ih, dite_true]
    rw [e]; exact ih

/-- 2.2.2（L236–250）；2.4（L339）：任何机器，先有 n，开始格局，状态 q0。 -/
theorem rule_run_start :
    ∀ (M : TuringMachine Bool) (w : List Bool), run M w 0 = init M w ∧ (run M w 0).state = M.q0 := by
  intro M w
  refine ⟨rfl, ?_⟩
  show (init M w).state = M.q0
  unfold init; split <;> rfl

/-- 2.3.1（L301–311）；推理 4（L437）：不锁 k——对任何机器，k ≤ k' 时 Delivered M k 推出 Delivered M k'。 -/
theorem rule_delivered_mono :
    ∀ (M : TuringMachine Bool) (k k' : ℕ), k ≤ k' → Delivered M k → Delivered M k' := by
  intro M k k' hkk hk n
  refine (hk n).trans ?_
  show (((n ^ k + k : ℕ)) : ENat) ≤ ((n ^ k' + k' : ℕ) : ENat)
  apply Nat.cast_le.mpr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rcases Nat.eq_zero_or_pos k' with rfl | hk'
      · simp
      · simp [Nat.zero_pow hk']; omega
    · simp [Nat.zero_pow hk0, Nat.zero_pow (lt_of_lt_of_le hk0 hkk)]; omega
  · have := Nat.pow_le_pow_right hn hkk
    omega

/-- stmtF_task（P137/P138）：对每个 k，每个 n 都压得进 U；压缩没有最小值；一步一格。 -/
alias rule_every_n_fits := stmtF_task_holds

/-- 命题 A（L536）、A′（L550）、B（L749）的数值形式：对一切 k。 -/
alias rule_propA := propA_compression

/-- 第 1 环：框架——规则合法时两端不能同时被推出。 -/
alias rule_frame := link1_frame

/-- 第 2 环：目标 T 只由规则子句组成。 -/
alias rule_target_from_rules := link2_target_from_rules

/-- 第 3 环：φ_Clay 逐字是 ∃e T(e)，规则自己的目标。 -/
alias rule_target_is_rules_target := link3_target_is_rules_target

/-- 第 6 环数值层：每个 n 压得进 U、时钟在 t = U、矩阵就是这一步 t 的目标。 -/
alias rule_target_holds := link6_target_holds

/-- 第 6 环公式层：T 作为框架自己的目标公式立着。 -/
alias rule_target_stands := link6_target_stands

/-- 命题 F 第二层在任务内容上（P200）：这一步 t = U，读剩下的 1 bit 工作不为 0，k 定死时没有写完的数装下所有 n。 -/
alias rule_step_t_not_written_out := step_t_not_written_out

end PCNPStep2

#print axioms PCNPStep2.rule_no_largest_n
#print axioms PCNPStep2.rule_instances_unbounded
#print axioms PCNPStep2.rule_U_finite
#print axioms PCNPStep2.rule_one_step_per_cell
#print axioms PCNPStep2.rule_halting_persists
#print axioms PCNPStep2.rule_run_start
#print axioms PCNPStep2.rule_delivered_mono
#print axioms PCNPStep2.rule_every_n_fits
#print axioms PCNPStep2.rule_propA
#print axioms PCNPStep2.rule_frame
#print axioms PCNPStep2.rule_target_from_rules
#print axioms PCNPStep2.rule_target_is_rules_target
#print axioms PCNPStep2.rule_target_holds
#print axioms PCNPStep2.rule_target_stands
#print axioms PCNPStep2.rule_step_t_not_written_out
