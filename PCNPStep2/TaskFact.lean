import PCNPStep2.BounceSymbols
import PCNPStep2.Steps24R
import PCNPStep2.SATMemPIff

/-!
   任务那一面（内容侧）的事实，stmtF_task 原文三条，在已有对象上证出：
  (i) 无论 n 多大都压得进 U = polyBound x k；(ii) 压缩没有最小值；(iii) 一步一格（Cook 1.1/1.2 的 run）。
  不加定义、前提、公理；不用可靠性；不取机器。
  另：content_fact_one_side —— 一条内容侧事实若同时否定任务内容 C 与 ¬C，它自身就不成立（纯逻辑）。
-/

namespace PCNPStep2
open Env

theorem polyBound_pos (x k : ℕ) : 0 < polyBound x k := by
  unfold polyBound
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · omega

theorem stmtF_task_holds :
  ∀ k : ℕ,
    (∀ x W : ℕ, ∃ r : ℚ, 0 < r ∧ r * (W : ℚ) ≤ (polyBound x k : ℚ)) ∧
    (∀ r : ℚ, 0 < r → ∃ r' : ℚ, 0 < r' ∧ r' < r) ∧
    (∀ (M : TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
      run M w (m + 1) = step M (run M w m) h) := by
  intro k
  refine ⟨fun x W => ?_, fun r hr => ⟨r / 2, by positivity, by linarith⟩,
    fun M w m h => by simp [run, h]⟩
  have hp : (0 : ℚ) < polyBound x k := by exact_mod_cast polyBound_pos x k
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · exact ⟨1, one_pos, by simp [hp.le]⟩
  · have hW' : (0 : ℚ) < W := by exact_mod_cast hW
    refine ⟨polyBound x k / W, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ hW'.ne']

/-- 任务内容 C（σ_SAT 的算术矩阵，SATMemPIff 的读法）上的一条事实 Q，若 Q → ¬C 且 Q → ¬¬C，则 ¬Q。 -/
theorem content_fact_one_side (Q : Prop)
    (h₁ : Q → ¬ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x)
    (h₂ : Q → ¬¬ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) : ¬ Q :=
  fun hQ ↦ h₂ hQ (h₁ hQ)

end PCNPStep2

#print axioms PCNPStep2.stmtF_task_holds
#print axioms PCNPStep2.content_fact_one_side
