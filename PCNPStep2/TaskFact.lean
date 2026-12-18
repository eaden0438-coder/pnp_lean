import PCNPStep2.BounceSymbols
import PCNPStep2.Steps24R
import PCNPStep2.SATMemPIff

/-!
  Content-side facts of the task (stmtF_task), proved on existing objects:
  (i) for any n, work fits in U = polyBound x k; (ii) no minimum compression ratio; (iii) one step per cell (Cook 1.1/1.2 run).
  No extra definitions, premises, or axioms; no soundness; no machine extracted.
  Also content_fact_one_side: any content-side fact Q implying both ¬C and ¬¬C must itself fail (pure logic).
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

/-- For task content C (arithmetic matrix of σ_SAT, via SATMemPIff), any fact Q with Q → ¬C and Q → ¬¬C satisfies ¬Q. -/
theorem content_fact_one_side (Q : Prop)
    (h₁ : Q → ¬ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x)
    (h₂ : Q → ¬¬ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) : ¬ Q :=
  fun hQ ↦ h₂ hQ (h₁ hQ)

end PCNPStep2

#print axioms PCNPStep2.stmtF_task_holds
#print axioms PCNPStep2.content_fact_one_side
