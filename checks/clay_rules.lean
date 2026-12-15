/- (checks, not in build). W₀ from the build's encoding of Cook 1.1/1.2/1.3 (Env):
   `tM M w` = number of steps of the configuration sequence `run M w` (1.2), one cell per step (1.1);
   `TM M n` = max over Σⁿ (1.3, T_M(n)). Paper: L70 “真正去做那件事的格局序列（1.2）的步数”,
   L192 “真正去做那件事的计算的运行时间不超过 n^k+k”, L590 “设 W₀ 是计算环节里的一个计算量”,
   L198/L323 “由 1.1，这一次计算仍是一步一格，机器固定，不能随 n 把一步的单位换成更大的单位。它的计算量就是步数”,
   L851 “由 1.1，执行仍是一步一格，故还得 1 bit 1 bit 地读”. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2
open Env

/-- W₀ at white-box n for the machine that does the task: T_M(n), the 1.2 step count (1.3 L192, L70). -/
noncomputable def W0 {σ : Type} [DecidableEq σ] [Fintype σ] (M : TuringMachine σ) (n : ℕ) : ENat := TM M n

/-- 1-bit cost of executing a compression of an amount W (1.1 + 1.2, L198, L851, 命题 I L645):
    the compression is itself a computation that still passes the W cells one per step, so its own step count is W
    (the step unit cannot be enlarged with n, L198). -/
def compCost (W : ENat) : ENat := W

/-- the 命题 F chain from W₀: W_{i+1} = |C(W_i)| (L593). -/
def Wseq (W₀ : ENat) : ℕ → ENat
  | 0 => W₀
  | i + 1 => compCost (Wseq W₀ i)

/-- round i is finished when C(W_i) ≤ U holds (1.3 applied to the round, L598). -/
def roundFits (W₀ U' : ENat) (i : ℕ) : Prop := Wseq W₀ i ≤ U'

/-- 命题 F: W_{i+1} = |C(W_i)| for all i, and once W₀ > U no round fits: no last round. Proof uses the 1-bit
    cost (compCost W = W) and the comparison with U. -/
theorem propF (W₀ U' : ENat) :
    (∀ i, Wseq W₀ (i + 1) = compCost (Wseq W₀ i)) ∧
    (U' < W₀ → ∀ i, ¬ roundFits W₀ U' i) := by
  refine ⟨fun _ => rfl, fun h i => ?_⟩
  have : ∀ i, Wseq W₀ i = W₀ := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => simp [Wseq, compCost, ih]
  unfold roundFits; rw [this]; exact not_le.mpr h

/-- W₀ ≤ U: round 0 already fits, no compression (n = 1 case). -/
theorem fits_at_once (W₀ U' : ENat) (h : W₀ ≤ U') : roundFits W₀ U' 0 := h

/-- “算完” at white-box n, degree k, for machine M: some round of the chain fits U. -/
def cellDoneM {σ : Type} [DecidableEq σ] [Fintype σ] (M : TuringMachine σ) (n k : ℕ) : Prop :=
  ∃ i, roundFits (W0 M n) (U k n) i

theorem cellDoneM_iff {σ : Type} [DecidableEq σ] [Fintype σ] (M : TuringMachine σ) (n k : ℕ) :
    cellDoneM M n k ↔ W0 M n ≤ U k n := by
  constructor
  · rintro ⟨i, hi⟩
    by_contra h
    exact (propF _ _).2 (not_le.mp h) i hi
  · exact fun h => ⟨0, h⟩

/-- Trigger: for each k some white-box n has W₀(n) > U. STOP (my encoding doesn't connect here yet): with
    W₀ = T_M(n) this goal is ¬ Delivered M k for every k, a statement about the given machine M, not a
    consequence of 1.1–1.3 plus no largest n. -/
theorem trigger {σ : Type} [DecidableEq σ] [Fintype σ] (M : TuringMachine σ) :
    ∀ k, ∃ n, U k n < W0 M n := by
  sorry

end PCNPStep2
#print axioms PCNPStep2.propF
#print axioms PCNPStep2.fits_at_once
#print axioms PCNPStep2.cellDoneM_iff
