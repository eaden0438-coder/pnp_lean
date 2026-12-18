/-
  Three-layer separation:
  Layer 1: theorems derived purely from the Clay rules. No p, no "= proved" or "≠ proved" hypothesis; only Link 1 uses hCon.
  Reuses proved lemmas and proofs; no new def/abbrev/encodings.
-/
import PCNPStep2.NeEndChain
import PCNPStep2.ClayBound

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 2.2.1 item 6; 2.2.4 item 2; Inferences 2, 3: there is no largest natural number. -/
theorem rule_no_largest_n : ¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N := by
  rintro ⟨N, hN⟩; exact absurd (hN (N + 1)) (by omega)

/-- Collision (mathematical side); Lemmas 2-3: for every N, there is a SAT instance with longer encoding. -/
theorem rule_instances_unbounded :
    ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length :=
  encCNF_length_unbounded

/-- 2.2.1 item 7; Inference 3: for every k and n, U = n^k+k is finite (approaching, not already infinite). -/
theorem rule_U_finite : ∀ k n : ℕ, U k n < ⊤ := fun _ _ => ENat.natCast_lt_top _

/-- 1.1/1.2 (2.2.1 item 3; Five Links, link 2): for any machine, while not halted, the next configuration is one step. -/
theorem rule_one_step_per_cell :
    ∀ (M : TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
      run M w (m + 1) = step M (run M w m) h :=
  (stmtF_task_holds 0).2.2

/-- 1.2 (2.2.1 item 3): for any machine, once halted, the configuration sequence remains stationary. -/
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

/-- 2.2.2; 2.4: for any machine, n comes first, initial configuration, state q0. -/
theorem rule_run_start :
    ∀ (M : TuringMachine Bool) (w : List Bool), run M w 0 = init M w ∧ (run M w 0).state = M.q0 := by
  intro M w
  refine ⟨rfl, ?_⟩
  show (init M w).state = M.q0
  unfold init; split <;> rfl

/-- 2.3.1; Inference 4: does not lock k — for any machine, k ≤ k' and Delivered M k imply Delivered M k'. -/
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

/-- stmtF_task: for every k, every n fits in U; no minimum compression ratio; one step per cell. -/
alias rule_every_n_fits := stmtF_task_holds

/-- Numerical form of Propositions A, A', B: holds for all k. -/
alias rule_propA := propA_compression

/-- Link 1: framework — under consistency, both ends cannot be derived simultaneously. -/
alias rule_frame := link1_frame

/-- Link 2: target T consists purely of rule clauses. -/
alias rule_target_from_rules := link2_target_from_rules

/-- Link 3: φ_Clay is literally ∃e T(e), the rule's own target. -/
alias rule_target_is_rules_target := link3_target_is_rules_target

/-- Link 6 numerical layer: every n fits in U, clock at t = U, matrix is the target at this step t. -/
alias rule_target_holds := link6_target_holds

/-- Link 6 formula layer: T stands as the framework's own target formula. -/
alias rule_target_stands := link6_target_stands

/-- Proposition F layer 2 on task content: at this step t = U, remaining 1-bit reading work is nonzero, and for fixed k no finished number bounds all n. -/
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
