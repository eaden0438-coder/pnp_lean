/-
  This step t of the formula is the target posed by the rules (content lemmas on σ_SAT_matrix).
  Concerns only the clause content of σ_SAT_matrix and the syntactic shape of delivery/judgement premises; no machines or models.
-/
import PCNPStep2.TaskFact
import PCNPStep2.PropA
import PCNPStep2.BounceSymbols
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2
theorem formula_step_t_is_target (t x k e : ℕ) :
    σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x) := by
  rw [σ_SAT_matrix_spec]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

/-- (2) Proposition F layer 2 on this same t: cutting the work required by step t at any read position j
  (reading, compressing, and reading compressed time all proceed one cell per step within this same t),
  both the read prefix and the remaining suffix fall under the same ≤ U requirement, summing to this same t = U. -/
theorem step_t_work_same_requirement (t x k e : ℕ)
    (h : σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim)) :
    ∀ j ≤ t, j ≤ polyBound x k ∧ t - j ≤ polyBound x k ∧ j + (t - j) = polyBound x k := by
  obtain ⟨rfl, -⟩ := (formula_step_t_is_target t x k e).1 h
  intro j hj
  exact ⟨hj, Nat.sub_le _ _, Nat.add_sub_cancel' hj⟩

/-- (3) "This t never finishes loading" on the same t: for k ≥ 1, no finished number T
  bounds this step t over all n (at each n, t = U is finite, and larger n exceeds it again). -/
theorem step_t_half_loaded (k : ℕ) (hk : 1 ≤ k) (T : ℕ) :
    ∃ x, T < polyBound x k := by
  obtain ⟨x, hx⟩ := inputLen_unbounded (T + 1)
  refine ⟨x, ?_⟩
  unfold polyBound
  have h1 : T + 1 ≤ inputLen x ^ k := hx.trans (Nat.le_self_pow (by omega) _)
  omega


/-- (4) On the same step t — k is fixed once at delivery (∃k outside ∀x),
  for every x this step t is U = |x|^k+k at that same k; n has no maximum, and for k ≥ 1 no finished number bounds t for all n;
  at any unfinished position j < t, the remaining 1-bit reading work is nonzero and falls within that same fixed-k bound U. -/
theorem step_t_k_fixed_residual (k e : ℕ)
    (h : ∀ x, ∃ t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim)) :
    (∀ x t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) → t = polyBound x k) ∧
    (∀ x, ∃ t, t = polyBound x k ∧ 0 < t) ∧
    (∀ x j, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k) ∧
    (1 ≤ k → ∀ T : ℕ, ∃ x, T < polyBound x k) := by
  refine ⟨fun x t ht => ((formula_step_t_is_target t x k e).1 ht).1,
    fun x => ⟨polyBound x k, rfl, polyBound_pos x k⟩,
    fun x j hj => ⟨Nat.sub_pos_of_lt hj, Nat.sub_le _ _⟩,
    fun hk T => step_t_half_loaded k hk T⟩

/-- (2) Unboundedness collected on this step t. -/
theorem step_t_not_written_out (k e : ℕ) :
    (∀ x t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) → t = polyBound x k) ∧
    (∀ x j, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k
        ∧ j + (polyBound x k - j) = polyBound x k) ∧
    (1 ≤ k → ∀ T : ℕ, ∃ x, T < polyBound x k) := by
  refine ⟨fun x t ht => ((formula_step_t_is_target t x k e).1 ht).1,
    fun x j hj => ⟨Nat.sub_pos_of_lt hj, Nat.sub_le _ _, Nat.add_sub_of_le hj.le⟩, ?_⟩
  intro hk T
  obtain ⟨x, hx⟩ := inputLen_unbounded (T + 1)
  refine ⟨x, ?_⟩
  unfold polyBound
  have h1 : T + 1 ≤ inputLen x ^ k := hx.trans (Nat.le_self_pow (by omega) _)
  omega

/-- (3) 8.2: the hard check point of the delivery premise ψ[t] is this step t of the formula:
  literally isNat(t) ⋏ ∃k∀x∃t σ_SAT_matrix, whose innermost first conjunct is PolyBound(t,x,k),
  holding at (t,x,k,e) iff t = U and 3-SAT is decided at that same t. -/
theorem endpoint_8_2_is_step_t (u : SyntacticTerm ℒₛₑₜ) :
    ((Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)/[u] =
      (Rewriting.emb (isNatOp.operator ![#0] : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[u] ⋏
      (Rewriting.emb ((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
          ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[u]) ∧
    σ_SAT_matrix = polyBoundGraph /[#0, #1, #2] ⋏
      ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1])) ∧
    (∀ t x k e, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) :=
  ⟨delivered_content u, rfl, formula_step_t_is_target⟩

/-- (3) 8.3 symmetry: the hard check point of the judgement premise is the same step t of σ_SAT_matrix. -/
theorem endpoint_8_3_is_step_t :
    Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) =
      Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] : SetTheorySemiformula Empty 1)) :
        Semiproposition ℒₛₑₜ 1) ⋎
      Rewriting.free (Rewriting.emb (∼((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
          ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1)) :
        Semiproposition ℒₛₑₜ 1) ∧
    σ_SAT_matrix = polyBoundGraph /[#0, #1, #2] ⋏
      ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1])) ∧
    (∀ t x k e, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) :=
  ⟨judged_content, rfl, formula_step_t_is_target⟩

/-- Content half of the reduction: assuming this step t is written down, its internal content is:
  delivering an e and a fixed k such that for every x this step t equals U(x,k),
  for every unfinished j the remaining 1-bit reading U - j > 0 lies within the same U, and for k ≥ 1 no finished number bounds all n. -/
theorem written_out_t_internal (e k : ℕ)
    (hw : ∀ x, ∃ t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim)) :
    (∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) ∧
    (∀ x t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) → t = polyBound x k) ∧
    (∀ x j, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k) ∧
    (1 ≤ k → ∀ T : ℕ, ∃ x, T < polyBound x k) := by
  obtain ⟨h1, h2, h3⟩ := step_t_not_written_out k e
  refine ⟨fun x => ?_, h1, fun x j hj => ⟨(h2 x j hj).1, (h2 x j hj).2.1⟩, h3⟩
  obtain ⟨t, ht⟩ := hw x
  exact ((formula_step_t_is_target t x k e).1 ht).2

/-- Every term in the language of set theory is a free variable. -/
theorem setTerm_is_fvar (t : SyntacticTerm ℒₛₑₜ) : ∃ n : ℕ, t = &n := by
  cases t with
  | bvar i => exact i.elim0
  | fvar n => exact ⟨n, rfl⟩
  | func f _ => exact f.elim

/-- Any term delivered by an exs step in a derivation is a variable &n, not a numeral;
  thus the premise of the 8.2 delivery step is literally isNat(&n) ⋏ ∃k∀x∃t σ_SAT_matrix(..., &n) (see endpoint_8_2_is_step_t). -/
theorem exs_witness_is_variable {Γ : LK.Sequent ℒₛₑₜ} {ψ : Semiproposition ℒₛₑₜ 1}
    {t : SyntacticTerm ℒₛₑₜ} (_s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄) : ∃ n : ℕ, ψ/[t] = ψ/[&n] := by
  obtain ⟨n, rfl⟩ := setTerm_is_fvar t
  exact ⟨n, rfl⟩

open Semiformula in
/-- What the judged premise of s says, read under the Clay clauses (σ_SAT_matrix_spec = 1.1–1.3 inside acceptsWithin/polyBound):
  the inner part ∃k∀x∃t σ_SAT_matrix at a machine code e is exactly the target ∃k∀x (acceptsWithin e x U ↔ SAT x). -/
theorem target_reads (e : ℕ) :
    (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1).Evalb ![e] ↔
      ∃ k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x := by
  simp only [eval_ex, eval_all]
  refine exists_congr fun k => forall_congr' fun x => ?_
  constructor
  · rintro ⟨t, ht⟩
    have h := (σ_SAT_matrix_spec t x k e).mp (by simpa [Matrix.comp_vecCons'] using ht)
    exact h.1 ▸ h.2
  · intro h
    exact ⟨polyBound x k, by simpa [Matrix.comp_vecCons'] using
      (σ_SAT_matrix_spec (polyBound x k) x k e).mpr ⟨rfl, h⟩⟩

/-- At the judged-formula layer (Proposition H keeps the bound ≤ U fixed):
  the clock clause PolyBound(t,x,k) holds at t = U for all e, k, x — this requirement always stands in the rules. -/
theorem target_requirement_holds (k x : ℕ) :
    ∃ t, t = polyBound x k ∧ polyBoundGraph.Evalb (t :> ![x, k]) :=
  ⟨polyBound x k, rfl, by rw [polyBoundGraph_spec, polyBoundChar_ofFn]⟩

/-- Reading out which clause the inner negation judged by s lands on under the Clay clauses:
  since the clock clause always holds (target_requirement_holds), the negation can only land on the acceptsWithin ↔ SatNat branch. -/
theorem judged_negation_lands (e : ℕ) :
    ¬ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1).Evalb ![e] ↔
      ∀ k, ∃ x, ¬ (acceptsWithin e x (polyBound x k) ↔ SatNat x) := by
  rw [target_reads]; push_neg; rfl

/-- Unfolding the negation judged by s via rule 1.2 (acceptsWithin_encode: accepting within t steps = result of running the universal machine for exactly t steps):
  the step count remains exactly U = polyBound (clock clause unchanged), and the negation lands solely on whether the output of that U-step run agrees with SatNat. -/
theorem judged_negation_unfolded (d : Turing.MultiTapeTM.Universal.Desc) (w : List Bool) (k : ℕ) :
    ¬ (acceptsWithin (Encodable.encode d) (Encodable.encode w) (polyBound (Encodable.encode w) k) ↔
        SatNat (Encodable.encode w)) ↔
      ¬ (Turing.MultiTapeTM.Universal.universal
            (d, w.map Turing.MultiTapeTM.Universal.eBit, polyBound (Encodable.encode w) k) =
          ([Turing.MultiTapeTM.Universal.eBit true], true) ↔ SatNat (Encodable.encode w)) := by
  rw [acceptsWithin_encode]

end PCNPStep2
#print axioms PCNPStep2.formula_step_t_is_target
#print axioms PCNPStep2.step_t_work_same_requirement
#print axioms PCNPStep2.step_t_half_loaded
#print axioms PCNPStep2.step_t_k_fixed_residual
#print axioms PCNPStep2.step_t_not_written_out
#print axioms PCNPStep2.endpoint_8_2_is_step_t
#print axioms PCNPStep2.endpoint_8_3_is_step_t
#print axioms PCNPStep2.written_out_t_internal
#print axioms PCNPStep2.setTerm_is_fvar
#print axioms PCNPStep2.exs_witness_is_variable
#print axioms PCNPStep2.target_reads
#print axioms PCNPStep2.target_requirement_holds
#print axioms PCNPStep2.judged_negation_lands
#print axioms PCNPStep2.judged_negation_unfolded
