import PCNPStep2.TaskFact

/-!
  Propositions A, A', and B, using only problem objects
  (polyBound = the n^k+k bound of PolyBound in σ_SAT_matrix, inputLen), consistent with stmtF_task_holds.
  Proposition A (Lemmas 2-4 → Step 8): for any fixed k (U does not adapt to n),
    · n has no maximum (for every N, there is a longer input);
    · at each n, U is finite, and any amount fits in U (r·W ≤ U, stmtF (i));
    · no fixed compression ratio r suffices: for every N, at some n ≥ N there is work requiring sharper compression than r —
      as n grows, the required compression approaches infinite compression (without already being infinite).
  A'/B: regardless of formulation or choice of k, this holds (∀ k).
  No extra definitions, premises, or axioms; no soundness; no machine extracted; no runtime properties assumed.
-/

namespace PCNPStep2

theorem inputLen_unbounded (N : ℕ) : ∃ x, N ≤ inputLen x :=
  ⟨Encodable.encode (List.replicate N false), by simp [inputLen_encode]⟩

/-- Proposition A, together with A'/B: holds for all k (every formulation). -/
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

/-- Distinction: "≤ U holds" is not "delivering the final T_M". By Proposition A (iii):
  for any k, U = polyBound x k is not a final bound for all quantities (larger quantities always exceed it). -/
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
