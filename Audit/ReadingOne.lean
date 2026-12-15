import Audit.RulesM
/-! Reading 1, not reading 2; the n-split.
  The count is the Clay rules' requirement on derivation steps (reading 1), never
  “the count fits ⇔ P = NP” (reading 2). Three groups of theorems, each about the same objects as `chainM`
  (`OwnKFit`, `envOfSat`, the delivery data `exsData`, the target data `targetData`), with no new definition.
  (1) the 3-SAT count at the delivery data does not depend on the answer: the blocking holds under
      `ClayPVersusNP` and under `¬ ClayPVersusNP` alike (its proof never uses either);
  (2) reading 2 is not neutral: assuming “count fits ↔ ClayPVersusNP” settles one end (¬ ClayPVersusNP), and in fact
      that assumption is equivalent to ¬ ClayPVersusNP;
  (3) the n-split in the same environment envOfSat: when the data's input length n stays below a bound, one k fixed
      once fits every datum; when the data reach arbitrarily many variables m with n at most polynomial in m, no
      fixed k fits. n growing while m stays small does not block (shown by an explicit family). -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section ReadingOne

/-! ### (1) the count is independent of the answer -/

/-- The 3-SAT count at the delivery step's data is blocked at every
  fixed k both when `ClayPVersusNP` holds and when it does not. The proof is `ownKFit_none` and uses neither
  hypothesis: the blocking is the arithmetic of (m+1)·2^m against n^k+k, not a report of the answer. -/
theorem count_indep_answer_exs (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) :
    (Millennium.ClayPVersusNP → ¬ OwnKFit envOfSat (exsData &m k0 τ).1) ∧
      (¬ Millennium.ClayPVersusNP → ¬ OwnKFit envOfSat (exsData &m k0 τ).1) :=
  ⟨fun _ => ownKFit_none envOfSat_expKept (exsData_onto m k0 τ),
    fun _ => ownKFit_none envOfSat_expKept (exsData_onto m k0 τ)⟩

/-- The same for the target-negating step's data. -/
theorem count_indep_answer_target (k0 : SyntacticTerm ℒₒᵣ) :
    (Millennium.ClayPVersusNP → ¬ OwnKFit envOfSat (targetData k0).1) ∧
      (¬ Millennium.ClayPVersusNP → ¬ OwnKFit envOfSat (targetData k0).1) :=
  ⟨fun _ => ownKFit_none envOfSat_expKept (targetData_onto k0),
    fun _ => ownKFit_none envOfSat_expKept (targetData_onto k0)⟩

/-! ### (2) reading 2 settles an end by itself -/

/-- If “the delivery count fits ↔ ClayPVersusNP” were taken as the
  meaning of the count (reading 2), it would by itself give ¬ ClayPVersusNP, i.e. one end, because the count is
  blocked (`ownKFit_none`). Reading 2 presupposes an answer; reading 1 (the count constrains derivation steps,
  `chainM`) does not. -/
theorem reading2_settles (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) :
    (OwnKFit envOfSat (exsData &m k0 τ).1 ↔ Millennium.ClayPVersusNP) → ¬ Millennium.ClayPVersusNP :=
  fun h hP => ownKFit_none envOfSat_expKept (exsData_onto m k0 τ) (h.2 hP)

/-- Sharper: assuming reading 2 is exactly the same as asserting
  ¬ ClayPVersusNP. So reading 2 is not a neutral reading of the count; it is one of the two ends. -/
theorem reading2_iff_not_clay (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) :
    (OwnKFit envOfSat (exsData &m k0 τ).1 ↔ Millennium.ClayPVersusNP) ↔ ¬ Millennium.ClayPVersusNP := by
  have hN := ownKFit_none envOfSat_expKept (exsData_onto m k0 τ)
  constructor
  · exact fun h hP => hN (h.2 hP)
  · exact fun hP => ⟨fun h => absurd h hN, fun h => absurd h hP⟩

/-! ### (3) the n-split in the same environment -/

/-- Bounded input length: if every datum of the family has n ≤ N,
  one k fixed once (k = (N+1)·2^N) puts the 3-SAT count (m+1)·2^m within n^k+k at every datum. -/
theorem ownKFit_envOfSat_of_bounded {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N) :
    OwnKFit envOfSat xa := by
  obtain ⟨N, hN⟩ := h
  refine (ownKFit_iff envOfSat xa).2 ⟨(N + 1) * 2 ^ N, fun f => ?_⟩
  rw [firstSteps_envOfSat]
  have hm : varCount (xa f) ≤ N := le_trans (varCount_le_inputLen _) (hN f)
  have h1 : (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ (N + 1) * 2 ^ N :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hm)
  unfold polyBound; omega

/-- Growing m with n at most polynomial in m: if for some d the family
  has, for every M, a datum with m ≥ M and n ≤ (m+1)^d, then at every k fixed once some datum has its count
  (m+1)·2^m not within n^k+k; no k fits. -/
theorem ownKFit_envOfSat_none_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) :
    ¬ OwnKFit envOfSat xa := by
  obtain ⟨d, hd⟩ := h
  rw [ownKFit_iff]
  rintro ⟨k, hk⟩
  obtain ⟨N0, hN0⟩ := exists_poly_lt_two_pow ((d + 1) * k)
  obtain ⟨f, hM, hn⟩ := hd (N0 + 1)
  have hf := hk f
  rw [firstSteps_envOfSat] at hf
  set m := varCount (xa f)
  have ha : 1 ≤ m + 1 := by omega
  have h1 : inputLen (xa f) ^ k ≤ (m + 1) ^ ((d + 1) * k) := by
    calc inputLen (xa f) ^ k ≤ ((m + 1) ^ d) ^ k := Nat.pow_le_pow_left hn k
      _ = (m + 1) ^ (d * k) := by rw [← pow_mul]
      _ ≤ (m + 1) ^ ((d + 1) * k) := Nat.pow_le_pow_right ha (Nat.mul_le_mul_right _ (by omega))
  have h2 : k ≤ (d + 1) * k := Nat.le_mul_of_pos_left k (by omega)
  have h3 := hN0 (m + 1) (by omega)
  have h4 : 2 ^ (m + 1) ≤ (m + 1) * 2 ^ m := by
    have e : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [e]; exact Nat.mul_le_mul_right _ (by omega)
  unfold polyBound at hf
  omega

/-- The unit-clause formulas x_0 ∧ … ∧ x_{N−1}: n ≤ (m+1)^5 (from `length_unitCNF`, n ≤ 8N²+11N). -/
theorem unitCNF_poly (N : ℕ) :
    inputLen (encode (encCNF (unitCNF N))) ≤ (varCount (encode (encCNF (unitCNF N))) + 1) ^ 5 := by
  rw [varCount_encCNF, varC_unitCNF, inputLen_encode]
  have h := length_unitCNF N
  have e : (N + 1) ^ 5 = N ^ 5 + 5 * N ^ 4 + 10 * N ^ 3 + 10 * N ^ 2 + 5 * N + 1 := by ring
  have h3 : N ≤ N ^ 3 := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp [h0]
    · exact Nat.le_self_pow (by norm_num) N
  have : 8 * N * N + 11 * N ≤ (N + 1) ^ 5 := by rw [e]; nlinarith
  omega

/-- The delivery data meet the hypothesis of `ownKFit_envOfSat_none_of_growing` (every datum, the unit-clause ones
  included, is reached), so the growing-m clause is not vacuous: it is satisfied by the data `chainM` uses. -/
theorem exsData_growing (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) :
    ∃ d, ∀ M, ∃ f, M ≤ varCount ((exsData &m k0 τ).1 f) ∧
      inputLen ((exsData &m k0 τ).1 f) ≤ (varCount ((exsData &m k0 τ).1 f) + 1) ^ d := by
  refine ⟨5, fun M => ?_⟩
  obtain ⟨f, hf⟩ := exsData_onto m k0 τ (encode (encCNF (unitCNF M)))
  refine ⟨f, ?_, ?_⟩
  · rw [hf, varCount_encCNF, varC_unitCNF]
  · rw [hf]; exact unitCNF_poly M

/-- The bounded clause is not vacuous: the data f ↦ f 0 cut at input
  length ≤ N (a datum with larger n is replaced by the empty word) form a family meeting it. -/
theorem bounded_family_exists (N : ℕ) :
    ∃ xa : (ℕ → ℕ) → ℕ, (∀ f, inputLen (xa f) ≤ N) ∧ OwnKFit envOfSat xa := by
  classical
  let xa : (ℕ → ℕ) → ℕ := fun f => if inputLen (f 0) ≤ N then f 0 else encode ([] : List Bool)
  have hb : ∀ f, inputLen (xa f) ≤ N := by
    intro f; simp only [xa]; split_ifs with h
    · exact h
    · rw [inputLen_encode]; simp
  exact ⟨xa, hb, ownKFit_envOfSat_of_bounded ⟨N, hb⟩⟩

/-- n alone growing does not block: the formulas
  x_0 ∧ x_0 ∧ … ∧ x_0 (N copies of the one unit clause) have n ≥ N but m ≤ 1, and k = 4 fits every datum of that
  family. So what blocks in `ownKFit_envOfSat_none_of_growing` is m growing with n at most polynomial in m, not n
  growing by itself. -/
theorem n_unbounded_not_enough :
    (∀ N, ∃ f : ℕ → ℕ, N ≤ inputLen (encode (encCNF (List.replicate (f 0) [((0, true) : Literal ℕ)])))) ∧
      OwnKFit envOfSat (fun f => encode (encCNF (List.replicate (f 0) [((0, true) : Literal ℕ)]))) := by
  have hvars : ∀ N, CNF.vars (List.replicate N [((0, true) : Literal ℕ)] : CNF ℕ) = List.replicate N 0 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      simp only [List.replicate_succ] at ih ⊢
      simp [CNF.vars]
  constructor
  · intro N
    refine ⟨fun _ => N, ?_⟩
    rw [inputLen_encode]
    have := SAT.length_vars_le (List.replicate N [((0, true) : Literal ℕ)])
    rw [hvars] at this; simpa using this
  · refine (ownKFit_iff _ _).2 ⟨4, fun f => ?_⟩
    rw [firstSteps_envOfSat, varCount_encCNF]
    have hv : varC (List.replicate (f 0) [((0, true) : Literal ℕ)]) ≤ 1 := by
      rw [varC, hvars, ← List.card_toFinset]
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [List.mem_toFinset, List.mem_replicate] at ha hb
      rw [ha.2, hb.2]
    have h4 : (varC (List.replicate (f 0) [((0, true) : Literal ℕ)]) + 1) *
        2 ^ varC (List.replicate (f 0) [((0, true) : Literal ℕ)]) ≤ 4 := by
      interval_cases (varC (List.replicate (f 0) [((0, true) : Literal ℕ)])) <;> norm_num
    unfold polyBound; omega

end ReadingOne
end PCNPStep2
