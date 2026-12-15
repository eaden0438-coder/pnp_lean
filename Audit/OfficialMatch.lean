import Audit.StepsRuleIff
import Audit.SearchMachine
import Audit.ReadingOne
import Audit.RunPremiseRemoved
import Audit.CandidateCells
/-! Official-match theorems for the three definitions `SettlesAt`, `taskCells`, `firstSteps`, and one assembly
  theorem. No new public definition; no existing definition is changed.

  * `settlesAt_official`: in σ_SAT's environment, a candidate set B ⊆ {0,1}^m settles the target exactly when, at every
    cslib CNF φ with m distinct variables, σ_SAT's predicate `SatNat` at φ's Cook input holds iff some candidate of B
    satisfies φ under cslib's `CNF.eval`. The definition speaks of abstract constraint instances (`Cons`) and the closure
    `Clo`; the theorem speaks only of cslib CNF formulas, cslib's evaluation and σ_SAT's predicate.
  * `taskCells_official`: at every datum x, `taskCells envOfSat x` is the least (attained) value, over the candidate sets
    of the previous item, of the sum of cslib's code lengths (`encFintype` of the candidate, `encBool` of its verdict);
    at a cslib CNF φ it equals (varC φ + 1)·2^(varC φ).
  * `firstSteps_official`: `firstSteps envOfSat x` is the same least value, and at every k it lies within rule 1.3's
    window |w|^k + k (w the Cook input of x) exactly when some official `Env` machine, run on w, has that many cells
    beyond w and its official step count `Env.tM` is within |w|^k + k.
  * `shortcut_task_as_m_grows`: the conclusion of `chainK` for a machine e at its own k, placed at data where the number
    of distinct variables m grows (n at most polynomial in m). Neither end is asserted; no machine lower bound. -/

open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Encoding

namespace PCNPStep2
section OfficialMatch

private theorem ptUnitCNF_dedup {m : ℕ} (t : Fin m → Bool) : (pointCNF m t).vars.dedup = List.range m := by
  rw [vars_pointCNF]; exact List.dedup_eq_self.2 List.nodup_range

private theorem idxOf_range {m v : ℕ} (hv : v < m) : (List.range m).idxOf v = v := by
  have hmem : v ∈ List.range m := List.mem_range.2 hv
  have hlt : (List.range m).idxOf v < (List.range m).length := List.idxOf_lt_length_of_mem hmem
  have h := List.getElem_idxOf hlt
  rw [List.getElem_range] at h
  exact h

private theorem extendL_range {m : ℕ} (u : Fin m → Bool) (j : Fin m) :
    extendL (List.range m) u (j : ℕ) = u j := by
  have hj : (List.range m).idxOf (j : ℕ) < m := by rw [idxOf_range j.isLt]; exact j.isLt
  unfold extendL
  rw [dite_cond_eq_true (eq_true hj)]
  congr 1; exact Fin.ext (idxOf_range j.isLt)

private theorem ptUnitCNF_eval {m : ℕ} (t u : Fin m → Bool) :
    (pointCNF m t).eval (extendL (pointCNF m t).vars.dedup u) = true ↔ u = t := by
  have hev : ∀ σ : ℕ → Bool, (pointCNF m t).eval σ = true ↔ ∀ j : Fin m, σ j = t j := by
    intro σ
    rw [pointCNF_eq_fix, eval_fixCNF]
    simp
  rw [hev, ptUnitCNF_dedup]
  simp only [extendL_range]
  exact ⟨fun h => funext h, fun h j => by rw [h]⟩

private theorem ptUnitCNF_sat {m : ℕ} (t : Fin m → Bool) : (pointCNF m t).Satisfiable :=
  (satisfiable_iff_extendL (pointCNF m t) (varC_pointCNF m t).symm).2 ⟨t, (ptUnitCNF_eval t t).2 rfl⟩

/-- in σ_SAT's environment, a candidate set B ⊆ {0,1}^m settles the target exactly when, at every cslib CNF φ with m
  distinct variables, σ_SAT's predicate at φ's Cook input (`SatNat (encode (encCNF φ))`) holds iff some candidate of B,
  read as an assignment of φ's variables, satisfies φ under cslib's evaluation. -/
theorem settlesAt_official {m : ℕ} (B : Finset (Fin m → Bool)) :
    SettlesAt envOfSat B ↔ ∀ φ : CNF ℕ, varC φ = m →
      (SatNat (encode (encCNF φ)) ↔ ∃ t ∈ B, φ.eval (extendL φ.vars.dedup t) = true) := by
  constructor
  · intro hB φ hφ
    rw [(settlesAt_envOfSat_iff B).1 hB, SatNat_encCNF, satisfiable_iff_extendL φ hφ.symm]
    simp
  · intro h
    refine (settlesAt_envOfSat_iff B).2 (Finset.eq_univ_of_forall fun t => ?_)
    obtain ⟨u, hu, hev⟩ := (h (pointCNF m t) (varC_pointCNF m t)).1 ((SatNat_encCNF _).2 (ptUnitCNF_sat t))
    rwa [(ptUnitCNF_eval t u).1 hev] at hu

/-- at every datum x, `taskCells envOfSat x` is the least value, attained, of the sum of cslib's code lengths (the
  candidate's `encFintype` code and its verdict's `encBool` code) over the candidate sets R that decide σ_SAT's
  predicate at every cslib CNF with m distinct variables (m read off x); at a cslib CNF φ it is (varC φ + 1)·2^(varC φ). -/
theorem taskCells_official (x : ℕ) :
    IsLeast {c | ∃ R : Finset (Fin (varCount x) → Bool),
        (∀ φ : CNF ℕ, varC φ = varCount x →
          (SatNat (encode (encCNF φ)) ↔ ∃ t ∈ R, φ.eval (extendL φ.vars.dedup t) = true)) ∧
        c = ∑ t ∈ R, ((Encoding.encFintype (Fin (varCount x) → Bool) t).length +
          (Encoding.encBool (verdict x t)).length)}
      (taskCells envOfSat x) ∧
    ∀ φ : CNF ℕ, taskCells envOfSat (encode (encCNF φ)) = (varC φ + 1) * 2 ^ varC φ := by
  have hcell : ∀ t : Fin (varCount x) → Bool,
      (Encoding.encFintype (Fin (varCount x) → Bool) t).length + (Encoding.encBool (verdict x t)).length =
        varCount x + 1 := fun t => by
    rw [← candCells_official]; exact candTotalCells_eq x t
  have hval : taskCells envOfSat x = (varCount x + 1) * 2 ^ varCount x := firstSteps_envOfSat x
  have hmem : ∀ c, c ∈ {c | ∃ R : Finset (Fin (varCount x) → Bool),
        (∀ φ : CNF ℕ, varC φ = varCount x →
          (SatNat (encode (encCNF φ)) ↔ ∃ t ∈ R, φ.eval (extendL φ.vars.dedup t) = true)) ∧
        c = ∑ t ∈ R, ((Encoding.encFintype (Fin (varCount x) → Bool) t).length +
          (Encoding.encBool (verdict x t)).length)} ↔ c = taskCells envOfSat x := by
    intro c
    simp only [Set.mem_ofPred_eq, ← settlesAt_official]
    constructor
    · rintro ⟨R, hR, rfl⟩
      rw [(settlesAt_envOfSat_iff R).1 hR, hval, Finset.sum_congr rfl (fun t _ => hcell t)]
      simp [mul_comm]
    · rintro rfl
      refine ⟨Finset.univ, (settlesAt_envOfSat_iff _).2 rfl, ?_⟩
      rw [hval, Finset.sum_congr rfl (fun t _ => hcell t)]
      simp [mul_comm]
  refine ⟨⟨(hmem _).2 rfl, fun c hc => ((hmem c).1 hc).ge⟩, fun φ => ?_⟩
  change firstSteps envOfSat _ = _
  rw [firstSteps_envOfSat, varCount_encCNF]

/-- `firstSteps envOfSat x` is the least value of `taskCells_official`, and at every k it lies within rule 1.3's window
  |w|^k + k at the Cook input w of x exactly when some official `Env` machine, run on w, has that many cells beyond w
  and official step count `Env.tM` within |w|^k + k (rule 1.1: one step per cell; rule 1.2: the process counted). -/
theorem firstSteps_official (x : ℕ) :
    IsLeast {c | ∃ R : Finset (Fin (varCount x) → Bool),
        (∀ φ : CNF ℕ, varC φ = varCount x →
          (SatNat (encode (encCNF φ)) ↔ ∃ t ∈ R, φ.eval (extendL φ.vars.dedup t) = true)) ∧
        c = ∑ t ∈ R, ((Encoding.encFintype (Fin (varCount x) → Bool) t).length +
          (Encoding.encBool (verdict x t)).length)}
      (firstSteps envOfSat x) ∧
    ∀ k : ℕ, firstSteps envOfSat x ≤ polyBound x k ↔
      ∃ M : Env.TuringMachine Bool,
        (∃ n, tapeLen (Env.init M (envInput x)) + firstSteps envOfSat x ≤ tapeLen (Env.run M (envInput x) n)) ∧
        Env.tM M (envInput x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞) := by
  refine ⟨(taskCells_official x).1, fun k => ?_⟩
  rw [polyBound, inputLen_eq_envInput]
  constructor
  · intro h
    refine ⟨writerTM Bool (firstSteps envOfSat x), ⟨_, writer_cells _ _⟩, ?_⟩
    rw [writer_tM]; exact_mod_cast h
  · rintro ⟨M, hW, hT⟩
    exact_mod_cast (cells_le_tM M _ _ hW).trans hT

/-- for a machine e meeting the official requirement at its k (stated as a premise, not claimed), at data where the
  number of distinct variables m grows (n at most polynomial in m): for every M there is a datum with m ≥ M at which
  the target's required count (m+1)·2^m is past e's own window n^k + k; there, every shared candidate set C whose cells
  (m+1)·|C| lie within that window has fewer than 2^m candidates, its task that must be completed (`compTaskI`) is the
  same at every round and nonempty at every round, a candidate is in it exactly when the environment's operations from
  C do not settle the instance whose only solution is that candidate, and each of its candidates is in the read set of
  e's search at that instance. Moreover no k fixed once meets the environment's own window on these data
  (`ownKFit_envOfSat_none_of_growing`). Neither end is asserted; nothing is said about whether such an e exists, and
  no lower bound on any machine is stated. -/
theorem shortcut_task_as_m_grows {e k : ℕ} (hfit : FitsWith SatNat e k) {xa : (ℕ → ℕ) → ℕ}
    (hg : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) :
    (∀ M : ℕ, ∃ f, M ≤ varCount (xa f) ∧ polyBound (xa f) k < firstSteps envOfSat (xa f) ∧
      ∀ C : Finset (Fin (varCount (xa f)) → Bool), (varCount (xa f) + 1) * C.card ≤ polyBound (xa f) k →
        C.card < 2 ^ varCount (xa f) ∧
        (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧
        (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧
        ∀ i t, t ∈ compTaskI C i → t ∈ deciderSelK (machineB e k) (ptCons t)) ∧
    ¬ OwnKFit envOfSat xa := by
  refine ⟨fun M => ?_, ownKFit_envOfSat_none_of_growing hg⟩
  obtain ⟨d, hd⟩ := hg
  obtain ⟨N0, hN0⟩ := exists_poly_lt_two_pow ((d + 1) * k)
  obtain ⟨f, hM, hn⟩ := hd (max M (N0 + 1))
  have hMm : max M (N0 + 1) ≤ varCount (xa f) := hM
  have hpast : polyBound (xa f) k < firstSteps envOfSat (xa f) := by
    rw [firstSteps_envOfSat]
    generalize hm : varCount (xa f) = m at hn hMm
    have ha : 1 ≤ m + 1 := by omega
    have h1 : inputLen (xa f) ^ k ≤ (m + 1) ^ ((d + 1) * k) := by
      calc inputLen (xa f) ^ k ≤ ((m + 1) ^ d) ^ k := Nat.pow_le_pow_left hn k
        _ = (m + 1) ^ (d * k) := by rw [← pow_mul]
        _ ≤ (m + 1) ^ ((d + 1) * k) := Nat.pow_le_pow_right ha (Nat.mul_le_mul_right _ (by omega))
    have h2 : k ≤ (d + 1) * k := Nat.le_mul_of_pos_left k (by omega)
    have h3 := hN0 (m + 1) (by omega)
    have h4 : 2 ^ (m + 1) ≤ (m + 1) * 2 ^ m := by
      have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [e2]; exact Nat.mul_le_mul_right _ (by omega)
    unfold polyBound
    omega
  refine ⟨f, le_trans (le_max_left _ _) hMm, hpast, fun C hC => ?_⟩
  have hlt : C.card < 2 ^ varCount (xa f) := by
    rw [firstSteps_envOfSat] at hpast
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hC hpast)
  have hm1 : 1 ≤ varCount (xa f) := le_trans (by omega) (le_trans (le_max_right M (N0 + 1)) hMm)
  obtain ⟨-, -, -, -, -, hK⟩ := chainK (e := e) (k := k) hfit hm1
  obtain ⟨h1, h2, h3, h4⟩ := hK.2 C hlt
  exact ⟨hlt, h1, h2, h3, h4⟩

end OfficialMatch
end PCNPStep2
