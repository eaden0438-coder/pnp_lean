import Audit.LossTheorem
/-! Datum-own settling conditions: SettlesAt without the cross-instance condition.

  Attempt: drop the cross-instance condition of `SettlesAt` and ask for a read set settling the target at the datum's
  own input only. This file proves what that gives; it does not build a new main chain (see AUDIT_datum_settles.md).

  * Data: `unsatCNF N` = ¬x_0 ∧ x_0 ∧ x_1 ∧ … ∧ x_N, a cslib CNF of unit clauses with m = N+1 distinct variables,
    unsatisfiable, with n ≤ (m+1)^7; at its datum every candidate's 1-bit verdict is 0 (`verdict_unsatData`).
  * Two-sided datum-own condition `SettlesOwn2 Γ x B` (verdict-vector view): every 0/1 vector v over {0,1}^m that
    agrees with x's verdicts on B, and that the environment's operations keep closed on its 1s (what the environment
    supplies: operations carry solutions to solutions), has the same answer (∃ a 1) as x. At an unsatisfiable datum,
    in every environment whose operations are idempotent, B must be all of {0,1}^m (`settlesOwn2_univ_of_idem`). This
    holds for 3-SAT's environment (`idem_envOfSat`) and equally for 2-SAT's (`idem_twoLangS`): the per-input
    two-sided condition blocks 2-SAT on the same data (`perInput2_blocks_twoLangS`), so the 2-SAT control does not fit.
  * One-sided datum-own condition `SettlesOwn1 x B` (if x is satisfiable, B has a candidate with verdict 1): one
    candidate at most suffices at every datum, so it blocks nothing in 3-SAT (`perInput1_fits_envOfSat`).

-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section DatumSettles

/-! ### growing unsatisfiable data (cslib CNF, linked to the existing encoding) -/

/-- ¬x_0 ∧ x_0 ∧ x_1 ∧ … ∧ x_N: unit clauses, m = N+1. -/
def unsatCNF (N : ℕ) : CNF ℕ := [((0, false) : Literal ℕ)] :: unitCNF (N + 1)

theorem unsatCNF_vars (N : ℕ) : (unsatCNF N).vars = 0 :: List.range (N + 1) := by
  simp [unsatCNF, CNF.vars, ← unitCNF_vars]

theorem varC_unsatCNF (N : ℕ) : varC (unsatCNF N) = N + 1 := by
  rw [varC, unsatCNF_vars, List.dedup_cons_of_mem (by simp), List.Nodup.dedup List.nodup_range]; simp

theorem unsatCNF_unit (N : ℕ) : ∀ c ∈ unsatCNF N, c.length = 1 := by
  intro c hc
  simp only [unsatCNF, unitCNF, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with rfl | ⟨i, -, rfl⟩ <;> rfl

theorem not_satisfiable_unsatCNF (N : ℕ) : ¬ (unsatCNF N).Satisfiable := by
  rintro ⟨σ, h⟩
  simp [unsatCNF, unitCNF, CNF.eval, Clause.eval, Literal.eval] at h
  have := h.2 0 (Nat.zero_le _); rw [h.1] at this; exact absurd this (by decide)

theorem length_unsatCNF (N : ℕ) : (encCNF (unsatCNF N)).length ≤ (encCNF (unitCNF (N + 1))).length + 100 := by
  simp only [encCNF, Cslib.Encoding.length_encList, Turing.MultiTapeTM.length_encPair, unsatCNF, List.map_cons,
    List.sum_cons]
  simp [Encoding.encNat]
  omega

/-- the unsatisfiable data: n ≤ (m+1)^7. -/
theorem unsatCNF_poly (N : ℕ) :
    inputLen (encode (encCNF (unsatCNF N))) ≤ (varCount (encode (encCNF (unsatCNF N))) + 1) ^ 7 := by
  rw [varCount_encCNF, varC_unsatCNF, inputLen_encode]
  have h1 := length_unsatCNF N
  have h2 := length_unitCNF (N + 1)
  have h3 : (N + 1 + 1) ^ 2 * 2 ^ 5 ≤ (N + 1 + 1) ^ 2 * (N + 1 + 1) ^ 5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)
  have e : (N + 1 + 1) ^ 7 = (N + 1 + 1) ^ 2 * (N + 1 + 1) ^ 5 := by ring
  rw [e]; nlinarith

/-- at the unsatisfiable data every candidate's 1-bit verdict is 0 (official σ_SAT predicate, `SatNat_encCNF`). -/
theorem verdict_unsatData (N : ℕ) (t : Fin (varCount (encode (encCNF (unsatCNF N)))) → Bool) :
    verdict (encode (encCNF (unsatCNF N))) t = false := by
  have h : ¬ SatNat (encode (encCNF (unsatCNF N))) := by
    rw [SatNat_encCNF]; exact not_satisfiable_unsatCNF N
  rw [satNat_iff_verdict] at h
  simpa using fun ht => h ⟨t, ht⟩

theorem unsatData_growing :
    ∃ d : ℕ, ∀ M : ℕ, ∃ f : ℕ → ℕ, M ≤ varCount (encode (encCNF (unsatCNF (f 0)))) ∧
      inputLen (encode (encCNF (unsatCNF (f 0)))) ≤ (varCount (encode (encCNF (unsatCNF (f 0)))) + 1) ^ d :=
  ⟨7, fun M => ⟨fun _ => M, by simp only [varCount_encCNF, varC_unsatCNF]; omega, unsatCNF_poly M⟩⟩

/-! ### two-sided, datum-own -/

/-- two-sided, at the datum x only (verdict-vector view): every 0/1 vector over {0,1}^m that agrees with x's 1-bit
  verdicts on B, and whose 1s the environment's operations keep closed, has the same answer as x. -/
def SettlesOwn2 (Γ : LangS) (x : ℕ) (B : Finset (Fin (varCount x) → Bool)) : Prop :=
  ∀ v : (Fin (varCount x) → Bool) → Bool, (∀ t ∈ B, v t = verdict x t) →
    (∀ (r : ℕ) (f : (Fin r → Bool) → Bool) (s : Fin r → Fin (varCount x) → Bool), ClosedS Γ f →
      (∀ i, v (s i) = true) → v (colApply f s) = true) →
    ((∃ t, v t = true) ↔ SatNat x)

/-- every operation of Γ is idempotent. -/
def IdemOps (Γ : LangS) : Prop := ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS Γ f → ∀ b, f (fun _ => b) = b

/-- at an unsatisfiable datum, in every environment with idempotent operations, a two-sided datum-own settling set is
  all of {0,1}^m. Nothing about 3-SAT's structure is used. -/
theorem settlesOwn2_univ_of_idem {Γ : LangS} (hI : IdemOps Γ) {x : ℕ} (hx : ¬ SatNat x)
    {B : Finset (Fin (varCount x) → Bool)} (hB : SettlesOwn2 Γ x B) : B = Finset.univ := by
  classical
  have hv0 : ∀ t, verdict x t = false := fun t => by
    rw [satNat_iff_verdict] at hx; simpa using fun ht => hx ⟨t, ht⟩
  refine Finset.eq_univ_of_forall fun t => ?_
  by_contra ht
  have := (hB (fun u => decide (u = t)) (fun u hu => by
      have : u ≠ t := fun h => ht (h ▸ hu)
      simp [this, hv0 u])
    (fun r f s hf hs => by
      have hs' : ∀ i, s i = t := fun i => by simpa using hs i
      have : colApply f s = t := by
        funext j; simp only [colApply, hs']; exact hI r f hf (t j)
      simp [this])).1 ⟨t, by simp⟩
  exact hx this

/-- an environment containing, for each b, a relation true exactly at the constant tuple b has idempotent
  operations. -/
theorem idem_of_consts {Γ : LangS}
    (h : ∀ b : Bool, ∃ w, ∃ R : (Fin w → Bool) → Bool, ⟨w, R⟩ ∈ Γ ∧ ∀ a, R (fun _ => a) = (a == b)) :
    IdemOps Γ := by
  intro r f hf b
  obtain ⟨w, R, hR, hc⟩ := h b
  have := hf _ hR (fun _ _ => b) (fun _ => by show R (fun _ => b) = true; rw [hc]; simp)
  change R (fun _ => f (fun _ => b)) = true at this
  rw [hc] at this
  simpa using this

theorem idem_envOfSat : IdemOps envOfSat :=
  idem_of_consts fun b => ⟨3, _, threeSAT_sub_envOfSat (cl3_mem b), fun a => clauseRel3_const a b⟩

theorem clauseRel2_const (a b : Bool) : clauseRel (w := 2) (fun _ => b) (fun _ => a) = (a == b) := by
  cases a <;> cases b <;> decide

theorem idem_twoLangS : IdemOps twoLangS :=
  idem_of_consts fun b => ⟨2, _, ⟨fun _ => b, rfl⟩, fun a => clauseRel2_const a b⟩

/-- the same per-input count in both environments: at the unsatisfiable data, a two-sided datum-own settling set
  costs 2^m official steps (one per candidate, `readStepsG_eq`), in 3-SAT's environment and in 2-SAT's alike. -/
theorem perInput2_readSteps {Γ : LangS} (hI : IdemOps Γ) (N : ℕ)
    {B : Finset (Fin (varCount (encode (encCNF (unsatCNF N)))) → Bool)}
    (hB : SettlesOwn2 Γ (encode (encCNF (unsatCNF N))) B) :
    readStepsG (encode (encCNF (unsatCNF N))) B = 2 ^ varCount (encode (encCNF (unsatCNF N))) := by
  have hx : ¬ SatNat (encode (encCNF (unsatCNF N))) := by
    rw [SatNat_encCNF]; exact not_satisfiable_unsatCNF N
  rw [readStepsG_eq, settlesOwn2_univ_of_idem hI hx hB]; simp

/-- as m grows (n at most polynomial in m), no k fixed once fits the two-sided datum-own condition, in every
  environment with idempotent operations. -/
theorem perInput2_none_of_idem {Γ : LangS} (hI : IdemOps Γ) :
    ¬ ∃ k, ∀ N, ∃ B, SettlesOwn2 Γ (encode (encCNF (unsatCNF N))) B ∧
      readStepsG (encode (encCNF (unsatCNF N))) B ≤ (polyBound (encode (encCNF (unsatCNF N))) k : ℕ∞) := by
  rintro ⟨k, hk⟩
  obtain ⟨f, hf⟩ := datum_past_count_of_growing (xa := fun f => encode (encCNF (unsatCNF (f 0))))
    unsatData_growing k
  obtain ⟨B, hB, hle⟩ := hk (f 0)
  rw [perInput2_readSteps hI (f 0) hB] at hle
  have : 2 ^ varCount (encode (encCNF (unsatCNF (f 0)))) ≤ polyBound (encode (encCNF (unsatCNF (f 0)))) k := by
    exact_mod_cast hle
  omega

theorem perInput2_blocks_envOfSat :
    ¬ ∃ k, ∀ N, ∃ B, SettlesOwn2 envOfSat (encode (encCNF (unsatCNF N))) B ∧
      readStepsG (encode (encCNF (unsatCNF N))) B ≤ (polyBound (encode (encCNF (unsatCNF N))) k : ℕ∞) :=
  perInput2_none_of_idem idem_envOfSat

/-- the control: the same two-sided datum-own condition blocks 2-SAT's environment on the same data. -/
theorem perInput2_blocks_twoLangS :
    ¬ ∃ k, ∀ N, ∃ B, SettlesOwn2 twoLangS (encode (encCNF (unsatCNF N))) B ∧
      readStepsG (encode (encCNF (unsatCNF N))) B ≤ (polyBound (encode (encCNF (unsatCNF N))) k : ℕ∞) :=
  perInput2_none_of_idem idem_twoLangS

/-! ### one-sided, datum-own -/

/-- one-sided, at the datum x only: if x is satisfiable, B has a candidate whose verdict is 1. -/
def SettlesOwn1 (x : ℕ) (B : Finset (Fin (varCount x) → Bool)) : Prop :=
  SatNat x → ∃ t ∈ B, verdict x t = true

theorem settlesOwn1_card_le_one (x : ℕ) : ∃ B, B.card ≤ 1 ∧ SettlesOwn1 x B := by
  classical
  by_cases hx : SatNat x
  · obtain ⟨t, ht⟩ := (satNat_iff_verdict x).1 hx
    exact ⟨{t}, by simp, fun _ => ⟨t, by simp, ht⟩⟩
  · exact ⟨∅, by simp, fun h => absurd h hx⟩

/-- the one-sided datum-own condition blocks nothing: k = 1 fits at every datum. -/
theorem perInput1_fits_envOfSat :
    ∃ k, ∀ x, ∃ B, SettlesOwn1 x B ∧ readStepsG x B ≤ (polyBound x k : ℕ∞) := by
  refine ⟨1, fun x => ?_⟩
  obtain ⟨B, hc, hB⟩ := settlesOwn1_card_le_one x
  refine ⟨B, hB, ?_⟩
  rw [readStepsG_eq]
  have : B.card ≤ polyBound x 1 := by unfold polyBound; omega
  exact_mod_cast this

end DatumSettles
end PCNPStep2
