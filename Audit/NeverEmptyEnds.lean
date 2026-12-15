import Audit.NeverEmptyBridge

/-! Point 1 of the
   self-review: in `chainT` the both-ends part is `chainM_rounds` placed beside the never-empty facts. Here each
  end's ¬ is derived through the never-empty task (`compTaskI`): the ∃-step requirement of `ClayStepsRuleM` (rules
  1.2/1.3, every step counted at a k fixed once) puts the target's required count within n^k+k; as m grows (n at most
  polynomial in m) the read set that this count counts, at some datum, has fewer than 2^m candidates; there the task
  that must be completed is nonempty at every round and the next round has the same task (no last round); a read set
  that settles the target leaves that task empty at every round; the last two cannot both hold, and that is the ¬.

  * `settling_task_empty`: a read set that settles the target (`SettlesAt`) leaves the task empty at every round.
  * `settling_full_of_never_empty`: hence, by the never-empty task (`no_round_empty`), it has at least 2^m candidates.
  * `fit_reads_proper_subset`: at a k fixed once with the required count within n^k+k at every datum, as m grows some
    datum's counted read set settles the target, has fewer than 2^m candidates, and its task is nonempty at every round
    with the same task at the next round.
  * `ownKFit_none_via_open`: the step's own-k requirement is not met; the final contradiction is task nonempty
    (`compTaskI_open` via `nextRound_same_open`) against task empty (`settling_task_empty`).
  * `chainO`: only hCon; ¬ClayDerivesRuleM σ_SAT ∧ ¬ClayDerivesRuleM (∼σ_SAT), each end through the above.
  No new definition. No machine lower bound (the counted object is the target's required 1-bit computation, the least
  settling read set, not any machine). The per-round count equality (m+1)·2^m is not used. Neither end is asserted. -/

open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Encoding

namespace PCNPStep2
section NeverEmptyEnds

/-- a read set that settles the target in 3-SAT's environment leaves the task that must be completed empty, at every
  round. -/
theorem settling_task_empty {m : ℕ} {R : Finset (Fin m → Bool)} (hR : SettlesAt envOfSat R) (i : ℕ) :
    compTaskI R i = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro t ht
  exact ((compTaskI_iff_target R i t).1 ht) (hR (ptCons t) (ptCons_inst t))

/-- through the never-empty task: a settling read set has at least 2^m candidates (with fewer, the task would be
  nonempty at round 0, `no_round_empty`). A fact about read sets of the environment, not about any machine. -/
theorem settling_full_of_never_empty {m : ℕ} {R : Finset (Fin m → Bool)} (hR : SettlesAt envOfSat R) :
    2 ^ m ≤ R.card :=
  Nat.not_lt.1 fun hc => no_round_empty hc 0 (settling_task_empty hR 0)

/-- at a k fixed once with the target's required count (first step) within n^k+k at every datum: as m grows (n at most
  polynomial in m) some datum's counted read set settles the target and has fewer than 2^m candidates, so the task that
  must be completed is nonempty at every round and the next round has the same task. -/
theorem fit_reads_proper_subset {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ)
    (hk : ∀ f, firstSteps envOfSat (xa f) ≤ polyBound (xa f) k) :
    ∃ f, ∃ R : Finset (Fin (varCount (xa f)) → Bool), SettlesAt envOfSat R ∧
      (varCount (xa f) + 1) * R.card ≤ polyBound (xa f) k ∧ R.card < 2 ^ varCount (xa f) ∧
      ∀ i, compTaskI R (i + 1) = compTaskI R i ∧ (compTaskI R i).Nonempty ∧ (compTaskI R (i + 1)).Nonempty := by
  obtain ⟨f, hf⟩ := datum_past_window_of_growing h k
  have hne : {c | ∃ R : Finset (Fin (varCount (xa f)) → Bool), SettlesAt envOfSat R ∧
      c = ∑ t ∈ R, candTotalCells (xa f) t}.Nonempty :=
    ⟨_, Finset.univ, (coversSet_univ_iff envOfSat _).1 (coversSet_self envOfSat _), rfl⟩
  obtain ⟨R, hR, hc⟩ := Nat.sInf_mem hne
  have hsum : ∑ t ∈ R, candTotalCells (xa f) t = (varCount (xa f) + 1) * R.card := by
    simp [candTotalCells_eq, mul_comm]
  have hle : (varCount (xa f) + 1) * R.card ≤ polyBound (xa f) k := by
    have h1 := hk f
    unfold firstSteps taskCells at h1
    rw [hc, hsum] at h1
    exact h1
  have hlt : R.card < 2 ^ varCount (xa f) :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hf)
  exact ⟨f, R, hR, hle, hlt, fun i => nextRound_same_open hlt i⟩

/-- the step's own-k requirement (Clay 1.3, every step counted per rule 1.2) is not met as m grows: the last step is
  the never-empty task (nonempty at round 0) against the empty task of a settling read set. -/
theorem ownKFit_none_via_open {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) :
    ¬ OwnKFit envOfSat xa := by
  intro hO
  obtain ⟨k, hk⟩ := (ownKFit_iff envOfSat xa).1 hO
  obtain ⟨f, R, hR, -, -, hopen⟩ := fit_reads_proper_subset h k hk
  exact (hopen 0).2.1.ne_empty (settling_task_empty hR 0)

/-- Only hCon. Both ends found unreachable, each end derived through the
  never-empty task: each end's ∃-step requirement (`ClayStepsRuleM`) is `OwnKFit` on data where m grows (n at most
  polynomial in m), and `ownKFit_none_via_open` ends in task nonempty against task empty. -/
theorem chainO (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact ownKFit_none_via_open (exsData_growing m _ τ) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact ownKFit_none_via_open (targetData_growing (w 0)) (hT Δ w x d hd)

end NeverEmptyEnds
end PCNPStep2
