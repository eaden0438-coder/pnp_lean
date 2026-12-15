import Audit.NoLastRound
import Audit.ComponentTheorems

/-! The path whose conclusion is the both-ends result (chainM / chainM_rounds / chainM_loop) also contains the fact
  that the task keeps going and never stops; make that explicit when linking the never-empty task to both ends.

  * `compTaskI_empty_iff`: a shared set C empties the task that must be completed (at any round) exactly when C is all
    of {0,1}^m; every smaller shared set leaves it running at every round (no new definition).
  * `roundCands_closes_task`: the set each round of the connected path reads (roundCands envOfSat m i, = keptCands) is
    exactly the one shared set at which the task is empty; any other shared set leaves the task nonempty at round i and
    at round i + 1 (the task keeps going).
  * `chainT`: with only hCon, the two ends of the connected path (`chainM_rounds`), together with the explicit fact that
    every round of that path reads the one set that empties the task, that every other shared set leaves the same task
    running at every round (never empty, the next round has the same task), and that ⊤ stays derivable.
  Neither end is asserted: nothing says the target is completed, nothing says the task cannot be completed.
-/

open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Encoding

namespace PCNPStep2
section NeverEmptyBridge

/-- the task that must be completed is empty at a round exactly when the shared set is all of {0,1}^m. -/
theorem compTaskI_empty_iff {m : ℕ} (C : Finset (Fin m → Bool)) (i : ℕ) :
    compTaskI C i = ∅ ↔ C = Finset.univ := by
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro t
    by_contra ht
    have hmem : t ∈ compTaskI C i := (compTaskI_iff_target C i t).2 (envOfSat_cannot_supply C t ht)
    rw [h] at hmem
    exact hmem
  · rintro rfl
    apply Set.eq_empty_of_forall_notMem
    intro t ht
    exact ((compTaskI_iff_target _ i t).1 ht) ((settlesInst_ptCons_iff t _).2 (Finset.mem_univ t))

/-- the set each round of the connected path reads is the one shared set that empties the task; every other shared set
  leaves the task nonempty at round i and at round i + 1, with the same task. -/
theorem roundCands_closes_task (m i : ℕ) :
    roundCands envOfSat m i = Finset.univ ∧
    compTaskI (roundCands envOfSat m i) i = ∅ ∧
    ∀ C : Finset (Fin m → Bool), (compTaskI C i = ∅ ↔ C = roundCands envOfSat m i) ∧
      (C ≠ roundCands envOfSat m i →
        compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty) := by
  have hr : roundCands envOfSat m i = Finset.univ := by rw [roundCands_same, keptCands_envOfSat]
  refine ⟨hr, (compTaskI_empty_iff _ i).2 hr, fun C => ⟨?_, fun hne => ?_⟩⟩
  · rw [hr]; exact compTaskI_empty_iff C i
  · have hc : C.card < 2 ^ m := by
      rw [hr] at hne
      have hlt : C ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ C, hne⟩
      have := Finset.card_lt_card hlt
      simpa [Fintype.card_fin] using this
    exact nextRound_same_open hc i

/-- Only hCon. The two ends of the connected path, with the fact that it
  contains made explicit: every round reads the one shared set that empties the task, and every other shared set
  leaves the same task running at every round (never empty; the next round has the same task); ⊤ stays derivable. -/
theorem chainT (hCon : Entailment.Consistent 𝗣𝗔) :
    (¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT)) ∧
    (∀ m i : ℕ, ∀ C : Finset (Fin m → Bool),
      (compTaskI C i = ∅ ↔ C = roundCands envOfSat m i) ∧
      (C ≠ roundCands envOfSat m i →
        compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty)) ∧
    (∀ x i : ℕ, roundCells envOfSat x i = (varCount x + 1) * 2 ^ varCount x) ∧
    ClayDerivesRuleM ⊤ :=
  ⟨chainM_rounds hCon, fun m i C => (roundCands_closes_task m i).2.2 C, roundCells_envOfSat, verumM⟩

end NeverEmptyBridge
end PCNPStep2
