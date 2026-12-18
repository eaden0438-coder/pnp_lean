/- STATUS: STOPPED, NOT SHIPPED. Demonstrates where "no last round" comes from in the suggested dyadic model.
   Result: it comes from the rule premise `forces` (1.2 read as "every finished round forces a further round"),
   i.e. from the premise, not from Clay data; halving only bounds the total time. -/
import PCNPStep2.ClayEnv
namespace PCNPStep2

/-- A reading process of one cell with clock `U` (Clay 1.3): rounds, round i costs U / 2^(i+1) (compression). -/
structure ReadingProcess (U : ℚ) where
  round : ℕ → Prop
  start : round 0                                  -- 1.1: the handed-over object is read, 1 bit at a time
  cost : ℕ → ℚ := fun i => U / 2 ^ (i + 1)        -- compression: each round strictly cheaper
  /-- 1.2 read as: a finished round's time is itself a quantity that must be read, forcing a further round. -/
  forces : Prop
  next : forces → ∀ i, round i → round (i + 1)

/-- "no last round": one line from the premise `next` — the loop is the premise, not a consequence. -/
theorem no_last_round {U : ℚ} (P : ReadingProcess U) (h : P.forces) :
    ¬ ∃ i, P.round i ∧ ¬ P.round (i + 1) :=
  fun ⟨i, hi, hn⟩ => hn (P.next h i hi)

/-- the compressed costs stay below U for every U > 0, including k = 0 (U = 1): no timeout. -/
theorem total_below (U : ℚ) (hU : 0 < U) (n : ℕ) :
    (Finset.range n).sum (fun i => U / 2 ^ (i + 1)) < U := by
  have h : ∀ n, (Finset.range n).sum (fun i => U / 2 ^ (i + 1)) = U - U / 2 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
  rw [h]; have : 0 < U / 2 ^ n := by positivity
  linarith

/-- positive example (N2 shape): a body that does not force re-reading — one round, finishes. -/
def oneRound (U : ℚ) : ReadingProcess U where
  round i := i = 0
  start := rfl
  forces := False
  next h := h.elim

theorem oneRound_finishes (U : ℚ) : ∃ i, (oneRound U).round i ∧ ¬ (oneRound U).round (i + 1) :=
  ⟨0, rfl, by simp [oneRound]⟩

end PCNPStep2
#print axioms PCNPStep2.no_last_round
#print axioms PCNPStep2.total_below
#print axioms PCNPStep2.oneRound_finishes
