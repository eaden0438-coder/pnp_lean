import Audit.ReadSetTheorem

/-! In the current classical Clay version:

  (1) no last round, as theorems: for every shared C with fewer than 2^m candidates and every round i, round i + 1
  has the same required task, and it is open (`nextRound_same_open`, `rounds_unbounded`).
  (2) never ends, every step correct at each instance, the shared task never empties (idea in
  this version), with existing official objects only: at every round the forced
  read set of any correct 1-bit decider settles every instance and gives back the official 1-bit answer exactly
  (each step is correct per instance), while the shared required task stays the same and open at that
  round and the next; ⊤ stays derivable (`approach_never_ends`). No limits, reals or extra axioms.
  (3) where it stops: the correspondence "a completion of the target ⇒ some round at which the required task is
  empty" is provably equivalent to `∀ e k, ¬ FitsWith SatNat e k`, i.e. to ℕ ⊭ σ_SAT (`roundEmpty_correspondence_iff`,
  `roundEmpty_correspondence_iff_target`). So proving it from the rules would itself assert the ∼σ_SAT end; it is
  not proved here. Neither end is asserted. -/

open Encodable
open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Encoding

namespace PCNPStep2
section NoLastRound

/-- (1) no last round: from every round i the next round i+1 has the same required task, and it is open. -/
theorem nextRound_same_open {m : ℕ} {C : Finset (Fin m → Bool)} (hc : C.card < 2 ^ m) (i : ℕ) :
    compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty := by
  refine ⟨?_, compTaskI_open hc i, compTaskI_open hc (i + 1)⟩
  rw [compTaskI_same C (i + 1), compTaskI_same C i]

/-- (1) the rounds never end: beyond every round N there is a later round with the same open task. -/
theorem rounds_unbounded {m : ℕ} {C : Finset (Fin m → Bool)} (hc : C.card < 2 ^ m) (N : ℕ) :
    ∃ i, N < i ∧ compTaskI C i = compTaskI C N ∧ (compTaskI C i).Nonempty :=
  ⟨N + 1, Nat.lt_succ_self N, (nextRound_same_open hc N).1, (nextRound_same_open hc N).2.2⟩

/-- (1) no round at which the required task is empty. -/
theorem no_round_empty {m : ℕ} {C : Finset (Fin m → Bool)} (hc : C.card < 2 ^ m) (i : ℕ) :
    compTaskI C i ≠ ∅ :=
  (compTaskI_open hc i).ne_empty

/-- (2) never ends; every step correct at each instance; the shared task never empties (this statement says nothing about P or about reaching or approaching an end). For any correct
  1-bit decider D and every round i: the forced read set settles every instance of every environment, is {t} at
  ptCons t, and gives back the official 1-bit answer exactly (each step is correct at each instance);
  for every shared C with fewer than 2^m candidates the required task at round i is the target's own task, equal
  to the task at round i + 1, and open at both; and ⊤ stays derivable. Neither end.
-/
theorem approach_never_ends {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (hm : 1 ≤ m) :
    (∀ (Γ : LangS) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK D cs)) ∧
    (∀ t : Fin m → Bool, deciderSelK D (ptCons t) = {t}) ∧
    (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true) ∧
    (∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → ∀ i : ℕ,
      compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty ∧
      (∀ t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧
      (∀ t, t ∈ compTaskI C i → t ∈ deciderSelK D (ptCons t))) ∧
    ClayDerivesRuleH ⊤ := by
  have h := chainR hD hm
  refine ⟨h.1, h.2.1, h.2.2.1, fun C hc i => ?_, verumR⟩
  obtain ⟨hsame, hopen, hiff, hin⟩ := h.2.2.2.2 C hc
  exact ⟨(nextRound_same_open hc i).1, hopen i, hopen (i + 1), hiff i, hin i⟩

/-- (3) where the step stops: "every machine meeting the official requirement corresponds to some round at
  which a shared required task is empty" holds exactly when no machine meets it. -/
theorem roundEmpty_correspondence_iff :
    (∀ e k : ℕ, FitsWith SatNat e k →
        ∃ (m : ℕ) (C : Finset (Fin m → Bool)) (i : ℕ), C.card < 2 ^ m ∧ compTaskI C i = ∅) ↔
      ∀ e k : ℕ, ¬ FitsWith SatNat e k := by
  constructor
  · intro h e k hf
    obtain ⟨m, C, i, hc, he⟩ := h e k hf
    exact no_round_empty hc i he
  · intro h e k hf
    exact absurd hf (h e k)

/-- (3) the same correspondence, read with the official target: it holds exactly when ℕ ⊭ σ_SAT. So proving it
  would assert the ∼σ_SAT end; it is not proved here. -/
theorem roundEmpty_correspondence_iff_target :
    (∀ e k : ℕ, FitsWith SatNat e k →
        ∃ (m : ℕ) (C : Finset (Fin m → Bool)) (i : ℕ), C.card < 2 ^ m ∧ compTaskI C i = ∅) ↔
      ¬ (ℕ↓[ℒₒᵣ] ⊧ σ_SAT) := by
  rw [roundEmpty_correspondence_iff, requirement_is_target]
  constructor
  · rintro h ⟨e, k, hf⟩; exact h e k hf
  · intro h e k hf; exact h ⟨e, k, hf⟩

theorem verumS : ClayDerivesRuleH ⊤ := verumR

end NoLastRound
end PCNPStep2
