import Audit.SettlesPerInstance
/-! Wording: the part not supplied by the environment need
  not be read as the second compression; it is simply the task that must be completed, which `compTaskI_iff_target` proves is the target's own task. We only find the loop
  and never say it cannot fold.

  For any rule (any shortcut; nothing is assumed about how it works) that assigns a read set to each 3-SAT instance
  over m and settles the target at every instance:
  * `readSet_point`: at the instance whose only solution is t (`ptCons t`), the read set contains t;
  * `secondCompression_necessary_envOfSat`: if somewhere it reads fewer than 2^m candidates, its read set depends on
    the instance, and for every set C shared by all instances with fewer than 2^m candidates there is a t ∉ C at which
    3-SAT's own operations, from C, do not settle the target while the rule's read set contains t. What the rule
    supplies there is not supplied by the environment: it is part of the task that must be completed;
  * `control_twoLangS`: in 2-SAT's environment (m ≥ 3) one shared set of at most m+2 < 2^m candidates settles every
    instance with the environment's operations; no instance-dependent part is needed;
  * the task that must be completed (`compTaskI`) at round i is the same at every round, open at every round when C misses a
    candidate (no last round), and is exactly the target's own task at the point instances (`compTaskI_iff_target`);
  * `chainI`: necessity ⇒ loop. Neither end is asserted: nothing here says whether the task that must be completed is met within n^k+k.
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section RequiredTask

/-- at the instance whose only solution is t, a read set settles the target (with 3-SAT's operations) exactly when it
  contains t. -/
theorem settlesInst_ptCons_iff {m : ℕ} (t : Fin m → Bool) (B : Finset (Fin m → Bool)) :
    SettlesInst envOfSat (ptCons t) B ↔ t ∈ B := by
  constructor
  · intro h
    obtain ⟨u, hu, hus⟩ := h ⟨t, (mem_solSet_ptCons t t).2 rfl⟩
    rw [(mem_solSet_ptCons t u).1 hus] at hu
    exact Finset.mem_coe.1 ((envOfSat_supplies_nothing _ _).1 hu)
  · intro h _
    exact ⟨t, Clo.base (Finset.mem_coe.2 h), (mem_solSet_ptCons t t).2 rfl⟩

/-- any rule settling the target at every 3-SAT instance: at the instance whose only solution is t, its read set
  contains t. -/
theorem readSet_point {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool))
    (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs)) (t : Fin m → Bool) : t ∈ sel (ptCons t) :=
  (settlesInst_ptCons_iff t _).1 (hS _ (ptCons_inst t))

/-- from a set C shared by all instances, 3-SAT's own operations settle the target at every point instance only if C
  is all of {0,1}^m: the environment cannot supply a missing candidate at any instance. -/
theorem envOfSat_cannot_supply {m : ℕ} (C : Finset (Fin m → Bool)) (t : Fin m → Bool) (ht : t ∉ C) :
    ¬ SettlesInst envOfSat (ptCons t) C :=
  fun h => ht ((settlesInst_ptCons_iff t C).1 h)

/-- the reading (necessity of the compensation): for any rule settling every 3-SAT instance over m that somewhere
  reads fewer than 2^m candidates, (a) its read set depends on the instance; (b) for every shared C with fewer than
  2^m candidates there is a t ∉ C at which the environment's operations from C do not settle the target and the
  rule's read set does, containing t. Nothing is assumed about how the rule works. -/
theorem secondCompression_necessary_envOfSat {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool))
    (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs))
    (hsmall : ∃ cs0, InstOf envOfSat cs0 ∧ (sel cs0).card < 2 ^ m) :
    (∃ cs cs', InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ sel cs ≠ sel cs') ∧
      ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m →
        ∃ t, t ∉ C ∧ ¬ SettlesInst envOfSat (ptCons t) C ∧ SettlesInst envOfSat (ptCons t) (sel (ptCons t)) ∧
          t ∈ sel (ptCons t) := by
  -- constructive: C.card < 2^m = |univ| ⇒ univ \ C is nonempty (Mathlib card), so some t ∉ C is exhibited
  have hC : ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → ∃ t, t ∉ C := fun C hc => by
    have hU : C.card < (Finset.univ : Finset (Fin m → Bool)).card := by simpa [Fintype.card_fin] using hc
    obtain ⟨t, ht⟩ := Finset.sdiff_nonempty_of_card_lt_card hU
    exact ⟨t, (Finset.mem_sdiff.mp ht).2⟩
  refine ⟨?_, fun C hc => ?_⟩
  · obtain ⟨cs0, hI0, hc0⟩ := hsmall
    obtain ⟨t, ht⟩ := hC _ hc0
    exact ⟨cs0, ptCons t, hI0, ptCons_inst t, fun he => ht (he ▸ readSet_point sel hS t)⟩
  · obtain ⟨t, ht⟩ := hC C hc
    exact ⟨t, ht, envOfSat_cannot_supply C t ht, hS _ (ptCons_inst t), readSet_point sel hS t⟩

theorem lt_two_pow_of_three {m : ℕ} (hm : 3 ≤ m) : m + 2 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> simp_all
    · have := ih h; rw [pow_succ]; omega

/-- control: in 2-SAT's environment (m ≥ 3) one shared set of at most m+2 < 2^m candidates settles every instance with
  the environment's operations; no instance-dependent part is needed. -/
theorem control_twoLangS {m : ℕ} (hm : 3 ≤ m) :
    ∃ C : Finset (Fin m → Bool), C.card ≤ m + 2 ∧ C.card < 2 ^ m ∧
      ∀ cs, InstOf twoLangS cs → SettlesInst twoLangS cs C := by
  obtain ⟨C, hc, hS⟩ := oblivious_twoLangS m
  exact ⟨C, hc, lt_of_le_of_lt hc (lt_two_pow_of_three hm), hS⟩

/-! ### the task that must be completed, and the loop -/

/-- the task that must be completed, at round i, for a shared set C: the candidates the environment's operations have not given
  from C by round i. -/
noncomputable def compTaskI {m : ℕ} (C : Finset (Fin m → Bool)) (i : ℕ) : Set (Fin m → Bool) :=
  Set.univ \ roundSet envOfSat (↑C : Set (Fin m → Bool)) i

/-- the same task at every round. -/
theorem compTaskI_same {m : ℕ} (C : Finset (Fin m → Bool)) (i : ℕ) : compTaskI C i = compTaskI C 0 := by
  unfold compTaskI; rw [roundSet_of_among envOfSat_imageAmong, roundSet_of_among envOfSat_imageAmong]

/-- the task that must be completed is the target's own task: t is in it (at any round) exactly when, at the instance whose
  only solution is t, the environment's operations from C do not settle the target. -/
theorem compTaskI_iff_target {m : ℕ} (C : Finset (Fin m → Bool)) (i : ℕ) (t : Fin m → Bool) :
    t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C := by
  rw [settlesInst_ptCons_iff]
  unfold compTaskI; rw [roundSet_of_among envOfSat_imageAmong]; simp

/-- no last round: if C misses a candidate, the task that must be completed is open at every round. -/
theorem compTaskI_open {m : ℕ} {C : Finset (Fin m → Bool)} (hc : C.card < 2 ^ m) (i : ℕ) :
    (compTaskI C i).Nonempty := by
  have : ∃ t, t ∉ C := by
    have hU : C.card < (Finset.univ : Finset (Fin m → Bool)).card := by simpa [Fintype.card_fin] using hc
    obtain ⟨t, ht⟩ := Finset.sdiff_nonempty_of_card_lt_card hU
    exact ⟨t, (Finset.mem_sdiff.mp ht).2⟩
  obtain ⟨t, ht⟩ := this
  exact ⟨t, (compTaskI_iff_target C i t).2 (envOfSat_cannot_supply C t ht)⟩

/-- wording: the task that must be completed. Necessity ⇒ loop: for any rule
  settling every 3-SAT instance over m that somewhere reads fewer than 2^m candidates, its read set depends on the
  instance, and for every shared set C with fewer than 2^m candidates the task that must be completed is the target's own task,
  the same at every round and open at every round. Neither end is asserted. -/
theorem chainI {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool))
    (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs))
    (hsmall : ∃ cs0, InstOf envOfSat cs0 ∧ (sel cs0).card < 2 ^ m) :
    (∃ cs cs', InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ sel cs ≠ sel cs') ∧
      ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m →
        (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧
          (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧
          ∀ i t, t ∈ compTaskI C i → t ∈ sel (ptCons t) :=
  ⟨(secondCompression_necessary_envOfSat sel hS hsmall).1, fun C hc =>
    ⟨compTaskI_same C, compTaskI_open hc, compTaskI_iff_target C, fun _ t _ => readSet_point sel hS t⟩⟩

/-- the rule with the target-named task still derives ⊤ (LossTheorem's `verumH`, unchanged). -/
theorem verumI : ClayDerivesRuleH ⊤ := verumH

/-- alias (wording: the task that must be completed), the same theorem as
  `secondCompression_necessary_envOfSat`; the old name is kept. -/
theorem requiredTask_necessary_envOfSat {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool))
    (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs))
    (hsmall : ∃ cs0, InstOf envOfSat cs0 ∧ (sel cs0).card < 2 ^ m) :
    (∃ cs cs', InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ sel cs ≠ sel cs') ∧
      ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m →
        ∃ t, t ∉ C ∧ ¬ SettlesInst envOfSat (ptCons t) C ∧ SettlesInst envOfSat (ptCons t) (sel (ptCons t)) ∧
          t ∈ sel (ptCons t) :=
  secondCompression_necessary_envOfSat sel hS hsmall

/-- alias for `compTaskI` (wording: the task that must be completed). -/
noncomputable abbrev requiredTaskI := @compTaskI

end RequiredTask
end PCNPStep2
