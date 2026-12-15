import Audit.DeriveShared
import Audit.NeverEmptyBridge
/-! Per-instance selections in σ_SAT's environment: what a selection that settles every instance carries, and how a
  read splits into a shared part and the target's own task.

  * `selection_is_task`: a selection that settles every instance contains, at every satisfiable instance, a solution of
    that instance; with at most one candidate per instance, the selected candidate is a solution. Selecting it is the
    target's search task itself; the environment's operations add nothing (only projections).
  * `selection_task_rounds`: for every selection settling every instance and every shared C with fewer than 2^m
    candidates, the task `compTaskI C i` is the same and nonempty at every round, and each of its candidates t lies in
    the selection at the instance `ptCons t` whose only solution is t.
  * `selection_decomp`: every instance is settled by C together with the part of the selection outside C, and that
    part lies in the task `compTaskI C 0`; it is empty at every instance exactly when C meets `SettlesAt`, that is
    C = {0,1}^m, that is `compTaskI C 0 = ∅`.
  * `deliveryStep_read_decomp`: in the delivery ∃-step, for a candidate set that is a function of the step's k value
    (fixed before ∀x), settling every instance with it alone, an empty task part for every settling selection, and
    being all of {0,1}^m are the same condition.
  Statements are about selections, the target and derivation steps only; nothing is stated about step counts or any
  machine, and neither end is asserted. -/

open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section SelectionTask

/-- In σ_SAT's environment a candidate set settles an instance exactly when, if the instance has a solution, the set
  itself contains one (the environment's operations give nothing beyond the set). -/
theorem settlesInst_envOfSat_iff {m : ℕ} (cs : List (Cons m)) (B : Finset (Fin m → Bool)) :
    SettlesInst envOfSat cs B ↔ ((∃ t, t ∈ solSet cs) → ∃ t ∈ B, t ∈ solSet cs) := by
  constructor
  · intro h hs
    obtain ⟨t, ht, hts⟩ := h hs
    exact ⟨t, Finset.mem_coe.1 ((envOfSat_supplies_nothing _ _).1 ht), hts⟩
  · intro h hs
    obtain ⟨t, ht, hts⟩ := h hs
    exact ⟨t, Clo.base (Finset.mem_coe.2 ht), hts⟩

/-- A selection S that settles every instance of σ_SAT's environment contains, at every satisfiable instance, a
  solution of that instance; when S picks at most one candidate per instance, at every satisfiable instance it picks
  exactly one candidate and that candidate is a solution. So such a selection yields a witness of the target at every
  satisfiable instance: making the selection is the target's search task. -/
theorem selection_is_task {m : ℕ} (S : List (Cons m) → Finset (Fin m → Bool))
    (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (S cs)) :
    (∀ cs, InstOf envOfSat cs → (∃ t, t ∈ solSet cs) → ∃ t ∈ S cs, t ∈ solSet cs) ∧
    ((∀ cs, (S cs).card ≤ 1) → ∀ cs, InstOf envOfSat cs → (∃ t, t ∈ solSet cs) →
      ∃ t, S cs = {t} ∧ t ∈ solSet cs) := by
  have h1 : ∀ cs, InstOf envOfSat cs → (∃ t, t ∈ solSet cs) → ∃ t ∈ S cs, t ∈ solSet cs :=
    fun cs hI hs => (settlesInst_envOfSat_iff cs (S cs)).1 (hS cs hI) hs
  refine ⟨h1, fun hc cs hI hs => ?_⟩
  obtain ⟨t, ht, hts⟩ := h1 cs hI hs
  refine ⟨t, ?_, hts⟩
  exact (Finset.card_le_one_iff_subset_singleton.1 (hc cs)).elim fun u hu =>
    (Finset.subset_singleton_iff.1 hu).elim (fun h => absurd ht (by simp [h]))
      (fun h => by rw [h] at ht ⊢; rw [Finset.mem_singleton.1 ht])

/-- For every selection S settling every instance of σ_SAT's environment and every shared candidate set C with fewer
  than 2^m candidates: the task `compTaskI C i` is the same at every round, nonempty at every round, a candidate is in
  it exactly when the environment's operations from C do not settle the instance whose only solution is that
  candidate, and each of its candidates t lies in S at that instance `ptCons t`. -/
theorem selection_task_rounds {m : ℕ} (S : List (Cons m) → Finset (Fin m → Bool))
    (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (S cs))
    (C : Finset (Fin m → Bool)) (hC : C.card < 2 ^ m) :
    (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧
    (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧
    ∀ i t, t ∈ compTaskI C i → t ∈ S (ptCons t) :=
  ⟨compTaskI_same C, compTaskI_open hC, compTaskI_iff_target C,
    fun _ t _ => readSet_point S hS t⟩

/-- For every selection S settling every instance of σ_SAT's environment and every shared candidate set C: at every
  instance, C together with the part S cs \ C of the selection outside C settles the instance, and that part lies in
  the task `compTaskI C 0`. The part is empty at every instance exactly when C meets `SettlesAt`, exactly when
  C = {0,1}^m, exactly when `compTaskI C 0 = ∅`. -/
theorem selection_decomp {m : ℕ} (S : List (Cons m) → Finset (Fin m → Bool))
    (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (S cs)) (C : Finset (Fin m → Bool)) :
    (∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (C ∪ (S cs \ C))) ∧
    (∀ cs t, t ∈ S cs \ C → t ∈ compTaskI C 0) ∧
    ((∀ cs, InstOf envOfSat cs → S cs \ C = ∅) ↔ SettlesAt envOfSat C) ∧
    (SettlesAt envOfSat C ↔ C = Finset.univ) ∧ (SettlesAt envOfSat C ↔ compTaskI C 0 = ∅) := by
  have hU : SettlesAt envOfSat C ↔ C = Finset.univ := settlesAt_envOfSat_iff C
  refine ⟨fun cs hI => ?_, fun cs t ht => ?_, ⟨fun h cs hI hs => ?_, fun h cs hI => ?_⟩, hU,
    hU.trans (compTaskI_empty_iff C 0).symm⟩
  · rw [settlesInst_envOfSat_iff]
    intro hs
    obtain ⟨t, ht, hts⟩ := (settlesInst_envOfSat_iff cs (S cs)).1 (hS cs hI) hs
    exact ⟨t, by rw [Finset.union_sdiff_self_eq_union]; exact Finset.mem_union_right _ ht, hts⟩
  · rw [compTaskI_iff_target, settlesInst_ptCons_iff]
    exact (Finset.mem_sdiff.1 ht).2
  · obtain ⟨t, ht, hts⟩ := (settlesInst_envOfSat_iff cs (S cs)).1 (hS cs hI) hs
    have hsub : S cs ⊆ C := Finset.sdiff_eq_empty_iff_subset.1 (h cs hI)
    exact ⟨t, Clo.base (Finset.mem_coe.2 (hsub ht)), hts⟩
  · rw [hU.1 h]; exact Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_univ _)

/-- In the delivery ∃-step of every cut-free PA proof of σ_SAT (PA consistent), for every candidate set G(kb f) that
  is a function of the step's k value (fixed before ∀x): settling every instance it is used at, having an empty task
  part S cs \ G(kb f) at every instance for one (equivalently every) selection S settling every instance, and being
  all of {0,1}^M are the same condition. -/
theorem deliveryStep_read_decomp (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) :
    ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧
      (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄,
        StepOf (LK.Derivation.exs d) p.derivation) ∧
      ∀ (M : ℕ) (G : ℕ → Finset (Fin M → Bool)) (S : List (Cons M) → Finset (Fin M → Bool)),
        (∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (S cs)) →
        ((∀ f (φ : CNF ℕ), varC φ = M → (exsData &m (Rew.bShift (w 1)) τ).1 f = encode (encCNF φ) →
            (SatNat ((exsData &m (Rew.bShift (w 1)) τ).1 f) ↔
              ∃ t ∈ G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f), φ.eval (extendL φ.vars.dedup t) = true)) ↔
          ∀ f, ∀ cs, InstOf envOfSat cs → S cs \ G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = ∅) ∧
        ((∀ f, ∀ cs, InstOf envOfSat cs → S cs \ G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = ∅) ↔
          ∀ f, G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = Finset.univ) := by
  obtain ⟨Δ, w, m, τ, h0, hd, hG⟩ := deliveryStep_shared_iff_settlesAt hCon p hp
  refine ⟨Δ, w, m, τ, h0, hd, fun M G S hS => ?_⟩
  have h2 : (∀ f, ∀ cs, InstOf envOfSat cs → S cs \ G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = ∅) ↔
      ∀ f, G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = Finset.univ :=
    forall_congr' fun f => ((selection_decomp S hS _).2.2.1).trans (settlesAt_envOfSat_iff _)
  exact ⟨(hG M G).trans h2.symm, h2⟩

end SelectionTask
end PCNPStep2
