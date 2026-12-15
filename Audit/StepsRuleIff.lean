import Audit.NeverEmptyEnds
import Audit.SettlingSetMinimum

/-! The iff for ClayStepsRuleM envOfSat (stepsRuleM_envOfSat_iff), and the target's required count read off what the environment cannot supply (firstSteps_cannot_supply).
  No new definition; both are theorems about existing objects.

  * `stepsRuleM_envOfSat_iff`: in 3-SAT's environment the ∃-step condition `ClayStepsRuleM` holds of a PA proof
    exactly when the proof has no delivery ∃-step (`accessForm`) and no target-negating ∃-step (`negTargetBody`). This
    only makes explicit what `ownKFit_none_via_open` says at those steps; it does not say the condition is false for
    every family of data (`bounded_family_exists`) nor in every environment (`ownKFit_of_bound`).
  * `firstSteps_cannot_supply`: the target's required count `firstSteps envOfSat x` is the cells of the least shared
    set of candidates after which the environment has nothing left that it cannot supply: a shared set B settles the
    target exactly when the task that must be completed at B is empty (`compTaskI B 0 = ∅`), a candidate t is in that
    task exactly when, at the instance whose only solution is t, the environment's operations from B do not settle
    the target (`envOfSat_cannot_supply` / `settlesInst_ptCons_iff`), and `firstSteps` is the least (m+1)·|B| over such B
    (`firstSteps_min`). It is a statement about the environment and the target. It says nothing about any machine:
    no lower bound on any machine's steps, and no claim that any machine must perform this count. Neither end.
  * `past_window`, `covered_by_some_k`, `race_no_last_move`, `race_and_rounds` (last section): the two-way race of k and n,
    a side corroboration kept as standalone theorems; `chainO` and every main-chain theorem do not use them. -/

open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Encoding

namespace PCNPStep2
section StepsRuleIff

/-- in 3-SAT's environment, `ClayStepsRuleM` holds of a PA proof exactly when the proof has neither of the two kinds
  of ∃-step it speaks about (the delivery step of σ_SAT's step formula, the target-negating step). -/
theorem stepsRuleM_envOfSat_iff {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) :
    ClayStepsRuleM envOfSat p ↔
      ((∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
          ¬ StepOf (LK.Derivation.exs d) p.derivation) ∧
       (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄), ¬ StepOf (LK.Derivation.exs d) p.derivation)) := by
  unfold ClayStepsRuleM
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun Δ w m τ h0 d hd => ownKFit_none_via_open (exsData_growing m _ τ) (h1 Δ w m τ h0 d hd),
      fun Δ w x d hd => ownKFit_none_via_open (targetData_growing (w 0)) (h2 Δ w x d hd)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun Δ w m τ h0 d hd => absurd hd (h1 Δ w m τ h0 d),
      fun Δ w x d hd => absurd hd (h2 Δ w x d)⟩

/-- the target's required count in 3-SAT's environment, read off what the environment cannot supply: (1) a shared set
  B settles the target exactly when the task that must be completed at B is empty; (2) a candidate t is in that task
  exactly when, at the instance whose only solution is t, the environment's operations from B do not settle the
  target; (3) `firstSteps` is the least (m+1)·|B| over the shared sets B at which that task is empty. -/
theorem firstSteps_cannot_supply (x : ℕ) :
    (∀ B : Finset (Fin (varCount x) → Bool), SettlesAt envOfSat B ↔ compTaskI B 0 = ∅) ∧
    (∀ (B : Finset (Fin (varCount x) → Bool)) (t : Fin (varCount x) → Bool),
      t ∈ compTaskI B 0 ↔ ¬ SettlesInst envOfSat (ptCons t) B) ∧
    firstSteps envOfSat x =
      sInf {c | ∃ B : Finset (Fin (varCount x) → Bool), compTaskI B 0 = ∅ ∧ c = (varCount x + 1) * B.card} := by
  have h1 : ∀ B : Finset (Fin (varCount x) → Bool), SettlesAt envOfSat B ↔ compTaskI B 0 = ∅ :=
    fun B => (settlesAt_envOfSat_iff B).trans (compTaskI_empty_iff B 0).symm
  refine ⟨h1, fun B t => compTaskI_iff_target B 0 t, ?_⟩
  rw [firstSteps_min]
  congr 1
  ext c
  simp only [Set.mem_setOf_eq, h1]

/-! ### the two-way race of k and n. SIDE CORROBORATION (侧面印证):
  a standalone group of theorems; `chainO` and every main-chain theorem do not use it (nothing below is imported by them).
  Every k is a legal constant and every datum x is a legal datum. For each fixed k there is a datum whose required count
  is past that k's window (as m grows, n at most polynomial in m); for each datum x some k' covers its required count;
  and no single k covers every datum. So after any k there is a datum past it, after that datum a larger k' covering it,
  and for k' again a datum past it: no last move on either side. Nothing here says which side wins or that the
  race is completed; neither end is asserted, and no machine is mentioned. -/

/-- (c) for every fixed k there is a datum whose required count is past n^k+k. (As m grows: the datum comes from
  `datum_past_window_of_growing` on data whose input length is at most polynomial in m.) -/
theorem past_window (k : ℕ) : ∃ x, polyBound x k < firstSteps envOfSat x := by
  have hg : ∃ d, ∀ M, ∃ f : ℕ → ℕ, M ≤ varCount ((fun f : ℕ → ℕ => f 0) f) ∧
      inputLen ((fun f : ℕ → ℕ => f 0) f) ≤ (varCount ((fun f : ℕ → ℕ => f 0) f) + 1) ^ d := by
    refine ⟨5, fun M => ⟨fun _ => encode (encCNF (unitCNF M)), ?_, ?_⟩⟩
    · show M ≤ varCount (encode (encCNF (unitCNF M)))
      rw [varCount_encCNF, varC_unitCNF]
    · exact unitCNF_poly M
  obtain ⟨f, hf⟩ := datum_past_window_of_growing hg k
  exact ⟨f 0, by rw [firstSteps_envOfSat]; exact hf⟩

/-- (d) for every datum x some k' has a window n^k'+k' covering the required count at x (here k' = that count itself,
  and any larger k' works too). No single k' is claimed to work for every x: see `race_no_last_move`. -/
theorem covered_by_some_k (x : ℕ) : ∃ k', firstSteps envOfSat x ≤ polyBound x k' :=
  ⟨firstSteps envOfSat x, Nat.le_add_left _ _⟩

/-- (side corroboration, not used by the main chain) the alternation, with no last move: for every k there is a datum x past k's window; for that x a larger k' covers
  its required count; and for k' again some datum is past its window. Also no single k covers every datum, and every
  datum has a k covering it. -/
theorem race_no_last_move :
    (∀ k : ℕ, ∃ x, polyBound x k < firstSteps envOfSat x ∧
      ∃ k', k < k' ∧ firstSteps envOfSat x ≤ polyBound x k' ∧ ∃ x', polyBound x' k' < firstSteps envOfSat x') ∧
    (∀ x : ℕ, ∃ k', firstSteps envOfSat x ≤ polyBound x k') ∧
    ¬ ∃ k : ℕ, ∀ x, firstSteps envOfSat x ≤ polyBound x k := by
  refine ⟨fun k => ?_, covered_by_some_k, ?_⟩
  · obtain ⟨x, hx⟩ := past_window k
    refine ⟨x, hx, k + 1 + firstSteps envOfSat x, by omega, ?_, past_window _⟩
    exact le_trans (by omega) (Nat.le_add_left _ _ : k + 1 + firstSteps envOfSat x ≤
      inputLen x ^ (k + 1 + firstSteps envOfSat x) + (k + 1 + firstSteps envOfSat x))
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := past_window k
    exact absurd (hk x) (not_le.2 hx)

/-- (side corroboration, not used by the main chain) the k-indexed alternation and the round-indexed "no last round" hold together: the first conjunct is
  `race_no_last_move` (after every k a datum past it, then a larger k' covering that datum, then a datum past k'), the second
  is `nextRound_same_open` (for every shared C with fewer than 2^m candidates, from every round i the next round has
  the same task and the task is nonempty at both). -/
theorem race_and_rounds :
    (∀ k : ℕ, ∃ x, polyBound x k < firstSteps envOfSat x ∧
      ∃ k', k < k' ∧ firstSteps envOfSat x ≤ polyBound x k' ∧ ∃ x', polyBound x' k' < firstSteps envOfSat x') ∧
    (∀ (m : ℕ) (C : Finset (Fin m → Bool)), C.card < 2 ^ m → ∀ i : ℕ,
      compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty) :=
  ⟨race_no_last_move.1, fun _ _ hc i => nextRound_same_open hc i⟩

/-! ### the same race, stated only with officially matched objects (no artificial definition)
  Side corroboration; the main chain (`chainO` and every main-chain theorem) does not use it. Here the
  count is not `firstSteps` (and `SettlesAt`, `taskCells`, `keptCands` do not occur): for a cslib CNF φ it is
  (m+1)·2^m, with m = `varC φ` the number of distinct variables of φ (`varCount_encCNF`), 2^m the candidates of the
  target's ∃ over {0,1}^m, and m+1 the cells of one candidate in cslib's own encodings (`candTotalCells_official`,
  and `count_official` below: the sum over all candidates of `candTotalCells`). The window is rule 1.3's |x|^k+k at
  the Cook input of φ, i.e. (encCNF φ).length ^ k + k (`polyBound_encCNF`). No new definition. No machine. Neither end. -/

/-- the cells of writing every candidate of {0,1}^m with its 1-bit verdict, each in cslib's own encoding (the sum of
  `candTotalCells`, which `candTotalCells_official` identifies with cslib's code lengths), is (m+1)·2^m, m the number of
  distinct variables of the cslib CNF φ. -/
theorem count_official (φ : CNF ℕ) :
    ∑ t : Fin (varCount (encode (encCNF φ))) → Bool, candTotalCells (encode (encCNF φ)) t =
      (varC φ + 1) * 2 ^ varC φ := by
  simp [candTotalCells_eq, varCount_encCNF, mul_comm]

/-- (c) for every fixed k some cslib CNF φ has (m+1)·2^m past |w|^k+k, as m grows (n at most polynomial in m). -/
theorem window_exceeded (k : ℕ) :
    ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < (varC φ + 1) * 2 ^ varC φ := by
  have hg : ∃ d, ∀ M, ∃ f : ℕ → ℕ,
      M ≤ varCount ((fun f : ℕ → ℕ => encode (encCNF (unitCNF (f 0)))) f) ∧
      inputLen ((fun f : ℕ → ℕ => encode (encCNF (unitCNF (f 0)))) f) ≤
        (varCount ((fun f : ℕ → ℕ => encode (encCNF (unitCNF (f 0)))) f) + 1) ^ d := by
    refine ⟨5, fun M => ⟨fun _ => M, ?_, ?_⟩⟩
    · show M ≤ varCount (encode (encCNF (unitCNF M)))
      rw [varCount_encCNF, varC_unitCNF]
    · exact unitCNF_poly M
  obtain ⟨f, hf⟩ := datum_past_window_of_growing hg k
  refine ⟨unitCNF (f 0), ?_⟩
  have h1 : polyBound (encode (encCNF (unitCNF (f 0)))) k = (encCNF (unitCNF (f 0))).length ^ k + k :=
    polyBound_encCNF _ _
  have h2 : varCount (encode (encCNF (unitCNF (f 0)))) = varC (unitCNF (f 0)) := varCount_encCNF _
  have hf' : polyBound (encode (encCNF (unitCNF (f 0)))) k <
      (varCount (encode (encCNF (unitCNF (f 0)))) + 1) * 2 ^ varCount (encode (encCNF (unitCNF (f 0)))) := hf
  rw [h1, h2] at hf'
  exact hf'

/-- (d) for every cslib CNF φ some k' has a window |w|^k'+k' covering (m+1)·2^m (here k' = (m+1)·2^m itself, any
  larger k' too). -/
theorem window_covers (φ : CNF ℕ) : ∃ k' : ℕ, (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k' :=
  ⟨_, Nat.le_add_left _ _⟩

/-- the alternation with no last move, only officially matched objects: after every k a CNF φ whose count is past k's
  window; for that φ a larger k' covering its count; for k' again a CNF past its window. Also every φ has a covering
  k', and no single k covers every φ. -/
theorem race_official :
    (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < (varC φ + 1) * 2 ^ varC φ ∧
      ∃ k' : ℕ, k < k' ∧ (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k' ∧
        ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < (varC φ' + 1) * 2 ^ varC φ') ∧
    (∀ φ : CNF ℕ, ∃ k' : ℕ, (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k') ∧
    ¬ ∃ k : ℕ, ∀ φ : CNF ℕ, (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k + k := by
  refine ⟨fun k => ?_, window_covers, ?_⟩
  · obtain ⟨φ, hφ⟩ := window_exceeded k
    refine ⟨φ, hφ, k + 1 + (varC φ + 1) * 2 ^ varC φ, by omega, ?_, window_exceeded _⟩
    exact le_trans (by omega) (Nat.le_add_left _ _ : k + 1 + (varC φ + 1) * 2 ^ varC φ ≤
      (encCNF φ).length ^ (k + 1 + (varC φ + 1) * 2 ^ varC φ) + (k + 1 + (varC φ + 1) * 2 ^ varC φ))
  · rintro ⟨k, hk⟩
    obtain ⟨φ, hφ⟩ := window_exceeded k
    exact absurd (hk φ) (not_le.2 hφ)

/-- the k-indexed alternation (officially matched objects only) together with the round-indexed "no last round". -/
theorem race_official_and_rounds :
    (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < (varC φ + 1) * 2 ^ varC φ ∧
      ∃ k' : ℕ, k < k' ∧ (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k' ∧
        ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < (varC φ' + 1) * 2 ^ varC φ') ∧
    (∀ (m : ℕ) (C : Finset (Fin m → Bool)), C.card < 2 ^ m → ∀ i : ℕ,
      compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty) :=
  ⟨race_official.1, fun _ _ hc i => nextRound_same_open hc i⟩

end StepsRuleIff
end PCNPStep2
