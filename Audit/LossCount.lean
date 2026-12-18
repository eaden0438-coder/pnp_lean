import Audit.AttachedSlot
/-! The loss (the target's required 1-bit computation per candidate), counted under rule 1.2; chainC for every attached A.

  Wording: the per-candidate ≥1 step counted here is the loss (overhead), defined from the target: the 1-bit
  computation the target requires for each candidate, present in every environment and not zero. It is defined from
  the target, not from listing candidates. Other environments' structure folds this loss into the compression, so few
  candidates whose required 1-bit computation remains are left (e.g. 2-SAT's task closes at round 1,
  `roundTask_changes_two`); 3-SAT has only projections and folds nothing, so the loss of all 2^m candidates remains
  (`keptCands_envOfSat`, from `envOfSat_only` and `envOfSat_points`).

  `AttachedSlot` left the attached structure's progress uncounted. Rule 1.2 counts every intermediate computation step, so
  this file counts it: in round i, every intermediate computation step of the round's operations (the environment's
  or the attached ones) is counted, on top of the round's own c i ≥ 1, at least one step per candidate whose required
  1-bit computation the round carries for the first time (`lossRoundW`, the round's loss). The charge is the least one.
  `lossRound_eq_leastSteps` proves that this number is exactly the least number of computation steps whose results
  make up the round's loss (one step carries the required 1-bit computation of one candidate), so it is what the
  rule requires, not a larger cost.

  With this count, for EVERY attached set of operations A, the fitting count at a datum with m distinct variables
  is at least 2^m (`fitCountC_ge_envOfSat`): either every round's task stays open (no last round, the count is no
  natural number), or the task is covered at some round, and then the required 1-bit computation of every candidate
  is counted, in the first step or in a round. As the number of distinct variables m grows (n at most polynomial in
  m), no k fixed once meets the rule, whatever A is (`ownKFitC_none_of_growing`), and both ends stay out of reach with
  only hCon (`chainC`). The structure that met the rule in `AttachedSlot` when its steps were not counted (all Boolean
  operations, `ownKFitW_all`) no longer does once they are counted (`charge_closes_gap`). The controls (2-SAT and the
  Schaefer classes, bounded input length) still meet the rule.
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section LossCount

variable {n : ℕ}

/-! ### one computation step of an operation carries the required 1-bit computation of one candidate -/

/-- one computation step of the round: an operation of arity r and the r candidates it acts on. -/
abbrev AppS (n : ℕ) := Σ r : ℕ, ((Fin r → Bool) → Bool) × (Fin r → Fin n → Bool)

/-- the one candidate whose required 1-bit computation this step carries. -/
def appOut (a : AppS n) : Fin n → Bool := fun j => a.2.1 (fun i => a.2.2 i j)

/-- the step uses an operation of the environment or of A, on candidates of S. -/
def AppOn (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)) (a : AppS n) : Prop :=
  (ClosedS Γ a.2.1 ∨ (⟨a.1, a.2.1⟩ : Σ r : ℕ, (Fin r → Bool) → Bool) ∈ A) ∧ ∀ i, a.2.2 i ∈ S

/-- a round's candidates are the given ones and those whose required 1-bit computation its steps carry. -/
theorem roundStepW_eq_apps (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)) :
    roundStepW Γ A S = S ∪ {t | ∃ a, AppOn Γ A S a ∧ t = appOut a} := by
  ext t; constructor
  · rintro (h | ⟨r, f, ts, hf, hts, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨r, f, ts⟩, ⟨hf, hts⟩, rfl⟩
  · rintro (h | ⟨⟨r, f, ts⟩, ⟨hf, hts⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, f, ts, hf, hts, rfl⟩

/-- any list of computation steps whose results make up a round's candidates has at least as many steps as the
  round's loss (the candidates whose required 1-bit computation the round carries for the first time). -/
theorem lossRound_le_steps (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)) (L : List (AppS n))
    (hcov : roundStepW Γ A S ⊆ S ∪ {t | ∃ a ∈ L, t = appOut a}) :
    (roundStepW Γ A S \ S).ncard ≤ L.length := by
  classical
  have hsub : roundStepW Γ A S \ S ⊆ ↑(L.map appOut).toFinset := by
    rintro t ⟨h1, h2⟩
    rcases hcov h1 with h | ⟨a, ha, rfl⟩
    · exact absurd h h2
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]; exact ⟨a, ha, rfl⟩
  calc (roundStepW Γ A S \ S).ncard ≤ (↑(L.map appOut).toFinset : Set (Fin n → Bool)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (L.map appOut).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (L.map appOut).length := List.toFinset_card_le _
    _ = L.length := by simp

/-- some list of computation steps of the environment's operations or of A, on the round's candidates, makes up the
  round's candidates with exactly as many steps as the round's loss. -/
theorem exists_steps_eq_lossRound (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)) :
    ∃ L : List (AppS n), (∀ a ∈ L, AppOn Γ A S a) ∧
      roundStepW Γ A S ⊆ S ∪ {t | ∃ a ∈ L, t = appOut a} ∧ L.length = (roundStepW Γ A S \ S).ncard := by
  classical
  have hp : ∀ t ∈ roundStepW Γ A S \ S, ∃ a, AppOn Γ A S a ∧ t = appOut a := by
    rintro t ⟨h1, h2⟩
    rw [roundStepW_eq_apps] at h1
    rcases h1 with h | h
    · exact absurd h h2
    · exact h
  let F : Finset (Fin n → Bool) := (Set.toFinite (roundStepW Γ A S \ S)).toFinset
  let g : (Fin n → Bool) → AppS n := fun t =>
    if h : t ∈ roundStepW Γ A S \ S then Classical.choose (hp t h) else ⟨0, fun _ => false, fun i => i.elim0⟩
  refine ⟨F.toList.map g, ?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_map, Finset.mem_toList] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    have ht' : t ∈ roundStepW Γ A S \ S := (Set.Finite.mem_toFinset _).1 ht
    simp only [g, dif_pos ht']
    exact (Classical.choose_spec (hp t ht')).1
  · intro t ht
    by_cases hS : t ∈ S
    · exact Or.inl hS
    · have ht' : t ∈ roundStepW Γ A S \ S := ⟨ht, hS⟩
      refine Or.inr ⟨g t, ?_, ?_⟩
      · simp only [List.mem_map, Finset.mem_toList]; exact ⟨t, (Set.Finite.mem_toFinset _).2 ht', rfl⟩
      · simp only [g, dif_pos ht']; exact (Classical.choose_spec (hp t ht')).2
  · rw [List.length_map, Finset.length_toList, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-! ### the counted rounds -/

/-- the loss of round i at datum x: the candidates whose required 1-bit computation (the target's 1-bit computation
  per candidate) round i carries for the first time, by the environment's operations or by A. -/
noncomputable def lossRoundW (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) : ℕ :=
  (roundSetW Γ A (↑R0 : Set (Fin (varCount x) → Bool)) (i + 1) \ roundSetW Γ A ↑R0 i).ncard

/-- (rule 1.2). The count of round i is the least number of computation
  steps that make up the round's loss: every such list has at least that many, and one list has exactly that many. -/
theorem lossRound_eq_leastSteps (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) :
    (∀ L : List (AppS (varCount x)),
        roundSetW Γ A ↑R0 (i + 1) ⊆ roundSetW Γ A ↑R0 i ∪ {t | ∃ a ∈ L, t = appOut a} →
        lossRoundW Γ A x R0 i ≤ L.length) ∧
      ∃ L : List (AppS (varCount x)), (∀ a ∈ L, AppOn Γ A (roundSetW Γ A ↑R0 i) a) ∧
        roundSetW Γ A ↑R0 (i + 1) ⊆ roundSetW Γ A ↑R0 i ∪ {t | ∃ a ∈ L, t = appOut a} ∧
        L.length = lossRoundW Γ A x R0 i :=
  ⟨fun L hL => lossRound_le_steps Γ A _ L hL, exists_steps_eq_lossRound Γ A _⟩

open Classical in
/-- round i, entered while every round task so far is open: its c i steps and the round's loss, one step per
  candidate whose required 1-bit computation the round carries. -/
noncomputable def roundStepsC (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool))
    (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if (∀ j ≤ i, RoundOpenW Γ A x R0 j) then c i + lossRoundW Γ A x R0 i else 0

noncomputable def fitCountC (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (c : ℕ → ℕ) :
    ℕ∞ :=
  (((varCount x + 1) * R0.card : ℕ) : ℕ∞) + ⨆ M : ℕ, ((∑ i ∈ Finset.range M, roundStepsC Γ A x R0 c i : ℕ) : ℕ∞)

/-- rule 1.3 with A attached and the loss counted (same shape as `FitRuleW`). -/
def FitRuleC (Γ : LangS) (A : OpsS) (xa kb : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ f, ∃ (R0 : Finset (Fin (varCount (xa f)) → Bool)) (c : ℕ → ℕ),
    (∀ i, 1 ≤ c i) ∧ fitCountC Γ A (xa f) R0 c ≤ (stepU xa kb f : ℕ∞)

def OwnKFitC (Γ : LangS) (A : OpsS) (xa : (ℕ → ℕ) → ℕ) : Prop := ∃ k : ℕ, FitRuleC Γ A xa (fun _ => k)

theorem iSup_sum_top {g : ℕ → ℕ} (h : ∀ i, 1 ≤ g i) :
    (⨆ M : ℕ, ((∑ i ∈ Finset.range M, g i : ℕ) : ℕ∞)) = ⊤ := by
  by_contra hne
  obtain ⟨B, hB⟩ := WithTop.ne_top_iff_exists.1 hne
  have h1 : ((∑ i ∈ Finset.range (B + 1), g i : ℕ) : ℕ∞) ≤ ⨆ M : ℕ, ((∑ i ∈ Finset.range M, g i : ℕ) : ℕ∞) :=
    le_iSup (fun M : ℕ => ((∑ i ∈ Finset.range M, g i : ℕ) : ℕ∞)) (B + 1)
  rw [← hB] at h1
  have h3 : ∑ i ∈ Finset.range (B + 1), g i ≤ B := Nat.cast_le.1 h1
  have h2 : ∑ i ∈ Finset.range (B + 1), (1 : ℕ) ≤ ∑ i ∈ Finset.range (B + 1), g i :=
    Finset.sum_le_sum fun i _ => h i
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
  omega

theorem fitCountC_of_closed {Γ : LangS} {A : OpsS} {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} {c : ℕ → ℕ}
    (h0 : ¬ RoundOpenW Γ A x R0 0) : fitCountC Γ A x R0 c = (((varCount x + 1) * R0.card : ℕ) : ℕ∞) := by
  have hs : ∀ i, roundStepsC Γ A x R0 c i = 0 := fun i => by
    unfold roundStepsC; rw [if_neg (fun hall => h0 (hall 0 (Nat.zero_le _)))]
  unfold fitCountC; simp [hs]

/-- the rounds hold at most what the first step read plus the loss of every round so far. -/
theorem ncard_roundSetW_le (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ) :
    (roundSetW Γ A (↑R0 : Set (Fin (varCount x) → Bool)) i).ncard ≤
      R0.card + ∑ j ∈ Finset.range i, lossRoundW Γ A x R0 j := by
  induction i with
  | zero => simp [roundSetW, Set.ncard_coe_finset]
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have hsub : roundSetW Γ A (↑R0 : Set (Fin (varCount x) → Bool)) (i + 1) ⊆
        (roundSetW Γ A ↑R0 (i + 1) \ roundSetW Γ A ↑R0 i) ∪ roundSetW Γ A ↑R0 i := fun t ht => by
      by_cases h : t ∈ roundSetW Γ A (↑R0 : Set (Fin (varCount x) → Bool)) i
      · exact Or.inr h
      · exact Or.inl ⟨ht, h⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_union_le (roundSetW Γ A (↑R0 : Set (Fin (varCount x) → Bool)) (i + 1) \
      roundSetW Γ A ↑R0 i) (roundSetW Γ A ↑R0 i)
    have h3 : (roundSetW Γ A (↑R0 : Set (Fin (varCount x) → Bool)) (i + 1) \ roundSetW Γ A ↑R0 i).ncard =
      lossRoundW Γ A x R0 i := rfl
    omega

/-- For EVERY attached A, in 3-SAT's environment (only
  projections, nothing folded, `keptCands_envOfSat`), the counted fitting count at datum x is at least 2^m, the loss of
  all 2^m candidates: either no round is the last one, or the required 1-bit computation of every candidate is
  counted, in the first step or in a round. -/
theorem fitCountC_ge_envOfSat (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (c : ℕ → ℕ)
    (hc : ∀ i, 1 ≤ c i) : ((2 ^ varCount x : ℕ) : ℕ∞) ≤ fitCountC envOfSat A x R0 c := by
  classical
  by_cases hall : ∀ i, RoundOpenW envOfSat A x R0 i
  · have h1 : ∀ i, 1 ≤ roundStepsC envOfSat A x R0 c i := fun i => by
      unfold roundStepsC; rw [if_pos (fun j _ => hall j)]; have := hc i; omega
    unfold fitCountC; rw [iSup_sum_top h1]; simp
  · push_neg at hall
    obtain ⟨i0, hi0, hlt⟩ : ∃ i0, ¬ RoundOpenW envOfSat A x R0 i0 ∧ ∀ j < i0, RoundOpenW envOfSat A x R0 j :=
      ⟨Nat.find hall, Nat.find_spec hall, fun j hj => not_not.1 (Nat.find_min hall hj)⟩
    have hcov : roundSetW envOfSat A (↑R0 : Set (Fin (varCount x) → Bool)) (i0) = Set.univ := by
      unfold RoundOpenW at hi0
      rw [keptCands_envOfSat, Set.not_nonempty_iff_eq_empty, Finset.coe_univ, Set.diff_eq_empty] at hi0
      exact Set.eq_univ_of_univ_subset hi0
    have hn := ncard_roundSetW_le envOfSat A x R0 (i0)
    rw [hcov, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hn
    have hs : ∑ j ∈ Finset.range (i0), lossRoundW envOfSat A x R0 j ≤
        ∑ j ∈ Finset.range (i0), roundStepsC envOfSat A x R0 c j :=
      Finset.sum_le_sum fun j hj => by
        unfold roundStepsC
        rw [if_pos (fun l hl => hlt l (lt_of_le_of_lt hl (Finset.mem_range.1 hj)))]
        omega
    have hle : ((∑ j ∈ Finset.range (i0), roundStepsC envOfSat A x R0 c j : ℕ) : ℕ∞) ≤
        ⨆ M : ℕ, ((∑ j ∈ Finset.range M, roundStepsC envOfSat A x R0 c j : ℕ) : ℕ∞) :=
      le_iSup (fun M : ℕ => ((∑ j ∈ Finset.range M, roundStepsC envOfSat A x R0 c j : ℕ) : ℕ∞)) (i0)
    have h5 : R0.card ≤ (varCount x + 1) * R0.card := Nat.le_mul_of_pos_left _ (by omega)
    have hnat : 2 ^ varCount x ≤ (varCount x + 1) * R0.card +
        ∑ j ∈ Finset.range (i0), roundStepsC envOfSat A x R0 c j := by omega
    unfold fitCountC
    calc ((2 ^ varCount x : ℕ) : ℕ∞)
        ≤ (((varCount x + 1) * R0.card : ℕ) : ℕ∞) +
            ((∑ j ∈ Finset.range (i0), roundStepsC envOfSat A x R0 c j : ℕ) : ℕ∞) := by
          rw [← Nat.cast_add]; exact Nat.cast_le.2 hnat
      _ ≤ _ := add_le_add le_rfl hle

/-- arithmetic only: as m grows (n at most polynomial in m), at every k fixed once some datum has 2^m past n^k+k. -/
theorem datum_past_two_pow_of_growing {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ) :
    ∃ f, polyBound (xa f) k < 2 ^ varCount (xa f) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨N0, hN0⟩ := exists_poly_lt_two_pow ((d + 1) * k + 2)
  obtain ⟨f, hM, hn⟩ := hd (N0 + 1)
  refine ⟨f, ?_⟩
  set m := varCount (xa f)
  set E := (d + 1) * k
  have hm2 : 2 ≤ m + 1 := by omega
  have h1 : inputLen (xa f) ^ k ≤ (m + 1) ^ E := by
    calc inputLen (xa f) ^ k ≤ ((m + 1) ^ d) ^ k := Nat.pow_le_pow_left hn k
      _ = (m + 1) ^ (d * k) := by rw [← pow_mul]
      _ ≤ (m + 1) ^ E := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  have h3 := hN0 (m + 1) (by omega)
  have e1 : (m + 1) ^ (E + 2) = (m + 1) ^ E * ((m + 1) * (m + 1)) := by ring
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [e1, e2] at h3
  have h4 : (m + 1) ^ E * 4 ≤ (m + 1) ^ E * ((m + 1) * (m + 1)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hkE : k ≤ E := Nat.le_mul_of_pos_left k (by omega)
  have h5 : k < (m + 1) ^ E := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact lt_of_lt_of_le this (le_trans (Nat.pow_le_pow_right (by norm_num) hkE) (Nat.pow_le_pow_left hm2 E))
  unfold polyBound
  omega

/-- With the loss counted, for EVERY attached A, as m grows (n at
  most polynomial in m) no k fixed once meets the rule. -/
theorem ownKFitC_none_of_growing (A : OpsS) {xa : (ℕ → ℕ) → ℕ}
    (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) :
    ¬ OwnKFitC envOfSat A xa := by
  rintro ⟨k, hR⟩
  obtain ⟨f, hf⟩ := datum_past_two_pow_of_growing h k
  obtain ⟨R0, c, hc, hle⟩ := hR f
  have h1 := Nat.cast_le.1 (le_trans (fitCountC_ge_envOfSat A (xa f) R0 c hc) hle)
  have h2 : 2 ^ varCount (xa f) ≤ polyBound (xa f) k := by simpa [stepU] using h1
  omega

/-! ### controls -/

/-- bounded input length: one k fixed once meets the rule, whatever is attached. -/
theorem ownKFitC_envOfSat_of_bounded (A : OpsS) {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N) :
    OwnKFitC envOfSat A xa := by
  obtain ⟨N, hN⟩ := h
  refine ⟨(N + 1) * 2 ^ N, fun f => ⟨Finset.univ, fun _ => 1, fun _ => le_rfl, ?_⟩⟩
  have h0 : ¬ RoundOpenW envOfSat A (xa f) Finset.univ 0 := by
    rintro ⟨t, -, hn⟩; exact hn (Finset.mem_coe.2 (Finset.mem_univ t))
  rw [fitCountC_of_closed h0]
  have hm : varCount (xa f) ≤ N := le_trans (varCount_le_inputLen _) (hN f)
  have h1 : (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ (N + 1) * 2 ^ N :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hm)
  have h2 : (varCount (xa f) + 1) * (Finset.univ : Finset (Fin (varCount (xa f)) → Bool)).card ≤
      stepU xa (fun _ => (N + 1) * 2 ^ N) f := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, stepU, polyBound]
    omega
  exact_mod_cast h2

/-- environments that keep at most m + 2 candidates (2-SAT and the Schaefer classes): the rule is met at some k,
  whatever is attached. -/
theorem ownKFitC_of_bound {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (A : OpsS) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitC Γ A xa := by
  obtain ⟨k₀, hk₀⟩ := firstSteps_fit hΓ
  refine ⟨k₀, fun f => ⟨keptCands Γ (varCount (xa f)), fun _ => 1, fun _ => le_rfl, ?_⟩⟩
  have h0 : ¬ RoundOpenW Γ A (xa f) (keptCands Γ (varCount (xa f))) 0 := by
    rintro ⟨t, ht, hn⟩; exact hn ht
  rw [fitCountC_of_closed h0]
  have := hk₀ k₀ le_rfl (xa f)
  rw [firstSteps_eq_card] at this
  exact_mod_cast this

/-- attached operations that carry one candidate over: the counted rule is the rule of `TaskLoop`. -/
theorem ownKFitC_envOfSat_of_among {A : OpsS} (hA : AmongOps A) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFitC envOfSat A xa ↔ OwnKFitL envOfSat xa := by
  have hs : ∀ x R0 c i, roundStepsC envOfSat A x R0 c i = roundStepsL envOfSat x R0 c i := fun x R0 c i => by
    have hz : lossRoundW envOfSat A x R0 i = 0 := by
      unfold lossRoundW
      rw [roundSetW_envOfSat_of_among hA, roundSetW_envOfSat_of_among hA, Set.sdiff_self, Set.ncard_empty]
    have e : roundStepsC envOfSat A x R0 c i = roundStepsW envOfSat A x R0 c i := by
      unfold roundStepsC roundStepsW; rw [hz, Nat.add_zero]
    rw [e]; exact roundStepsW_congr (fun j => roundOpenW_envOfSat_of_among hA x R0 j) i
  have hc : ∀ x R0 c, fitCountC envOfSat A x R0 c = fitCountL envOfSat x R0 c := fun x R0 c => by
    unfold fitCountC fitCountL; simp only [hs]
  unfold OwnKFitC OwnKFitL FitRuleC FitRuleL; simp only [hc]

/-! ### the two ends, for every attached structure -/

def ClayStepsRuleC (Γ : LangS) (A : OpsS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          OwnKFitC Γ A (exsData &m (Rew.bShift (w 1)) τ).1) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → OwnKFitC Γ A (targetData (w 0)).1)

def ClayDerivesRuleC (A : OpsS) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRuleC envOfSat A q.val

/-- For EVERY attached structure A, with the loss counted
  (rule 1.2), both ends stay out of reach under the rules; only hCon. No hypothesis on A. -/
theorem chainC (hCon : Entailment.Consistent 𝗣𝗔) (A : OpsS) :
    ¬ ClayDerivesRuleC A σ_SAT ∧ ¬ ClayDerivesRuleC A (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact ownKFitC_none_of_growing A (exsData_growing m _ τ) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact ownKFitC_none_of_growing A (targetData_growing (w 0)) (hT Δ w x d hd)

/-- ⊤ is derivable under the same rules, whatever is attached. -/
theorem verumC (A : OpsS) : ClayDerivesRuleC A ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this

/-- on the growing data of both ends: all Boolean operations, with their steps not counted, met the rule
  (`ownKFitW_all`); with the loss counted, they do not. -/
theorem charge_closes_gap (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ k1 : SyntacticTerm ℒₒᵣ) :
    (OwnKFitW envOfSat Set.univ (exsData &m k0 τ).1 ∧ ¬ OwnKFitC envOfSat Set.univ (exsData &m k0 τ).1) ∧
      (OwnKFitW envOfSat Set.univ (targetData k1).1 ∧ ¬ OwnKFitC envOfSat Set.univ (targetData k1).1) :=
  ⟨⟨ownKFitW_all _ _, ownKFitC_none_of_growing _ (exsData_growing m k0 τ)⟩,
    ⟨ownKFitW_all _ _, ownKFitC_none_of_growing _ (targetData_growing k1)⟩⟩

/-! ### names of the first version of this file (kept as aliases; not in the comparator) -/

noncomputable abbrev newCandsW := @lossRoundW
alias newCands_le_apps := lossRound_le_steps
alias exists_apps_eq_newCands := exists_steps_eq_lossRound
alias newCandsW_least := lossRound_eq_leastSteps

end LossCount
end PCNPStep2
