import Audit.FoldsBackFromTarget
/-! the composite chain of on the ONE rule set of the main line (Audit/RulesM:
  remaining candidates `keptCands` (what the environment's operations leave), rule-1.1 cells (m + 1 per candidate), per-datum `FitRuleM`). This file keeps NAE, the six
  classes, 2-SAT, the ClayPVersusNP form, the chain, and (marked) one auxiliary inference about m against n.
  Not in the default build. -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section CompositeChain

/-! ### auxiliary: m against n -/

/-- the m-range unbounded ⇒ the n-range unbounded (any family of data). -/
theorem m_unbounded_n_unbounded {D : ℕ → Prop} (h : ∀ N, ∃ x, D x ∧ N ≤ varCount x) :
    ∀ N, ∃ x, D x ∧ N ≤ inputLen x := fun N =>
  let ⟨x, hx, hN⟩ := h N; ⟨x, hx, le_trans hN (varCount_le_inputLen x)⟩

/-- repeated clauses make n grow while m stays: m = 1 at every N. -/
theorem repeat_clause_n_grows (N : ℕ) :
    varC (List.replicate N [((0, true) : Literal ℕ)]) ≤ 1 ∧
      N ≤ (encCNF (List.replicate N [((0, true) : Literal ℕ)])).length := by
  constructor
  · unfold varC CNF.vars
    have : (List.map Prod.fst (List.replicate N [((0, true) : Literal ℕ)]).flatten) ⊆ [0] := by
      intro v hv; simp at hv; simp [hv.2]
    have h2 : (List.map Prod.fst (List.replicate N [((0, true) : Literal ℕ)]).flatten).dedup ⊆ [0] :=
      fun v hv => this (List.mem_dedup.1 hv)
    simpa using (List.nodup_dedup _).length_le_of_subset h2
  · exact le_trans (by simp) (Cslib.Encoding.length_le_length_encList _ _)

/-- one variable with a long name makes n grow while m = 1 (no clause or variable is repeated): so "n unbounded
  ⇒ m unbounded" needs more than no repetition; it needs the variables to be named 0, …, m−1. -/
theorem long_name_n_grows (N : ℕ) :
    varC [[((2 ^ N, true) : Literal ℕ)]] = 1 ∧ N ≤ (encCNF [[((2 ^ N, true) : Literal ℕ)]]).length := by
  constructor
  · simp [varC, CNF.vars]
  · simp only [encCNF, Cslib.Encoding.length_encList, Turing.MultiTapeTM.length_encPair]
    simp [Encoding.encNat, Nat.size_eq_bits_len, Nat.size_pow]
    omega

/-- no repetition: no clause repeats and no literal repeats inside a clause. -/
def NoRepeat (φ : CNF ℕ) : Prop := φ.Nodup ∧ ∀ c ∈ φ, c.Nodup

/-- the variables are named 0, …, m−1. -/
def CanonNames (φ : CNF ℕ) : Prop := ∀ v ∈ φ.vars, v < varC φ

theorem finite_lists_in {α : Type*} {S : Set α} (hS : S.Finite) (K : ℕ) :
    {l : List α | l.length ≤ K ∧ ∀ x ∈ l, x ∈ S}.Finite := by
  have : Finite S := hS.to_subtype
  refine ((List.finite_length_le S K).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hS'⟩
  refine ⟨l.pmap Subtype.mk hS', by simpa using hl, ?_⟩
  simp [List.map_pmap]

theorem finite_nodup_in {α : Type*} {S : Set α} (hS : S.Finite) :
    {l : List α | l.Nodup ∧ ∀ x ∈ l, x ∈ S}.Finite := by
  classical
  refine (finite_lists_in hS hS.toFinset.card).subset ?_
  rintro l ⟨hn, hl⟩
  refine ⟨?_, hl⟩
  rw [← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_card fun x hx => by simpa using hl x (List.mem_toFinset.1 hx)

/-- for each M the formulas without repetition, named 0, …, m−1 with m ≤ M, are finitely many. -/
theorem finite_canon (M : ℕ) : {φ : CNF ℕ | NoRepeat φ ∧ ∀ v ∈ φ.vars, v < M}.Finite := by
  have hL : {l : Literal ℕ | l.1 < M}.Finite :=
    ((Set.finite_Iio M).prod Set.finite_univ).subset fun l hl => ⟨hl, trivial⟩
  have hC := finite_nodup_in hL
  refine (finite_nodup_in hC).subset ?_
  rintro φ ⟨⟨hn, hc⟩, hv⟩
  refine ⟨hn, fun c hcφ => ⟨hc c hcφ, fun l hl => hv l.1 ?_⟩⟩
  simp only [CNF.vars, List.mem_map, List.mem_flatten]
  exact ⟨l, ⟨c, hcφ, hl⟩, rfl⟩

/-- AUXILIARY, author's corollary: on formulas
  without repetition named 0, …, m−1, the n-range is unbounded exactly when the m-range is unbounded. -/
theorem n_unbounded_iff_m_unbounded {P : CNF ℕ → Prop} (hP : ∀ φ, P φ → NoRepeat φ ∧ CanonNames φ) :
    (∀ N, ∃ φ, P φ ∧ N ≤ (encCNF φ).length) ↔ (∀ N, ∃ φ, P φ ∧ N ≤ varC φ) := by
  constructor
  · intro h N
    by_contra hne
    push_neg at hne
    obtain ⟨B, hB⟩ := ((finite_canon N).image fun φ => (encCNF φ).length).bddAbove
    obtain ⟨φ, hφ, hlen⟩ := h (B + 1)
    have hmem : (encCNF φ).length ∈ (fun φ => (encCNF φ).length) '' {φ : CNF ℕ | NoRepeat φ ∧ ∀ v ∈ φ.vars, v < N} :=
      ⟨φ, ⟨(hP φ hφ).1, fun v hv => lt_trans ((hP φ hφ).2 v hv) (hne φ hφ)⟩, rfl⟩
    have := hB hmem; omega
  · intro h N
    obtain ⟨φ, hφ, hN⟩ := h N
    exact ⟨φ, hφ, le_trans hN (varC_le_length φ)⟩


/-- NAE: an operation of its environment returns one given candidate or its complement (a symmetry of the
  solutions, pairing a solution with its complement); it merges nothing. -/
theorem nae_image_symm {r : ℕ} (f : (Fin r → Bool) → Bool) (hf : ClosedS naeLangS f) :
    ∃ i : Fin r, (∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i) ∨
      (∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = fun j => !(s i j)) := by
  obtain ⟨i, h | h⟩ := (nae_pol_direct f).1 hf
  · exact ⟨i, Or.inl fun M s => by subst h; rfl⟩
  · exact ⟨i, Or.inr fun M s => by subst h; rfl⟩

/-- point 4, both levels at once: the complement pairing is a symmetry, not a merge; NAE's environment merges no
  candidates, and (the same fact on the reading level) does not fold back. -/
theorem nae_two_levels : ¬ SpaceMerges naeLangS ∧ ¬ FoldsBack naeLangS := by
  refine ⟨?_, nae_not_foldsBack⟩
  rintro ⟨r, f, hf, hm⟩
  obtain ⟨i, h | h⟩ := nae_image_symm f hf
  · exact hm ⟨i, id, by decide, h⟩
  · exact hm ⟨i, (! ·), by decide, h⟩

/-- NAE: what the operations give from B is in B or the complement of something in B. -/
theorem clo_nae {m : ℕ} {B : Set (Fin m → Bool)} {t : Fin m → Bool} (h : Clo naeLangS B t) :
    t ∈ B ∨ (fun j => !t j) ∈ B := by
  induction h with
  | base ht => exact Or.inl ht
  | @op r f s hf _ ih =>
    obtain ⟨i, h | h⟩ := nae_image_symm f hf
    · rw [h m s]; exact ih i
    · rw [h m s]
      rcases ih i with h1 | h1
      · right; simpa using h1
      · left; exact h1

/-- NAE: x_a ≠ x_b is NAE(x_a, x_b, x_b). For t with t a ≠ t b, the instance "x_j ≠ x_b where t_j = t_a, x_a ≠ x_j
  elsewhere" has exactly t and its complement as solutions. -/
def naePairInst {m : ℕ} (t : Fin m → Bool) (a b : Fin m) : List (Cons m) :=
  (List.finRange m).map fun j => ⟨3, naeRel, if t j = t a then ![j, b, b] else ![a, j, j]⟩

theorem naePair_inst {m : ℕ} (t : Fin m → Bool) (a b : Fin m) : InstOf naeLangS (naePairInst t a b) := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  rfl

theorem naePair_sol {m : ℕ} (t : Fin m → Bool) (a b : Fin m) (hab : t a ≠ t b) :
    t ∈ solSet (naePairInst t a b) ∧
      ∀ u ∈ solSet (naePairInst t a b), u = t ∨ u = fun j => !t j := by
  have key : ∀ (u : Fin m → Bool) (j : Fin m), (naeRel fun k => u ((if t j = t a then ![j, b, b] else ![a, j, j]) k)) =
      if t j = t a then !(u j == u b) else !(u a == u j) := by
    intro u j; split_ifs <;> simp [naeRel]
  have mem : ∀ u, u ∈ solSet (naePairInst t a b) ↔
      ∀ j, (if t j = t a then !(u j == u b) else !(u a == u j)) = true := by
    intro u
    constructor
    · intro hu j; rw [← key]; exact hu _ (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩)
    · intro hu c hc
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
      show (naeRel fun k => u ((if t j = t a then ![j, b, b] else ![a, j, j]) k)) = true
      rw [key]; exact hu j
  refine ⟨(mem t).2 fun j => ?_, fun u hu => ?_⟩
  · split_ifs with hj
    · rw [hj]; cases h1 : t a <;> cases h2 : t b <;> simp_all
    · cases h1 : t a <;> cases h2 : t j <;> simp_all
  · have hu' := (mem u).1 hu
    have hb := hu' b
    rw [if_neg (Ne.symm hab)] at hb
    have pt : ∀ j, (u j == t j) = (u a == t a) := by
      intro j
      have hj := hu' j
      by_cases hja : t j = t a
      · rw [if_pos hja] at hj
        rw [hja]
        cases h1 : t a <;> cases h2 : t b <;> cases h3 : u a <;> cases h4 : u b <;> cases h5 : u j <;> simp_all
      · rw [if_neg hja] at hj
        cases h1 : t a <;> cases h2 : t j <;> cases h3 : u a <;> cases h5 : u j <;> simp_all
    by_cases hua : u a = t a
    · left; funext j; have := pt j; rw [hua] at this; simpa using this
    · right; funext j; have := pt j
      cases h1 : u a <;> cases h2 : t a <;> cases h3 : u j <;> cases h4 : t j <;> simp_all

/-- NAE: every candidate other than the two constants, or its complement, must remain; so 2^m ≤ 2·|kept| + 2. -/
theorem nae_expKept : ExpKept naeLangS := by
  intro m
  rw [settleCard_eq]
  classical
  set K := keptCands naeLangS m
  have hs := (minCover_spec naeLangS (Finset.univ : Finset (Fin m → Bool))).1
  set N := Finset.univ.filter fun t : Fin m → Bool => t ≠ (fun _ => false) ∧ t ≠ (fun _ => true)
  have hN : N ⊆ K ∪ K.image fun t j => !t j := by
    intro t ht
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.1 ht).2
    obtain ⟨a, ha⟩ : ∃ a, t a = true := by
      by_contra hc; push_neg at hc; exact h0 (funext fun j => by simpa using hc j)
    obtain ⟨b, hb⟩ : ∃ b, t b = false := by
      by_contra hc; push_neg at hc; exact h1 (funext fun j => by simpa using hc j)
    have hab : t a ≠ t b := by rw [ha, hb]; decide
    obtain ⟨hts, hall⟩ := naePair_sol t a b hab
    obtain ⟨u, hu, hus⟩ := hs.2 _ (naePair_inst t a b) ⟨t, Clo.base (by simp), hts⟩
    have hu' : u ∈ (↑K : Set _) ∨ (fun j => !u j) ∈ (↑K : Set _) := clo_nae hu
    rcases hall u hus with rfl | rfl
    · rcases hu' with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, by funext j; simp⟩)
    · rcases hu' with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, by funext j; simp⟩)
      · exact Finset.mem_union_left _ (by simpa using h)
  have hU : (Finset.univ : Finset (Fin m → Bool)) ⊆ insert (fun _ => false) (insert (fun _ => true) N) := by
    intro t _
    by_cases h0 : t = fun _ => false
    · rw [h0]; exact Finset.mem_insert_self _ _
    by_cases h1 : t = fun _ => true
    · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, h1⟩))
  have c1 := Finset.card_le_card hU
  have c2 := Finset.card_le_card hN
  have c3 := Finset.card_union_le K (K.image fun t j => !t j)
  have c4 := Finset.card_image_le (s := K) (f := fun t j => !t j)
  have c5 := Finset.card_insert_le (fun _ : Fin m => false) (insert (fun _ => true) N)
  have c6 := Finset.card_insert_le (fun _ : Fin m => true) N
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at c1
  omega

/-- (e): the six classes and 2-SAT have an operation that merges candidates. -/
theorem six_merge : SpaceMerges twoLangS ∧ SpaceMerges hornLangS ∧ SpaceMerges dualHornLangS ∧
    SpaceMerges xorLangS ∧ SpaceMerges onesLangS ∧ SpaceMerges zerosLangS := by
  simp only [spaceMerges_iff_foldsBack]; exact six_foldsBack

theorem envOf2Sat_merge : SpaceMerges envOf2Sat := (spaceMerges_iff_foldsBack _).2 envOf2Sat_foldsBack


/-- (b)(c) also hold when ClayPVersusNP holds: the loss is a fact about the target and its environment, not an
  assumption of P≠NP (and not a statement about machines). -/
theorem loss_under_clay (_h : Millennium.ClayPVersusNP) (k : ℕ) (M : ℕ) :
    ¬ SpaceMerges envOfSat ∧ ∃ f : ℕ → ℕ, M ≤ varCount (f 0) ∧ lossD envOfSat (fun f => f 0) (fun _ => k) f ≠ 0 :=
  ⟨envOfSat_no_merge, by
    obtain ⟨f, -, hM, hf⟩ := loss_nonempty_at envOfSat_expKept (xa := fun f => f 0) (kb := fun _ => k)
      (fun _ x => ⟨fun _ => x, rfl, rfl⟩) (fun _ => 0) M
    exact ⟨f, hM, hf⟩⟩

theorem nae_blockedM (k : ℕ) (c : (ℕ → ℕ) → ℕ) : ¬ FitRuleM naeLangS (fun f => f 0) (fun _ => k) c :=
  fitRuleM_none nae_expKept (fun _ x => ⟨fun _ => x, rfl, rfl⟩) c

theorem threeSAT_blockedM (k : ℕ) (c : (ℕ → ℕ) → ℕ) : ¬ FitRuleM envOfSat (fun f => f 0) (fun _ => k) c :=
  fitRuleM_none envOfSat_expKept (fun _ x => ⟨fun _ => x, rfl, rfl⟩) c

/-- the one-variable relations x = 1 and x = 0 are closed under AND as well (checked on the relation). -/
theorem ones_and : ClosedS onesLangS opAnd := by
  intro R hR; simp only [onesLangS, Set.mem_singleton_iff] at hR; subst hR
  unfold Closed opAnd; decide
theorem zeros_and : ClosedS zerosLangS opAnd := by
  intro R hR; simp only [zerosLangS, Set.mem_singleton_iff] at hR; subst hR
  unfold Closed opAnd; decide

/-- (e) per class, from what its polymorphism does (`kept_and`/`kept_or`/`kept_min`/`kept_maj`): 2-SAT (majority)
  ≤ m + 2; Horn (AND), dual-Horn (OR), affine (x⊕y⊕z) ≤ m + 1; x = 1 and x = 0 (AND) ≤ m + 1. -/
theorem six_kept (m : ℕ) :
    (keptCands twoLangS m).card ≤ m + 2 ∧ (keptCands hornLangS m).card ≤ m + 1 ∧
      (keptCands dualHornLangS m).card ≤ m + 1 ∧ (keptCands xorLangS m).card ≤ m + 1 ∧
      (keptCands onesLangS m).card ≤ m + 1 ∧ (keptCands zerosLangS m).card ≤ m + 1 :=
  ⟨kept_maj twoLangS_maj m, kept_and horn_and m, kept_or dualHorn_or m, kept_min xorL_min m,
   kept_and ones_and m, kept_and zeros_and m⟩

theorem envOf2Sat_kept (m : ℕ) : (keptCands envOf2Sat m).card ≤ m + 2 :=
  kept_maj (galois_carve envOf2Sat_sub_two opMaj twoLangS_maj) m

/-- the six bounds in the uniform form m + 2. -/
theorem six_kept2 :
    (∀ m, (keptCands twoLangS m).card ≤ m + 2) ∧ (∀ m, (keptCands hornLangS m).card ≤ m + 2) ∧
      (∀ m, (keptCands dualHornLangS m).card ≤ m + 2) ∧ (∀ m, (keptCands xorLangS m).card ≤ m + 2) ∧
      (∀ m, (keptCands onesLangS m).card ≤ m + 2) ∧ (∀ m, (keptCands zerosLangS m).card ≤ m + 2) :=
  ⟨fun m => (six_kept m).1, fun m => by have := (six_kept m).2.1; omega,
   fun m => by have := (six_kept m).2.2.1; omega, fun m => by have := (six_kept m).2.2.2.1; omega,
   fun m => by have := (six_kept m).2.2.2.2.1; omega, fun m => by have := (six_kept m).2.2.2.2.2; omega⟩

/-- one fixed k serves every environment leaving at most m + 2 candidates, and every larger k does too. -/
theorem fit_uniform : ∃ k₀, ∀ Γ : LangS, (∀ m, (keptCands Γ m).card ≤ m + 2) →
    ∀ {xa kb c : (ℕ → ℕ) → ℕ}, (∀ f, k₀ ≤ kb f) → (FitRuleM Γ xa kb c ↔ meets xa kb c) := by
  obtain ⟨k₀, hk₀⟩ := exists_k_quad
  refine ⟨k₀, fun Γ hΓ xa kb c hk => ?_⟩
  rw [fitRuleM_iff]
  refine ⟨fun h f => (h f).1, fun h f => ⟨h f, (lossD_eq_zero_iff _ _ _ _).2 ?_⟩⟩
  rw [firstSteps_eq_card]
  have hm := varCount_le_inputLen (xa f)
  have := hk₀ (kb f) (inputLen (xa f)) (hk f)
  have h2 := hΓ (varCount (xa f))
  calc (varCount (xa f) + 1) * (keptCands Γ (varCount (xa f))).card ≤ (inputLen (xa f) + 1) * (inputLen (xa f) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ ≤ stepU xa kb f := by simpa [stepU, polyBound] using this

/-- (e) the six classes are not blocked: there is a fixed k from which on, at every datum, the rules reduce to the
  step's own count (the first step's (m+1)·(m+2) cells are within n^k+k). -/
theorem six_freeM : ∃ k₀, ∀ k, k₀ ≤ k → ∀ (c : (ℕ → ℕ) → ℕ), meets (fun f => f 0) (fun _ => k) c →
    FitRuleM twoLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM hornLangS (fun f => f 0) (fun _ => k) c ∧
      FitRuleM dualHornLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM xorLangS (fun f => f 0) (fun _ => k) c ∧
      FitRuleM onesLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM zerosLangS (fun f => f 0) (fun _ => k) c := by
  obtain ⟨k₀, H⟩ := fit_uniform
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := six_kept2
  refine ⟨k₀, fun k hk c hc => ?_⟩
  have K : ∀ _ : ℕ → ℕ, k₀ ≤ k := fun _ => hk
  exact ⟨(H _ h1 K).2 hc, (H _ h2 K).2 hc, (H _ h3 K).2 hc, (H _ h4 K).2 hc, (H _ h5 K).2 hc, (H _ h6 K).2 hc⟩

theorem twoSAT_freeM : ∃ k₀, ∀ k, k₀ ≤ k → ∀ (c : (ℕ → ℕ) → ℕ), meets (fun f => f 0) (fun _ => k) c →
    FitRuleM envOf2Sat (fun f => f 0) (fun _ => k) c := by
  obtain ⟨k₀, H⟩ := fit_uniform
  exact ⟨k₀, fun k hk c hc => (H _ envOf2Sat_kept fun _ => hk).2 hc⟩

/-- at the machine's own fixed k: the six classes and 2-SAT meet the target-negating clause; 3-SAT and NAE
  do not, at any fixed k. -/
theorem ownK_contrast (k0 : SyntacticTerm ℒₒᵣ) :
    (OwnKFit twoLangS (targetData k0).1 ∧ OwnKFit hornLangS (targetData k0).1 ∧
      OwnKFit dualHornLangS (targetData k0).1 ∧ OwnKFit xorLangS (targetData k0).1 ∧
      OwnKFit onesLangS (targetData k0).1 ∧ OwnKFit zerosLangS (targetData k0).1 ∧
      OwnKFit envOf2Sat (targetData k0).1) ∧
    ¬ OwnKFit envOfSat (targetData k0).1 ∧ ¬ OwnKFit naeLangS (targetData k0).1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := six_kept2
  exact ⟨⟨ownKFit_of_bound h1 _, ownKFit_of_bound h2 _, ownKFit_of_bound h3 _, ownKFit_of_bound h4 _,
    ownKFit_of_bound h5 _, ownKFit_of_bound h6 _, ownKFit_of_bound envOf2Sat_kept _⟩,
    ownKFit_none envOfSat_expKept (targetData_onto k0), ownKFit_none nae_expKept (targetData_onto k0)⟩

/-- a machine whose own k is 0: at k = 0 a datum with m ≥ 2 is blocked in 2-SAT's environment too (one remaining
  candidate is already m + 1 > n^0 + 0 cells; twoLangS has no constant operation, `two_no_const`). The target-negating clause does not ask k = 0 of 2-SAT: it asks for
  some fixed k (`OwnKFit`). -/
theorem two_no_const (f : (Fin 0 → Bool) → Bool) : ¬ ClosedS twoLangS f := by
  intro hf
  have h1 := hf ⟨2, clauseRel ![true, true]⟩ ⟨_, rfl⟩ (fun i => i.elim0) (fun i => i.elim0)
  have h0 := hf ⟨2, clauseRel ![false, false]⟩ ⟨_, rfl⟩ (fun i => i.elim0) (fun i => i.elim0)
  have e : (fun j : Fin 2 => f fun i => (Fin.elim0 i : Fin 2 → Bool) j) = fun _ => f Fin.elim0 :=
    funext fun j => congrArg f (funext fun i => i.elim0)
  simp only [e] at h1 h0
  revert h1 h0
  generalize f Fin.elim0 = c
  cases c <;> decide

theorem twoSAT_k_zero_blocked (c : (ℕ → ℕ) → ℕ) : ¬ FitRuleM twoLangS (fun f => f 0) (fun _ => 0) c := by
  obtain ⟨x, hx, -⟩ := exists_datum_past 0 2
  exact fitRuleM_k_zero_blocked two_no_const ⟨fun _ => x, rfl, hx⟩

/-- (d) at the target's data and a fixed k: data with m as large as wished where every round is entered (no last
  round). -/
theorem no_last_round_target (k M : ℕ) :
    ∃ f : ℕ → ℕ, M ≤ varCount (f 0) ∧ fitCountM envOfSat (fun f => f 0) (fun _ => k) f = ⊤ := by
  obtain ⟨f, -, hM, hf⟩ := loss_nonempty_at envOfSat_expKept (xa := fun f => f 0) (kb := fun _ => k)
    (fun _ x => ⟨fun _ => x, rfl, rfl⟩) (fun _ => 0) M
  exact ⟨f, hM, fitCountM_top hf⟩

/-- (d) the round theorem of for CNF's language, re-derived from the same source (`image_among_of_only`
  on `onlyProjections_cnf`) as the per-candidate rounds. -/
theorem roundTask_same_cnf_of_among {n : ℕ} (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) :
    RoundTaskOpen cnfLangS G S xa kb (i + 1) ↔ RoundTaskOpen cnfLangS G S xa kb i :=
  (rounds_same_of_among (fun _ f hf => image_among_of_only onlyProjections_cnf f hf)).2 n G S xa kb i

/-- THE CHAIN of on the one rule set, each part from the theorem before it:
  (a) the target's ∃ ranges over {0,1}^m; σ_SAT's predicate is "some candidate has verdict 1"; by rule 1.1 a candidate
      is its m written cells plus its 1-bit verdict cell, m + 1 cells;
  (b) from `pol_threeSAT_proj` (`envOfSat_image_among`): every operation returns one of its candidates
      (`ImageAmong`); the environment's operations remove no candidate, all of {0,1}^m remains; nothing merges
      (NAE likewise);
  (c) the first step faces (m+1)·2^m cells; the loss is (m+1)·2^m − (n^k+k); nonempty ⇒ second compression entered; also under
      ClayPVersusNP;
  (d) from the SAME `ImageAmong` (`rounds_same_of_among`): every round reads the same loss and carries the same
      task; with m unbounded no last round; neither end;
  (e) the six classes and 2-SAT merge; what their own polymorphism leaves is at most m + 2 candidates (per class,
      `six_kept`), so at some fixed k the first step's (m+1)·(m+2) cells fit n^k+k (`OwnKFit`); 3-SAT fits at no
      fixed k;
  small data: some k makes the loss empty, computation completed; n = 1 at every k (k = 0 included); ⊤ is derivable. -/
theorem chain_composite (hCon : Entailment.Consistent 𝗣𝗔) :
    -- (a)
    (∀ φ : CNF ℕ, φ.Satisfiable ↔ ∃ t : Fin (varC φ) → Bool, φ.eval (extendA φ t) = true) ∧
    (∀ x, SatNat x ↔ ∃ t : Fin (varCount x) → Bool, verdict x t = true) ∧
    (∀ x t, verdictCells x t = 1) ∧ (∀ {m : ℕ} (t : Fin m → Bool), candCells t = m) ∧
    (∀ x t, candTotalCells x t = varCount x + 1) ∧
    (∀ Γ x, firstSteps Γ x = (varCount x + 1) * (keptCands Γ (varCount x)).card) ∧
    (∀ x, spaceAmount x = 2 ^ varCount x) ∧ (∀ x, varCount x ≤ inputLen x) ∧
    -- (b)
    ImageAmong envOfSat ∧ (∀ m : ℕ, keptCands envOfSat m = Finset.univ) ∧
    ¬ SpaceMerges envOfSat ∧ ¬ SpaceMerges naeLangS ∧
    -- (c)
    (∀ x, firstSteps envOfSat x = (varCount x + 1) * 2 ^ varCount x) ∧
    (∀ (xa kb : (ℕ → ℕ) → ℕ) f, lossD envOfSat xa kb f = (varCount (xa f) + 1) * 2 ^ varCount (xa f) - stepU xa kb f) ∧
    (∀ (xa kb : (ℕ → ℕ) → ℕ) f, lossD envOfSat xa kb f ≠ 0 →
      stepU xa kb f < firstSteps envOfSat (xa f) ∧ (∀ j ≤ 0, lossAt envOfSat xa kb f j ≠ 0)) ∧
    (Millennium.ClayPVersusNP → ∀ k M : ℕ, ∃ f : ℕ → ℕ, M ≤ varCount (f 0) ∧
      lossD envOfSat (fun f => f 0) (fun _ => k) f ≠ 0) ∧
    -- (d)
    ((∀ (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ), lossAt envOfSat xa kb f i = lossD envOfSat xa kb f) ∧
      (∀ (n : ℕ) (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ),
        RoundTaskOpen envOfSat G S xa kb (i + 1) ↔ RoundTaskOpen envOfSat G S xa kb i)) ∧
    (∀ k M : ℕ, ∃ f : ℕ → ℕ, M ≤ varCount (f 0) ∧ fitCountM envOfSat (fun f => f 0) (fun _ => k) f = ⊤) ∧
    ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) ∧
    -- (e)
    (SpaceMerges twoLangS ∧ SpaceMerges hornLangS ∧ SpaceMerges dualHornLangS ∧
      SpaceMerges xorLangS ∧ SpaceMerges onesLangS ∧ SpaceMerges zerosLangS) ∧ SpaceMerges envOf2Sat ∧
    (∀ m : ℕ, (keptCands twoLangS m).card ≤ m + 2 ∧ (keptCands hornLangS m).card ≤ m + 1 ∧
      (keptCands dualHornLangS m).card ≤ m + 1 ∧ (keptCands xorLangS m).card ≤ m + 1 ∧
      (keptCands onesLangS m).card ≤ m + 1 ∧ (keptCands zerosLangS m).card ≤ m + 1) ∧
    (∀ m : ℕ, (keptCands envOf2Sat m).card ≤ m + 2) ∧
    (∀ Γ : LangS, (∀ m, (keptCands Γ m).card ≤ m + 2) → ∀ xa : (ℕ → ℕ) → ℕ, OwnKFit Γ xa) ∧
    (∀ k0 : SyntacticTerm ℒₒᵣ, ¬ OwnKFit envOfSat (targetData k0).1) ∧
    -- small data, n = 1, ⊤
    (∀ x c : ℕ, ∃ k, FitRuleM envOfSat (fun _ => x) (fun _ => k) (fun _ => c)) ∧
    (∀ (xa kb : (ℕ → ℕ) → ℕ) f, inputLen (xa f) = 1 →
      lossD envOfSat xa kb f = 0 ∧ fitCountM envOfSat xa kb f ≠ ⊤) ∧
    ClayDerivesRuleM ⊤ :=
  ⟨satisfiable_iff_space, satNat_iff_verdict, verdictCells_eq_one, candCells_eq, candTotalCells_eq, firstSteps_eq_card,
   spaceAmount_eq, varCount_le_inputLen,
   envOfSat_imageAmong, keptCands_envOfSat, envOfSat_no_merge, nae_two_levels.1,
   firstSteps_envOfSat, lossD_envOfSat, fun _ _ _ h => ⟨(loss_requires_second h).1, (loss_requires_second h).2.1⟩,
   fun hC k M => (loss_under_clay hC k M).2,
   rounds_same_of_among envOfSat_imageAmong,
   no_last_round_target, (chainM hCon).1, (chainM hCon).2,
   six_merge, envOf2Sat_merge, six_kept, envOf2Sat_kept, fun _ h xa => ownKFit_of_bound h xa,
   fun k0 => ownKFit_none envOfSat_expKept (targetData_onto k0),
   fun x c => small_datum_done envOfSat x c, fun xa kb f h => n_one_done envOfSat xa kb f h, verumM⟩

end CompositeChain
end PCNPStep2
