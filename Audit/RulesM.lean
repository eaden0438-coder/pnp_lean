import Audit.Defs
import Mathlib.Combinatorics.Colex
/-! THE ONE SET OF RULES of the main line (replacing the earlier `FitRule` / `ClayStepsRule` /
  `ClayDerivesRule` and `lossCells = readCount`, which are archived in `archive-detours/old_rules/`).
  The computation amount is read off the target: the target's ∃ (cslib `CNF.Satisfiable`) ranges over the assignments
  of the formula's m distinct variables, {0,1}^m. Rule 1.1 (one 1-bit cell per step) counts, for each candidate, its own m
  cells (the element of {0,1}^m written out) and its 1-bit verdict cell (the target's matrix there): m + 1 cells
  (read off cslib's own encodings, `candTotalCells_official` in Audit/CandidateCells.lean; clause checks are not counted). The window is n^k+k with n the input length
  (Clay 1.3, k fixed once per machine). Every judgement is made at each concrete datum. Which candidates must be read
  is what remains once the environment's own merging operations act (`Reach`, `minCover`, `keptCands`): a least read-set from which those operations give the rest. Not in the
  default build. "Remaining" is judged by what settles the target ∃x at each instance: R suffices when, for every instance built from Γ with a nonempty solution set S,
  the closure of R under ALL of Γ's operations meets S (`Clo`, `CoversSet`). The generation sets still give
  the per-class bounds (`clo_of_reach`). On official objects the window condition built from these counts is
  `clayStepsRuleM_official` and `clauses_official` (Audit/ComponentTheorems.lean, Adequacy.lean), and the count itself, read off what
  the environment cannot supply, is `firstSteps_cannot_supply` (Audit/StepsRuleIff.lean). -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL Filter

namespace PCNPStep2
section RulesM

/-! ### 1. the amount, read off the target -/

/-- m: the number of distinct variables of a cslib CNF. -/
def varC (φ : CNF ℕ) : ℕ := φ.vars.dedup.length

open Classical in
/-- m at a datum x (a Gödel number of a bit string, as in σ_SAT): the distinct variables of the formula x encodes;
  a word that encodes no formula has no assignment to range over (m = 0). -/
noncomputable def varCount (x : ℕ) : ℕ :=
  match decode (α := List Bool) x with
  | some w => if isEncCNF w then varC (decCNF.decode w) else 0
  | none => 0

/-- the computation amount at datum x: the size of the assignment space {0,1}^m. -/
noncomputable def spaceAmount (x : ℕ) : ℕ := Fintype.card (Fin (varCount x) → Bool)

theorem spaceAmount_eq (x : ℕ) : spaceAmount x = 2 ^ varCount x := by
  simp [spaceAmount]

theorem varCount_encCNF (φ : CNF ℕ) : varCount (encode (encCNF φ)) = varC φ := by
  simp [varCount, encodek, isEncCNF_encCNF, decCNF.decode_enc]

/-- the extension of an assignment of the m variables to all of ℕ. -/
def extendA (φ : CNF ℕ) (t : Fin (varC φ) → Bool) (v : ℕ) : Bool :=
  if h : φ.vars.dedup.idxOf v < varC φ then t ⟨_, h⟩ else false

/-- 1 (target): the target's ∃ (cslib `Satisfiable`, quantifying over ℕ → Bool) ranges exactly over {0,1}^m. -/
theorem satisfiable_iff_space (φ : CNF ℕ) :
    φ.Satisfiable ↔ ∃ t : Fin (varC φ) → Bool, φ.eval (extendA φ t) = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ (φ.vars.dedup.get i), ?_⟩
    rw [← hσ]
    apply CNF.eval_congr
    intro v hv
    have hv' : v ∈ φ.vars.dedup := List.mem_dedup.2 hv
    have hi : φ.vars.dedup.idxOf v < varC φ := List.idxOf_lt_length_iff.2 hv'
    simp only [extendA, hi, dite_true]
    exact congrArg σ (List.getElem_idxOf hi)
  · rintro ⟨t, ht⟩; exact ⟨_, ht⟩

/-! ### m against n -/

theorem varC_le_length (φ : CNF ℕ) : varC φ ≤ (encCNF φ).length :=
  le_trans (List.dedup_sublist _).length_le (SAT.length_vars_le φ)

/-- m ≤ n at every datum. -/
theorem varCount_le_inputLen (x : ℕ) : varCount x ≤ inputLen x := by
  rcases hx : decode (α := List Bool) x with _ | w
  · simp [varCount, hx]
  · simp only [varCount, inputLen, hx]
    split_ifs with h
    · have := varC_le_length (decCNF.decode w); rw [h] at this; exact this
    · exact Nat.zero_le _

/-- a formula whose encoding has at most one cell has no variable (n = 1 forces m = 0). -/
theorem varC_eq_zero_of_length_le_one (φ : CNF ℕ) (h : (encCNF φ).length ≤ 1) : varC φ = 0 := by
  have h0 : φ.vars.length = 0 := by
    rw [CNF.length_vars]
    rcases φ with _ | ⟨c, _ | ⟨d, φ⟩⟩
    · rfl
    · simp only [encCNF, Cslib.Encoding.length_encList] at h; simp at h; simp [h.2]
    · simp only [encCNF, Cslib.Encoding.length_encList] at h; simp at h; omega
  simp [varC, List.length_eq_zero_iff.1 h0]

/-- n = 1 ⇒ m = 0. -/
theorem varCount_eq_zero_of_inputLen_le_one (x : ℕ) (h : inputLen x ≤ 1) : varCount x = 0 := by
  rcases hx : decode (α := List Bool) x with _ | w
  · simp [varCount, hx]
  · simp only [inputLen, hx] at h
    simp only [varCount, hx]
    split_ifs with hw
    · exact varC_eq_zero_of_length_le_one _ (by rw [hw]; exact h)
    · rfl

/-- n^k + k < 2^n from some point on (k fixed). -/
theorem exists_poly_lt_two_pow (k : ℕ) : ∃ N, ∀ n, N ≤ n → n ^ k + k < 2 ^ n := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ k / (2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num)
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k / (2 : ℝ) ^ n < 1 / 2 :=
    h1.eventually (gt_mem_nhds (by norm_num))
  have h3 : ∀ᶠ n : ℕ in atTop, 2 * k < 2 ^ n := by
    rw [eventually_atTop]; exact ⟨2 * k, fun n hn => lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) hn)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.and h3)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ha, hb⟩ := hN n hn
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_iff₀ hp] at ha
  have : ((n ^ k : ℕ) : ℝ) < 2 ^ n / 2 := by push_cast; linarith
  have hb' : ((2 * k : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hb
  have : ((n ^ k + k : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by push_cast at *; linarith
  exact_mod_cast this

/-- the formula x_0 ∧ x_1 ∧ … ∧ x_{N−1} (unit clauses, named 0, …, N−1, no repetition). -/
def unitCNF (N : ℕ) : CNF ℕ := (List.range N).map fun i => [((i, true) : Literal ℕ)]

theorem unitCNF_vars (N : ℕ) : (unitCNF N).vars = List.range N := by
  simp only [unitCNF, CNF.vars, List.map_flatten, List.map_map]
  generalize List.range N = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatten_cons, ih]

theorem varC_unitCNF (N : ℕ) : varC (unitCNF N) = N := by
  rw [varC, unitCNF_vars, List.Nodup.dedup (List.nodup_range)]; simp

theorem length_unitCNF (N : ℕ) : (encCNF (unitCNF N)).length ≤ 8 * N * N + 11 * N := by
  simp only [encCNF, Cslib.Encoding.length_encList, Turing.MultiTapeTM.length_encPair, unitCNF]
  simp [Encoding.encNat, Nat.size_eq_bits_len]
  have h := List.sum_le_length_nsmul (List.map
            ((fun a : List (ℕ × Bool) => 2 * ((List.map (fun i => 2 * i.1.size) a).sum + List.length a + List.length a) + List.length a) ∘
              fun i => [(i, true)]) (List.range N)) (4 * N + 5) (by
      intro y hy
      simp only [List.mem_map, List.mem_range, Function.comp_apply] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      have : i.size ≤ N := le_trans (Nat.size_le.2 (Nat.lt_two_pow_self)) hi.le
      simp; omega)
  simp at h
  nlinarith

/-- the target's range at a fixed k contains data whose m is as large as wished and whose amount 2^m is not within
  n^k+k (arithmetic on the concrete formula unitCNF N; n ≤ 8N²+11N). -/
theorem exists_datum_past (K M : ℕ) :
    ∃ x, M ≤ varCount x ∧ polyBound x K < 2 ^ varCount x := by
  obtain ⟨N0, hN0⟩ := exists_poly_lt_two_pow (3 * K)
  set N := max (max N0 M) 20 with hN
  refine ⟨encode (encCNF (unitCNF N)), ?_, ?_⟩
  · rw [varCount_encCNF, varC_unitCNF]; omega
  · rw [varCount_encCNF, varC_unitCNF, polyBound, inputLen_encode]
    have h20 : 20 ≤ N := le_max_right _ _
    have hlen := length_unitCNF N
    have h3 : (encCNF (unitCNF N)).length ≤ N ^ 3 := by
      have : 8 * N * N + 11 * N ≤ N ^ 3 := by nlinarith
      omega
    have hp : (encCNF (unitCNF N)).length ^ K ≤ N ^ (3 * K) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left h3 K
    have := hN0 N (le_trans (le_max_left _ _) (le_max_left _ _))
    omega
/-! ### 3. operations acting on the candidates (target level; not a statement about machines) -/

/-- an operation of arity r acting on r candidates of {0,1}^M, coordinate by coordinate (as a polymorphism acts on
  solutions). -/
def colApply {r M : ℕ} (f : (Fin r → Bool) → Bool) (s : Fin r → Fin M → Bool) : Fin M → Bool :=
  fun j => f (fun i => s i j)

/-- the operation only carries one of its candidates over (possibly with every bit swapped): it merges nothing. -/
def CarriesOne {r : ℕ} (f : (Fin r → Bool) → Bool) : Prop :=
  ∃ (i : Fin r) (g : Bool → Bool), g false ≠ g true ∧
    ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = fun j => g (s i j)

/-- the operation merges candidates: it does not just carry one of them over. -/
def MergesCandidates {r : ℕ} (f : (Fin r → Bool) → Bool) : Prop := ¬ CarriesOne f

/-- the environment has an operation that merges candidates (so it can make the space smaller). -/
def SpaceMerges (Γ : LangS) : Prop := ∃ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS Γ f ∧ MergesCandidates f

theorem carriesOne_iff {r : ℕ} (f : (Fin r → Bool) → Bool) :
    CarriesOne f ↔ ∃ (i : Fin r) (g : Bool → Bool), g false ≠ g true ∧ f = fun t => g (t i) := by
  constructor
  · rintro ⟨i, g, hg, h⟩
    refine ⟨i, g, hg, funext fun t => ?_⟩
    have := congrFun (h 1 (fun i' _ => t i')) 0
    simpa [colApply] using this
  · rintro ⟨i, g, hg, rfl⟩
    exact ⟨i, g, hg, fun M s => rfl⟩

/-- the two levels connected: merging candidates (solution level) is exactly AbsorbsRound (the reading level). -/
theorem merges_iff_absorbsRound {r : ℕ} (f : (Fin r → Bool) → Bool) :
    MergesCandidates f ↔ AbsorbsRound f := by
  rw [MergesCandidates, carriesOne_iff, absorbsRound_iff]
  constructor
  · intro h
    by_cases hc : ∃ b, f = fun _ => b
    · exact Or.inl hc
    · refine Or.inr ?_
      rintro ⟨i, g, rfl⟩
      by_cases hg : g false = g true
      · exact hc ⟨g false, funext fun t => by cases ht : t i <;> simp [ht, hg]⟩
      · exact h ⟨i, g, hg, rfl⟩
  · rintro (⟨b, rfl⟩ | h) ⟨i, g, hg, he⟩
    · have e0 := congrFun he (fun _ => false); have e1 := congrFun he (fun _ => true)
      simp at e0 e1; exact hg (e0.symm.trans e1)
    · exact h ⟨i, g, he⟩

theorem spaceMerges_iff_foldsBack (Γ : LangS) : SpaceMerges Γ ↔ FoldsBack Γ := by
  unfold SpaceMerges FoldsBack
  simp only [merges_iff_absorbsRound]

/-- (b) from `pol_threeSAT_proj`: an operation of 3-SAT's environment, acting on candidates, returns one of the
  candidates it was given. -/
theorem threeSAT_image_among {r : ℕ} (f : (Fin r → Bool) → Bool) (hf : ClosedL threeSATLang f) :
    ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i := by
  obtain ⟨i, hi⟩ := pol_threeSAT_proj f hf
  exact ⟨i, fun M s => funext fun j => hi _⟩

/-- the same for σ_SAT's environment, from `threeSAT_image_among`: σ_SAT's environment contains 3-SAT's relations
  (`threeSAT_sub_envOfSat`), so an operation closed under it is closed under 3-SAT's. -/
theorem envOfSat_image_among {r : ℕ} (f : (Fin r → Bool) → Bool) (hf : ClosedS envOfSat f) :
    ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i :=
  threeSAT_image_among f fun R hR => hf R (threeSAT_sub_envOfSat hR)

/-- (b): no operation of 3-SAT's environment merges candidates, so none makes the space {0,1}^m smaller. -/
theorem envOfSat_no_merge : ¬ SpaceMerges envOfSat := by
  rintro ⟨r, f, hf, hm⟩
  obtain ⟨i, hi⟩ := envOfSat_image_among f hf
  exact hm ⟨i, id, by decide, fun M s => hi M s⟩

/-! ### operations on candidates, one candidate at a time; one source for both round theorems -/

/-- any projection-only environment returns, on candidates, one of the given candidates. -/
theorem image_among_of_only {Γ : LangS} (hΓ : OnlyProjectionsS Γ) {r : ℕ} (f : (Fin r → Bool) → Bool)
    (hf : ClosedS Γ f) : ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i := by
  obtain ⟨i, rfl⟩ := hΓ r f hf
  exact ⟨i, fun M s => rfl⟩

/-- the environment's operations, acting on candidates, return one of the candidates they are given. -/
def ImageAmong (Γ : LangS) : Prop :=
  ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS Γ f →
    ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i

theorem envOfSat_imageAmong : ImageAmong envOfSat := fun _ f hf => envOfSat_image_among f hf

/-- one round of the environment's operations on a set of candidates (`roundStep`) adds nothing. -/
theorem roundStep_of_among {Γ : LangS} (h : ImageAmong Γ) {n : ℕ} (S : Set (Fin n → Bool)) :
    roundStep Γ S = S := by
  ext t; constructor
  · rintro (h1 | ⟨m, f, ts, hf, hts, rfl⟩)
    · exact h1
    · obtain ⟨i, hi⟩ := h m f hf
      have := hi n ts
      rw [show (fun j => f (fun i => ts i j)) = colApply f ts from rfl, this]; exact hts i
  · exact Or.inl

theorem roundSet_of_among {Γ : LangS} (h : ImageAmong Γ) {n : ℕ} (S : Set (Fin n → Bool)) (i : ℕ) :
    roundSet Γ S i = S := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [roundSet, ih, roundStep_of_among h]

/-- (d) each round carries the same task (the statement, now for σ_SAT's environment, from `ImageAmong`). -/
theorem roundTask_same_of_among {Γ : LangS} (h : ImageAmong Γ) {n : ℕ} (G S : Set (Fin n → Bool))
    (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) : RoundTaskOpen Γ G S xa kb (i + 1) ↔ RoundTaskOpen Γ G S xa kb i :=
  roundTask_congr (by rw [roundSet_of_among h, roundSet_of_among h])

theorem roundTask_same_envOfSat {n : ℕ} (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ) :
    RoundTaskOpen envOfSat G S xa kb (i + 1) ↔ RoundTaskOpen envOfSat G S xa kb i :=
  roundTask_same_of_among envOfSat_imageAmong G S xa kb i

/-! ### what the environment's own operations leave of a set of candidates
  A candidate is obtained from a set B of candidates when it is in B or is the coordinate-wise output of an operation
  of the environment that merges candidates, applied to candidates already obtained. No class is named here. -/

/-- t is obtained from B by the environment's merging operations (applied coordinate-wise, as a polymorphism acts
  on solutions). -/
inductive Reach (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) : (Fin m → Bool) → Prop
  | base {t : Fin m → Bool} : t ∈ B → Reach Γ B t
  | op {r : ℕ} (f : (Fin r → Bool) → Bool) (s : Fin r → Fin m → Bool) :
      ClosedS Γ f → MergesCandidates f → (∀ i, Reach Γ B (s i)) → Reach Γ B (colApply f s)

/-- t is obtained from B by the environment's operations: EVERY operation closed in Γ (constant ones included,
  arity 0 too), applied coordinate-wise. -/
inductive Clo (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) : (Fin m → Bool) → Prop
  | base {t : Fin m → Bool} : t ∈ B → Clo Γ B t
  | op {r : ℕ} (f : (Fin r → Bool) → Bool) (s : Fin r → Fin m → Bool) :
      ClosedS Γ f → (∀ i, Clo Γ B (s i)) → Clo Γ B (colApply f s)

/-- one constraint over m variables: a relation and its scope (variables may repeat). -/
structure Cons (m : ℕ) where
  w : ℕ
  R : (Fin w → Bool) → Bool
  sc : Fin w → Fin m

/-- an instance built from Γ: every constraint's relation is one of Γ's. -/
def InstOf (Γ : LangS) {m : ℕ} (cs : List (Cons m)) : Prop :=
  ∀ c ∈ cs, (⟨c.w, c.R⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ Γ

/-- the instance's solution set: the candidates of {0,1}^m meeting every constraint. -/
def solSet {m : ℕ} (cs : List (Cons m)) : Set (Fin m → Bool) :=
  {t | ∀ c ∈ cs, c.R (fun j => t (c.sc j)) = true}

/-- B ⊆ S, and B settles the target as well as S does: at every instance built from Γ, if what the operations give
  from S meets the solutions, so does what they give from B. -/
def CoversSet (Γ : LangS) {m : ℕ} (B S : Finset (Fin m → Bool)) : Prop :=
  B ⊆ S ∧ ∀ cs : List (Cons m), InstOf Γ cs →
    (∃ t, Clo Γ (↑S : Set (Fin m → Bool)) t ∧ t ∈ solSet cs) → ∃ t, Clo Γ (↑B : Set (Fin m → Bool)) t ∧ t ∈ solSet cs

theorem coversSet_self (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)) : CoversSet Γ S S :=
  ⟨subset_rfl, fun _ _ h => h⟩

/-- B settles the target ∃x in Γ: at every instance built from Γ with a solution, what Γ's operations give from B
  contains a solution. -/
def SettlesAt (Γ : LangS) {m : ℕ} (B : Finset (Fin m → Bool)) : Prop :=
  ∀ cs : List (Cons m), InstOf Γ cs → (∃ t, t ∈ solSet cs) →
    ∃ t, Clo Γ (↑B : Set (Fin m → Bool)) t ∧ t ∈ solSet cs

theorem coversSet_univ_iff (Γ : LangS) {m : ℕ} (B : Finset (Fin m → Bool)) :
    CoversSet Γ B Finset.univ ↔ SettlesAt Γ B :=
  ⟨fun h cs hI ⟨t, ht⟩ => h.2 cs hI ⟨t, Clo.base (by simp), ht⟩,
   fun h => ⟨Finset.subset_univ _, fun cs hI ⟨t, _, ht⟩ => h cs hI ⟨t, ht⟩⟩⟩

/-- a merging operation is in particular an operation: what Reach gives, Clo gives. -/
theorem clo_of_reach {Γ : LangS} {m : ℕ} {B : Set (Fin m → Bool)} {t : Fin m → Bool} (h : Reach Γ B t) :
    Clo Γ B t := by
  induction h with
  | base ht => exact Clo.base ht
  | op f s hf _ _ ih => exact Clo.op f s hf ih

/-- a polymorphism maps solutions to a solution (the instance's constraints are Γ's relations). -/
theorem sol_closed {Γ : LangS} {m : ℕ} {cs : List (Cons m)} (hI : InstOf Γ cs) {r : ℕ}
    {f : (Fin r → Bool) → Bool} (hf : ClosedS Γ f) {s : Fin r → Fin m → Bool} (hs : ∀ i, s i ∈ solSet cs) :
    colApply f s ∈ solSet cs :=
  fun c hc => hf _ (hI c hc) (fun i j => s i (c.sc j)) (fun i => hs i c hc)

/-- what the operations give from solutions are solutions. -/
theorem clo_sol {Γ : LangS} {m : ℕ} {cs : List (Cons m)} (hI : InstOf Γ cs) {B : Set (Fin m → Bool)}
    (hB : B ⊆ solSet cs) {t : Fin m → Bool} (h : Clo Γ B t) : t ∈ solSet cs := by
  induction h with
  | base ht => exact hB ht
  | op f s hf _ ih => exact sol_closed hI hf ih

/-- only projections: the operations give nothing new. -/
theorem clo_only {Γ : LangS} (hO : OnlyProjectionsS Γ) {m : ℕ} {B : Set (Fin m → Bool)} {t : Fin m → Bool}
    (h : Clo Γ B t) : t ∈ B := by
  induction h with
  | base ht => exact ht
  | @op r f s hf _ ih => obtain ⟨i, rfl⟩ := hO r f hf; exact ih i

/-- no constant operation: from nothing the operations give nothing. -/
theorem clo_empty {Γ : LangS} (hΓ : ∀ f : (Fin 0 → Bool) → Bool, ¬ ClosedS Γ f) {m : ℕ} {t : Fin m → Bool}
    (h : Clo Γ (∅ : Set (Fin m → Bool)) t) : False := by
  induction h with
  | base ht => exact Set.notMem_empty _ ht
  | @op r f s hf _ ih =>
    cases r with
    | zero => exact hΓ f hf
    | succ r => exact ih 0

theorem exists_cover (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)) :
    ∃ c, ∃ B : Finset (Fin m → Bool), CoversSet Γ B S ∧ B.card = c :=
  ⟨S.card, S, coversSet_self Γ S, rfl⟩

open Classical in
/-- the least number of candidates of S that must be read so that the environment's operations give the rest. -/
noncomputable def coverCard (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)) : ℕ := Nat.find (exists_cover Γ S)

/-- a fixed linear order on candidate sets (colex over the lexicographic order of
  {0,1}^m). It only names one least set without a choice function; no count depends on it (every count depends only on
  the least size, `settleCard`). -/
def candKey {m : ℕ} (B : Finset (Fin m → Bool)) : Colex (Finset (Lex (Fin m → Bool))) :=
  toColex (B.map toLex.toEmbedding)

open Classical in
/-- the least covering sets of S (every one has the least size `coverCard`). -/
noncomputable def leastSets (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)) : Finset (Finset (Fin m → Bool)) :=
  (Finset.univ : Finset (Finset (Fin m → Bool))).filter (fun B => CoversSet Γ B S ∧ B.card = coverCard Γ S)

theorem leastSets_nonempty (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)) : (leastSets Γ S).Nonempty := by
  classical
  obtain ⟨B, hB, hc⟩ := Nat.find_spec (exists_cover Γ S)
  exact ⟨B, by unfold leastSets; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hB, hc⟩⟩

/-- a least such set (the candidates of S that remain once the environment's operations act): among the least sets,
  the first in the fixed order `candKey` (no `Classical.choose`). -/
noncomputable def minCover (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)) : Finset (Fin m → Bool) :=
  (ofColex (((leastSets Γ S).image candKey).min' ((leastSets_nonempty Γ S).image _))).map ofLex.toEmbedding

theorem minCover_mem (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)) : minCover Γ S ∈ leastSets Γ S := by
  obtain ⟨A, hA, hAk⟩ := Finset.mem_image.1 (Finset.min'_mem _ ((leastSets_nonempty Γ S).image candKey))
  have e : minCover Γ S = A := by
    unfold minCover; rw [← hAk]; ext t; simp [candKey]
  rw [e]; exact hA

theorem minCover_spec (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)) :
    CoversSet Γ (minCover Γ S) S ∧ (minCover Γ S).card = coverCard Γ S := by
  classical
  have := minCover_mem Γ S
  unfold leastSets at this
  exact (Finset.mem_filter.1 this).2

theorem coverCard_le (Γ : LangS) {m : ℕ} {B S : Finset (Fin m → Bool)} (h : CoversSet Γ B S) :
    (minCover Γ S).card ≤ B.card := by
  classical
  rw [(minCover_spec Γ S).2]
  exact Nat.find_min' (exists_cover Γ S) ⟨B, h, rfl⟩

/-- obtaining is transitive: what is obtained from B is obtained from anything B is obtained from. -/
theorem reach_trans {Γ : LangS} {m : ℕ} {B B' : Set (Fin m → Bool)} (hB : ∀ t ∈ B, Reach Γ B' t)
    {t : Fin m → Bool} (h : Reach Γ B t) : Reach Γ B' t := by
  induction h with
  | base ht => exact hB _ ht
  | op f s hf hm _ ih => exact Reach.op f s hf hm ih

/-- without a merging operation nothing new is obtained. -/
theorem reach_noMerge {Γ : LangS} (hΓ : ¬ SpaceMerges Γ) {m : ℕ} {B : Set (Fin m → Bool)} {t : Fin m → Bool}
    (h : Reach Γ B t) : t ∈ B := by
  induction h with
  | base ht => exact ht
  | op f _ hf hm _ _ => exact absurd ⟨_, f, hf, hm⟩ hΓ

/-- from nothing, only constant candidates are obtained (every coordinate sees the same inputs). -/
theorem reach_empty_const {Γ : LangS} {m : ℕ} {t : Fin m → Bool} (h : Reach Γ (∅ : Set (Fin m → Bool)) t) :
    ∀ j j', t j = t j' := by
  induction h with
  | base ht => exact absurd ht (Set.notMem_empty _)
  | op f s _ _ _ ih => intro j j'; simp only [colApply]; congr 1; funext i; exact ih i j j'

/-- the remaining set of a remaining set is itself: reading it again leaves the same candidates. -/
theorem minCover_idem (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)) :
    minCover Γ (minCover Γ S) = minCover Γ S := by
  classical
  set B := minCover Γ S
  have hB := minCover_spec Γ S
  have hC := minCover_spec Γ B
  have hcov : CoversSet Γ (minCover Γ B) S :=
    ⟨hC.1.1.trans hB.1.1, fun cs hI h => hC.1.2 cs hI (hB.1.2 cs hI h)⟩
  have h1 := coverCard_le Γ hcov
  exact Finset.eq_of_subset_of_card_le hC.1.1 h1

/-- an operation that is not a function of one coordinate merges candidates (checked on two inputs per
  coordinate). -/
theorem merges_of_points {r : ℕ} (f : (Fin r → Bool) → Bool)
    (h : ∀ i : Fin r, ∃ t t' : Fin r → Bool, t i = t' i ∧ f t ≠ f t') : MergesCandidates f := by
  intro hc
  obtain ⟨i, g, -, hf⟩ := (carriesOne_iff f).1 hc
  obtain ⟨t, t', he, hne⟩ := h i
  exact hne (by rw [hf]; simp only [he])

theorem opAnd_merges : MergesCandidates opAnd := merges_of_points _ (by unfold opAnd; decide)
theorem opOr_merges : MergesCandidates opOr := merges_of_points _ (by unfold opOr; decide)
theorem opMin_merges : MergesCandidates opMin := merges_of_points _ (by unfold opMin; decide)
theorem opMaj_merges : MergesCandidates opMaj := merges_of_points _ (by unfold opMaj; decide)

/-- every candidate is obtained once (i) the constant candidate !b is obtained and (ii) a candidate with value b at
  i is obtained whenever the one with that bit turned to !b is (induction on the number of b-coordinates). -/
theorem reach_all_of_step {Γ : LangS} {m : ℕ} (B : Set (Fin m → Bool)) (b : Bool)
    (h0 : Reach Γ B (fun _ => !b))
    (hstep : ∀ (t : Fin m → Bool) (i : Fin m), t i = b → Reach Γ B (Function.update t i (!b)) → Reach Γ B t) :
    ∀ t, Reach Γ B t := by
  classical
  suffices H : ∀ N (t : Fin m → Bool), (Finset.univ.filter fun j => t j = b).card = N → Reach Γ B t from
    fun t => H _ t rfl
  intro N
  induction N with
  | zero =>
    intro t ht
    have : t = fun _ => !b := by
      funext j
      have hj : j ∉ Finset.univ.filter fun j => t j = b := by rw [Finset.card_eq_zero.1 ht]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases b <;> cases h : t j <;> simp_all
    rw [this]; exact h0
  | succ N ih =>
    intro t ht
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter fun j => t j = b).card)
    have hib : t i = b := (Finset.mem_filter.1 hi).2
    refine hstep t i hib (ih _ ?_)
    have : (Finset.univ.filter fun j => Function.update t i (!b) j = b) =
        (Finset.univ.filter fun j => t j = b).erase i := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, hj]
    rw [this, Finset.card_erase_of_mem hi, ht]; rfl

/-- the unit candidate at i (true at i only) and its complement. -/
def unitC {m : ℕ} (i : Fin m) : Fin m → Bool := fun j => decide (j = i)
def coUnitC {m : ℕ} (i : Fin m) : Fin m → Bool := fun j => decide (j ≠ i)

/-- read-sets used below: all-true with the m co-units; all-false with the m units; both constants with the units. -/
def andBase (m : ℕ) : Finset (Fin m → Bool) := insert (fun _ => true) (Finset.univ.image coUnitC)
def orBase (m : ℕ) : Finset (Fin m → Bool) := insert (fun _ => false) (Finset.univ.image unitC)
def majBase (m : ℕ) : Finset (Fin m → Bool) := insert (fun _ => true) (orBase m)

theorem card_andBase (m : ℕ) : (andBase m).card ≤ m + 1 :=
  le_trans (Finset.card_insert_le _ _) (by have := Finset.card_image_le (s := Finset.univ) (f := @coUnitC m); simpa using this)
theorem card_orBase (m : ℕ) : (orBase m).card ≤ m + 1 :=
  le_trans (Finset.card_insert_le _ _) (by have := Finset.card_image_le (s := Finset.univ) (f := @unitC m); simpa using this)
theorem card_majBase (m : ℕ) : (majBase m).card ≤ m + 2 :=
  le_trans (Finset.card_insert_le _ _) (by have := card_orBase m; omega)

/-- AND (closed in Γ): t with a 0 at i is the AND of t with that bit set to 1 and the co-unit at i; so all of
  {0,1}^m is obtained from all-true and the m co-units. -/
theorem reach_and {Γ : LangS} (h : ClosedS Γ opAnd) {m : ℕ} (t : Fin m → Bool) :
    Reach Γ (↑(andBase m) : Set (Fin m → Bool)) t := by
  refine reach_all_of_step _ false (Reach.base (by simp [andBase])) (fun t i hi ht' => ?_) t
  have e : t = colApply opAnd ![Function.update t i true, coUnitC i] := by
    funext j; by_cases hj : j = i
    · subst hj; simp [colApply, opAnd, coUnitC, hi]
    · simp [colApply, opAnd, coUnitC, hj, Function.update_of_ne hj]
  rw [e]
  refine Reach.op _ _ h opAnd_merges (fun k => ?_)
  fin_cases k
  · simpa using ht'
  · exact Reach.base (by simp [andBase])

/-- OR (closed in Γ): t with a 1 at i is the OR of t with that bit set to 0 and the unit at i. -/
theorem reach_or {Γ : LangS} (h : ClosedS Γ opOr) {m : ℕ} (t : Fin m → Bool) :
    Reach Γ (↑(orBase m) : Set (Fin m → Bool)) t := by
  refine reach_all_of_step _ true (Reach.base (by simp [orBase])) (fun t i hi ht' => ?_) t
  have e : t = colApply opOr ![Function.update t i false, unitC i] := by
    funext j; by_cases hj : j = i
    · subst hj; simp [colApply, opOr, unitC, hi]
    · simp [colApply, opOr, unitC, hj, Function.update_of_ne hj]
  rw [e]
  refine Reach.op _ _ h opOr_merges (fun k => ?_)
  fin_cases k
  · simpa using ht'
  · exact Reach.base (by simp [orBase])

/-- x⊕y⊕z (closed in Γ): t with a 1 at i is (t with that bit 0) ⊕ (unit at i) ⊕ (all-false). -/
theorem reach_min {Γ : LangS} (h : ClosedS Γ opMin) {m : ℕ} (t : Fin m → Bool) :
    Reach Γ (↑(orBase m) : Set (Fin m → Bool)) t := by
  refine reach_all_of_step _ true (Reach.base (by simp [orBase])) (fun t i hi ht' => ?_) t
  have e : t = colApply opMin ![Function.update t i false, unitC i, fun _ => false] := by
    funext j; by_cases hj : j = i
    · subst hj; simp [colApply, opMin, unitC, hi]
    · simp [colApply, opMin, unitC, hj, Function.update_of_ne hj]
  rw [e]
  refine Reach.op _ _ h opMin_merges (fun k => ?_)
  fin_cases k
  · simpa using ht'
  · exact Reach.base (by simp [orBase])
  · exact Reach.base (by simp [orBase])

/-- majority (closed in Γ): t with a 1 at i is maj(t with that bit 0, unit at i, all-true). -/
theorem reach_maj {Γ : LangS} (h : ClosedS Γ opMaj) {m : ℕ} (t : Fin m → Bool) :
    Reach Γ (↑(majBase m) : Set (Fin m → Bool)) t := by
  refine reach_all_of_step _ true (Reach.base (by simp [majBase, orBase])) (fun t i hi ht' => ?_) t
  have e : t = colApply opMaj ![Function.update t i false, unitC i, fun _ => true] := by
    funext j; by_cases hj : j = i
    · subst hj; simp [colApply, opMaj, unitC, hi]
    · simp [colApply, opMaj, unitC, hj, Function.update_of_ne hj]
  rw [e]
  refine Reach.op _ _ h opMaj_merges (fun k => ?_)
  fin_cases k
  · simpa using ht'
  · exact Reach.base (by simp [majBase, orBase])
  · exact Reach.base (by simp [majBase])

/-! ### the amount at a concrete datum: cells of a candidate (rule 1.1: m + 1), kept candidates, rounds -/

/-- an assignment of m variables, extended to ℕ along a variable list. -/
def extendL (l : List ℕ) {m : ℕ} (t : Fin m → Bool) (v : ℕ) : Bool :=
  if h : l.idxOf v < m then t ⟨_, h⟩ else false

theorem satisfiable_iff_extendL (φ : CNF ℕ) {m : ℕ} (hm : m = varC φ) :
    φ.Satisfiable ↔ ∃ t : Fin m → Bool, φ.eval (extendL φ.vars.dedup t) = true := by
  subst hm; exact satisfiable_iff_space φ

open Classical in
/-- the target's matrix at candidate t of datum x: one bit. -/
noncomputable def verdict (x : ℕ) (t : Fin (varCount x) → Bool) : Bool :=
  match decode (α := List Bool) x with
  | some w => if isEncCNF w then (decCNF.decode w).eval (extendL (decCNF.decode w).vars.dedup t) else false
  | none => false

/-- (a) σ_SAT's predicate at x is exactly: some candidate of {0,1}^m has verdict 1. -/
theorem satNat_iff_verdict (x : ℕ) : SatNat x ↔ ∃ t : Fin (varCount x) → Bool, verdict x t = true := by
  rcases hx : decode (α := List Bool) x with _ | w
  · simp [SatNat, verdict, hx]
  · by_cases hw : isEncCNF w
    · have hv : varCount x = varC (decCNF.decode w) := by simp [varCount, hx, hw]
      have := satisfiable_iff_extendL (decCNF.decode w) hv
      simp only [SatNat, hx, satBits, hw, true_and, verdict, if_true]
      exact this
    · simp [SatNat, hx, satBits, hw, verdict]

/-- rule 1.1 on the verdict of a candidate: its cells (cslib encoding of a bit). -/
noncomputable def verdictCells (x : ℕ) (t : Fin (varCount x) → Bool) : ℕ := (Encoding.encBool (verdict x t)).length

/-- one verdict is one 1-bit cell. -/
theorem verdictCells_eq_one (x : ℕ) (t : Fin (varCount x) → Bool) : verdictCells x t = 1 := by
  simp [verdictCells, Encoding.encBool]

/-- rule 1.1 on the candidate itself: the element t of {0,1}^m written out, bit by bit, each bit in its cslib
  encoding (`encBool`, one 1-bit cell). -/
def candCells {m : ℕ} (t : Fin m → Bool) : ℕ := ((List.ofFn t).map Encoding.encBool).flatten.length

/-- a candidate of {0,1}^m written out is m cells. -/
theorem candCells_eq {m : ℕ} (t : Fin m → Bool) : candCells t = m := by
  simp [candCells, Encoding.encBool, List.length_flatten, Function.comp_def]

/-- rule 1.1 on one candidate of datum x: its own cells and its verdict cell (the candidate written out plus the 1-bit verdict, as cslib
  encodes them: `candTotalCells_official` in Audit/CandidateCells.lean; clause checks are not counted). -/
noncomputable def candTotalCells (x : ℕ) (t : Fin (varCount x) → Bool) : ℕ := candCells t + verdictCells x t

/-- one candidate is m + 1 cells (from `candCells_eq` and `verdictCells_eq_one`). -/
theorem candTotalCells_eq (x : ℕ) (t : Fin (varCount x) → Bool) : candTotalCells x t = varCount x + 1 := by
  rw [candTotalCells, candCells_eq, verdictCells_eq_one]

/-- the candidates of {0,1}^m that remain once the environment's operations act: a least set to read so that, at
  every instance built from Γ, what the operations give from it settles the target as all of {0,1}^m does. -/
noncomputable def keptCands (Γ : LangS) (m : ℕ) : Finset (Fin m → Bool) := minCover Γ Finset.univ

/-- round 0 reads the remaining candidates; round i+1 reads what remains of round i's candidates. -/
noncomputable def roundCands (Γ : LangS) (m : ℕ) : ℕ → Finset (Fin m → Bool)
  | 0 => keptCands Γ m
  | i + 1 => minCover Γ (roundCands Γ m i)

/-- rule 1.1 on round i: one step per cell of the candidates it reads (each candidate's own cells and its verdict
  cell). -/
noncomputable def roundCells (Γ : LangS) (x i : ℕ) : ℕ := ∑ t ∈ roundCands Γ (varCount x) i, candTotalCells x t

/-- the least number of candidates that settle the target ∃x in Γ, the
  minimum over every settling set. -/
noncomputable def settleCard (Γ : LangS) (m : ℕ) : ℕ :=
  sInf {n | ∃ R : Finset (Fin m → Bool), SettlesAt Γ R ∧ R.card = n}

/-- the task's cells at datum x, the minimum over every settling candidate set R of the cells of reading R (rule
  1.1: each candidate's own cells and its verdict cell, `candTotalCells`). -/
noncomputable def taskCells (Γ : LangS) (x : ℕ) : ℕ :=
  sInf {c | ∃ R : Finset (Fin (varCount x) → Bool), SettlesAt Γ R ∧ c = ∑ t ∈ R, candTotalCells x t}

/-- the first step: the task's cells (the minimum over settling sets). -/
noncomputable def firstSteps (Γ : LangS) (x : ℕ) : ℕ := taskCells Γ x

/-- (d) every round reads the same candidates as round 0 (from `minCover_idem`, in every environment). -/
theorem roundCands_same (Γ : LangS) (m i : ℕ) : roundCands Γ m i = keptCands Γ m := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [roundCands, ih, keptCands, minCover_idem]

theorem kept_settlesAt (Γ : LangS) (m : ℕ) : SettlesAt Γ (keptCands Γ m) :=
  (coversSet_univ_iff Γ _).1 (minCover_spec Γ Finset.univ).1

/-- every settling set is at least as large as keptCands. -/
theorem kept_card_le_settling (Γ : LangS) {m : ℕ} {B : Finset (Fin m → Bool)} (h : SettlesAt Γ B) :
    (keptCands Γ m).card ≤ B.card :=
  coverCard_le Γ ((coversSet_univ_iff Γ B).2 h)

/-- the least settling size is keptCands' size. -/
theorem settleCard_eq (Γ : LangS) (m : ℕ) : settleCard Γ m = (keptCands Γ m).card := by
  have hk : (keptCands Γ m).card ∈ {n | ∃ R : Finset (Fin m → Bool), SettlesAt Γ R ∧ R.card = n} :=
    ⟨_, kept_settlesAt Γ m, rfl⟩
  unfold settleCard
  apply le_antisymm
  · exact Nat.sInf_le hk
  · apply le_csInf ⟨_, hk⟩
    rintro _ ⟨R, hR, rfl⟩; exact kept_card_le_settling Γ hR

theorem sum_candTotalCells (x : ℕ) (R : Finset (Fin (varCount x) → Bool)) :
    ∑ t ∈ R, candTotalCells x t = (varCount x + 1) * R.card := by
  simp [candTotalCells_eq, mul_comm]

/-- (1) the task's cells (minimum over settling sets) are (m+1)·(least settling size). -/
theorem taskCells_eq (Γ : LangS) (x : ℕ) : taskCells Γ x = (varCount x + 1) * settleCard Γ (varCount x) := by
  rw [settleCard_eq]
  have hk : (varCount x + 1) * (keptCands Γ (varCount x)).card ∈ {c | ∃ R : Finset (Fin (varCount x) → Bool),
      SettlesAt Γ R ∧ c = ∑ t ∈ R, candTotalCells x t} :=
    ⟨keptCands Γ (varCount x), kept_settlesAt Γ _, (sum_candTotalCells x _).symm⟩
  unfold taskCells
  apply le_antisymm
  · exact Nat.sInf_le hk
  · apply le_csInf ⟨_, hk⟩
    rintro _ ⟨R, hR, rfl⟩
    rw [sum_candTotalCells]; exact Nat.mul_le_mul_left _ (kept_card_le_settling Γ hR)


/-- STAGE 2, the instance-level link: at every instance built from Γ, reading the remaining candidates and
  applying Γ's operations gives a solution exactly when the instance has one. So reading them settles that instance's
  target ∃x; the solution obtained is a solution (`clo_sol`: the operations map solutions to solutions). -/
theorem kept_settles (Γ : LangS) {m : ℕ} (cs : List (Cons m)) (hI : InstOf Γ cs) :
    (∃ t, t ∈ solSet cs) ↔ ∃ t, Clo Γ (↑(keptCands Γ m) : Set (Fin m → Bool)) t ∧ t ∈ solSet cs := by
  constructor
  · rintro ⟨t, ht⟩
    exact (minCover_spec Γ Finset.univ).1.2 cs hI ⟨t, Clo.base (by simp), ht⟩
  · rintro ⟨t, -, ht⟩
    exact ⟨t, ht⟩

/-- the same at every round (each round reads the same candidates, `roundCands_same`). -/
theorem round_settles (Γ : LangS) {m : ℕ} (i : ℕ) (cs : List (Cons m)) (hI : InstOf Γ cs) :
    (∃ t, t ∈ solSet cs) ↔ ∃ t, Clo Γ (↑(roundCands Γ m i) : Set (Fin m → Bool)) t ∧ t ∈ solSet cs := by
  rw [roundCands_same]; exact kept_settles Γ cs hI

/-- every single candidate is the solution set of some instance built from Γ. -/
def PointsSolvable (Γ : LangS) : Prop :=
  ∀ (m : ℕ) (t : Fin m → Bool), ∃ cs : List (Cons m), InstOf Γ cs ∧ ∀ u, u ∈ solSet cs ↔ u = t

/-- (b)(c) only projections, and every candidate is an instance's only solution: the whole {0,1}^m remains. -/
theorem keptCands_of_points {Γ : LangS} (hO : OnlyProjectionsS Γ) (hP : PointsSolvable Γ) (m : ℕ) :
    keptCands Γ m = Finset.univ := by
  refine Finset.eq_univ_of_forall fun t => ?_
  obtain ⟨cs, hI, hS⟩ := hP m t
  have hs := (minCover_spec Γ (Finset.univ : Finset (Fin m → Bool))).1
  obtain ⟨u, hu, hus⟩ := hs.2 cs hI ⟨t, Clo.base (by simp), (hS t).2 rfl⟩
  rw [(hS u).1 hus] at hu
  exact Finset.mem_coe.1 (clo_only hO hu)

/-- what remains is bounded by any read-set from which the operations give all of {0,1}^m. -/
theorem keptCands_card_le {Γ : LangS} {m : ℕ} (B : Finset (Fin m → Bool))
    (h : ∀ t, Reach Γ (↑B : Set (Fin m → Bool)) t) : (keptCands Γ m).card ≤ B.card :=
  coverCard_le Γ ⟨Finset.subset_univ _, fun _ _ ⟨t, _, ht⟩ => ⟨t, clo_of_reach (h t), ht⟩⟩

/-- per operation, from what it does: AND or OR or x⊕y⊕z leaves at most m + 1 candidates, majority at most m + 2. -/
theorem kept_and {Γ : LangS} (h : ClosedS Γ opAnd) (m : ℕ) : (keptCands Γ m).card ≤ m + 1 :=
  le_trans (keptCands_card_le _ (reach_and h)) (card_andBase m)
theorem kept_or {Γ : LangS} (h : ClosedS Γ opOr) (m : ℕ) : (keptCands Γ m).card ≤ m + 1 :=
  le_trans (keptCands_card_le _ (reach_or h)) (card_orBase m)
theorem kept_min {Γ : LangS} (h : ClosedS Γ opMin) (m : ℕ) : (keptCands Γ m).card ≤ m + 1 :=
  le_trans (keptCands_card_le _ (reach_min h)) (card_orBase m)
theorem kept_maj {Γ : LangS} (h : ClosedS Γ opMaj) (m : ℕ) : (keptCands Γ m).card ≤ m + 2 :=
  le_trans (keptCands_card_le _ (reach_maj h)) (card_majBase m)

/-- without a constant operation at least one candidate remains (the empty instance has every candidate as a
  solution; from nothing the operations give nothing). -/
theorem kept_nonempty {Γ : LangS} (hΓ : ∀ f : (Fin 0 → Bool) → Bool, ¬ ClosedS Γ f) (m : ℕ) :
    (keptCands Γ m).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  have hs := (minCover_spec Γ (Finset.univ : Finset (Fin m → Bool))).1
  obtain ⟨t, ht, -⟩ := hs.2 [] (fun _ h => absurd h List.not_mem_nil)
    ⟨fun _ => false, Clo.base (by simp), fun _ h => absurd h List.not_mem_nil⟩
  change Clo Γ (↑(keptCands Γ m) : Set (Fin m → Bool)) t at ht
  rw [he, Finset.coe_empty] at ht
  exact clo_empty hΓ ht

/-- exponentially many candidates remain: 2^m ≤ 2·|kept| + 2 at every m. -/
def ExpKept (Γ : LangS) : Prop := ∀ m : ℕ, 2 ^ m ≤ 2 * settleCard Γ m + 2

theorem expKept_of_univ {Γ : LangS} (h : ∀ m, keptCands Γ m = Finset.univ) : ExpKept Γ := fun m => by
  rw [settleCard_eq, h]; simp; omega

/-- m + 1 steps per candidate, derived from rule 1.1 (`candTotalCells_eq`). -/
theorem roundCells_eq_card (Γ : LangS) (x i : ℕ) :
    roundCells Γ x i = (varCount x + 1) * (roundCands Γ (varCount x) i).card := by
  simp [roundCells, candTotalCells_eq, mul_comm]

theorem firstSteps_eq_card (Γ : LangS) (x : ℕ) :
    firstSteps Γ x = (varCount x + 1) * (keptCands Γ (varCount x)).card := by
  unfold firstSteps; rw [taskCells_eq, settleCard_eq]

/-- round 0 reads the task's cells. -/
theorem roundCells_zero (Γ : LangS) (x : ℕ) : roundCells Γ x 0 = firstSteps Γ x := by
  rw [roundCells_eq_card, firstSteps_eq_card]; rfl

/-- every round's cells depend only on the least settling size. -/
theorem roundCells_settle (Γ : LangS) (x i : ℕ) :
    roundCells Γ x i = (varCount x + 1) * settleCard Γ (varCount x) := by
  rw [roundCells_eq_card, roundCands_same, settleCard_eq]

/-- (c) a datum where the whole space remains: the first step faces (m+1)·2^m cells. -/
theorem firstSteps_of_univ {Γ : LangS} (h : ∀ m, keptCands Γ m = Finset.univ) (x : ℕ) :
    firstSteps Γ x = (varCount x + 1) * 2 ^ varCount x := by
  rw [firstSteps_eq_card, h]; simp

/-- a width-3 clause with one sign repeated, on one variable written three times, says that variable has that value. -/
theorem clauseRel3_const (a b : Bool) : clauseRel (w := 3) (fun _ => b) (fun _ => a) = (a == b) := by
  cases a <;> cases b <;> decide

theorem cl3_mem (b : Bool) :
    (⟨3, clauseRel (fun _ : Fin 3 => b)⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ threeSATLang := by
  unfold threeSATLang
  cases b
  · refine List.mem_map.2 ⟨0, List.mem_finRange _, ?_⟩
    have : (![(0 : Fin 8).val.testBit 0, (0 : Fin 8).val.testBit 1, (0 : Fin 8).val.testBit 2] : Fin 3 → Bool) =
        fun _ => false := by funext j; fin_cases j <;> decide
    rw [this]
  · refine List.mem_map.2 ⟨7, List.mem_finRange _, ?_⟩
    have : (![(7 : Fin 8).val.testBit 0, (7 : Fin 8).val.testBit 1, (7 : Fin 8).val.testBit 2] : Fin 3 → Bool) =
        fun _ => true := by funext j; fin_cases j <;> decide
    rw [this]

/-- in 3-SAT's environment every candidate t is the only solution of an instance: x_j = t_j for each j, each written
  as the 3-clause (x_j ∨ x_j ∨ x_j) or (¬x_j ∨ ¬x_j ∨ ¬x_j). -/
theorem envOfSat_points : PointsSolvable envOfSat := by
  intro m t
  refine ⟨(List.finRange m).map fun j => ⟨3, clauseRel (fun _ => t j), fun _ => j⟩, ?_, ?_⟩
  · intro c hc
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
    exact threeSAT_sub_envOfSat (cl3_mem (t j))
  · intro u
    constructor
    · intro hu
      funext j
      have := hu _ (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩)
      simpa [clauseRel3_const] using this
    · rintro rfl c hc
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
      simp [clauseRel3_const]

/-- (b) 3-SAT: only projections (`envOfSat_only`) and every candidate an instance's only solution: all of {0,1}^m
  remains. -/
theorem keptCands_envOfSat (m : ℕ) : keptCands envOfSat m = Finset.univ :=
  keptCands_of_points envOfSat_only envOfSat_points m

theorem envOfSat_expKept : ExpKept envOfSat := expKept_of_univ keptCands_envOfSat

theorem firstSteps_envOfSat (x : ℕ) : firstSteps envOfSat x = (varCount x + 1) * 2 ^ varCount x :=
  firstSteps_of_univ keptCands_envOfSat x

/-- the language of all relations: only projections, and x_j = t_j is one of its relations. -/
theorem univ_points : PointsSolvable (Set.univ : LangS) := by
  intro m t
  refine ⟨(List.finRange m).map fun j => ⟨1, fun s => s 0 == t j, fun _ => j⟩, fun _ _ => Set.mem_univ _, ?_⟩
  intro u
  constructor
  · intro hu
    funext j
    have := hu _ (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩)
    simpa using this
  · rintro rfl c hc
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
    simp

theorem firstSteps_le (Γ : LangS) (x : ℕ) : firstSteps Γ x ≤ (varCount x + 1) * 2 ^ varCount x := by
  rw [firstSteps_eq_card]
  exact Nat.mul_le_mul_left _ (le_trans (Finset.card_le_univ _) (by simp))

/-- some fixed k puts (n+1)(n+2) within n^k+k at every n, and then every larger k does (the witness is inside the
  proof; it is not a premise of anything). -/
theorem exists_k_quad : ∃ k₀, ∀ k n : ℕ, k₀ ≤ k → (n + 1) * (n + 2) ≤ n ^ k + k := by
  refine ⟨6, fun k n hk => ?_⟩
  rcases n with _ | _ | n
  · rw [zero_pow (by omega)]; omega
  · simp; omega
  · have h1 : (n + 2) ^ 6 ≤ (n + 2) ^ k := Nat.pow_le_pow_right (by omega) hk
    have h2 : 2 ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h3 : (n + 2) ^ 6 = (n + 2) ^ 4 * (n + 2) ^ 2 := by ring
    have h4 : 16 * (n + 2) ^ 2 ≤ (n + 2) ^ 6 := by rw [h3]; exact Nat.mul_le_mul_right _ (by simpa using h2)
    have h5 : (n + 3) * (n + 4) ≤ 16 * (n + 2) ^ 2 := by nlinarith
    show (n + 2 + 1) * (n + 2 + 2) ≤ (n + 2) ^ k + k
    have : (n + 2 + 1) * (n + 2 + 2) = (n + 3) * (n + 4) := by ring
    omega

/-- n^k + k is monotone in k (n = 0 included: 0^0+0 = 1, 0^k+k = k for k ≥ 1). -/
theorem polyBound_mono (x : ℕ) {k k' : ℕ} (h : k ≤ k') : polyBound x k ≤ polyBound x k' := by
  unfold polyBound
  rcases Nat.eq_zero_or_pos (inputLen x) with h0 | h0
  · rw [h0]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases Nat.eq_zero_or_pos k' with rfl | hk' <;> simp_all; omega
    · rw [zero_pow (by omega), zero_pow (by omega)]; omega
  · have := Nat.pow_le_pow_right h0 h; omega

/-- (e) at most m + 2 remaining candidates: some fixed k (and every larger one) puts the first step's (m+1)·(m+2)
  cells within n^k+k at every datum. -/
theorem firstSteps_fit {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ x, firstSteps Γ x ≤ polyBound x k := by
  obtain ⟨k₀, hk₀⟩ := exists_k_quad
  refine ⟨k₀, fun k hk x => ?_⟩
  rw [firstSteps_eq_card]
  have hm := varCount_le_inputLen x
  have := hk₀ k (inputLen x) hk
  have h2 := hΓ (varCount x)
  calc (varCount x + 1) * (keptCands Γ (varCount x)).card ≤ (inputLen x + 1) * (inputLen x + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ ≤ polyBound x k := by simpa [polyBound] using this

/-! ### the loss at a concrete datum, the second compression, the rounds -/

/-- the loss of round i at datum f: the part of round i's cells not put within n^k+k. -/
noncomputable def lossAt (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  roundCells Γ (xa f) i - stepU xa kb f

/-- the loss at datum f: what of the first step is not put within n^k+k. -/
noncomputable def lossD (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) : ℕ := lossAt Γ xa kb f 0

open Classical in
/-- rule 1.1 on rule 1.2's rounds at datum f: round i+1 is entered while every loss so far is nonempty; it takes one
  step per cell of its loss. -/
noncomputable def roundStepsM (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if (∀ j ≤ i, lossAt Γ xa kb f j ≠ 0) then lossAt Γ xa kb f (i + 1) else 0

/-- the step count at datum f: the first step's cells put within the limit, plus every round entered. -/
noncomputable def fitCountM (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) : ℕ∞ :=
  ((firstSteps Γ (xa f) - lossD Γ xa kb f : ℕ) : ℕ∞) +
    ⨆ M : ℕ, ((∑ i ∈ Finset.range M, roundStepsM Γ xa kb f i : ℕ) : ℕ∞)

/-- rule 1.3 at every datum (k = kb f, fixed once): the step's own count and the fitting process are within n^k+k. -/
def FitRuleM (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ f, c f ≤ stepU xa kb f ∧ fitCountM Γ xa kb f ≤ (stepU xa kb f : ℕ∞)

theorem lossD_eq_zero_iff (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) :
    lossD Γ xa kb f = 0 ↔ firstSteps Γ (xa f) ≤ stepU xa kb f := by
  unfold lossD lossAt; rw [roundCells_zero]; omega

/-- (c) in 3-SAT's environment the loss at a datum is (m+1)·2^m − (n^k+k). -/
theorem lossD_envOfSat (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) :
    lossD envOfSat xa kb f = (varCount (xa f) + 1) * 2 ^ varCount (xa f) - stepU xa kb f := by
  have := firstSteps_envOfSat (xa f)
  unfold lossD lossAt; rw [roundCells_zero, this]

/-- (d) every round reads the same loss as round 0 (from `roundCands_same`, in every environment). -/
theorem lossAt_same (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ) :
    lossAt Γ xa kb f i = lossD Γ xa kb f := by
  unfold lossD lossAt; rw [roundCells_eq_card, roundCells_eq_card, roundCands_same, roundCands_same]

/-- round 1 of the second compression is entered exactly when the loss is nonempty. -/
theorem round_entered_iff (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) :
    (∀ j ≤ 0, lossAt Γ xa kb f j ≠ 0) ↔ lossD Γ xa kb f ≠ 0 := by
  constructor
  · intro h; exact h 0 le_rfl
  · intro h j hj; rw [Nat.le_zero.1 hj]; exact h

theorem fitCountM_of_steps_zero {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ}
    (h : ∀ i, roundStepsM Γ xa kb f i = 0) :
    fitCountM Γ xa kb f = ((firstSteps Γ (xa f) - lossD Γ xa kb f : ℕ) : ℕ∞) := by
  unfold fitCountM; simp [h]

/-- S4 at a datum: an empty loss means no round is entered; the count is the first step's cells. -/
theorem fitCountM_loss_zero {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ} (h : lossD Γ xa kb f = 0) :
    fitCountM Γ xa kb f = (firstSteps Γ (xa f) : ℕ∞) := by
  rw [fitCountM_of_steps_zero (fun i => by
    unfold roundStepsM
    rw [if_neg (fun hall => hall 0 (Nat.zero_le _) h)]), h]; simp

/-- (d) the loss is nonempty: every round is entered and reads the same loss; the count is no natural number (no last
  round). -/
theorem fitCountM_top {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ}
    (h : lossD Γ xa kb f ≠ 0) : fitCountM Γ xa kb f = ⊤ := by
  have hs : ∀ i, roundStepsM Γ xa kb f i = lossD Γ xa kb f := fun i => by
    unfold roundStepsM
    rw [if_pos (fun j _ => by rw [lossAt_same]; exact h), lossAt_same]
  by_contra hne
  obtain ⟨B, hB⟩ := WithTop.ne_top_iff_exists.1 hne
  have h1 : ((∑ i ∈ Finset.range (B + 1), roundStepsM Γ xa kb f i : ℕ) : ℕ∞) ≤ fitCountM Γ xa kb f :=
    le_trans (le_iSup (fun M : ℕ => ((∑ i ∈ Finset.range M, roundStepsM Γ xa kb f i : ℕ) : ℕ∞)) (B + 1))
      le_add_self
  rw [← hB] at h1
  simp only [hs, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have h3 : (B + 1) * lossD Γ xa kb f ≤ B := Nat.cast_le.1 h1
  have : 1 ≤ lossD Γ xa kb f := Nat.one_le_iff_ne_zero.2 h
  nlinarith

/-- Computation completed, derived (not in the definition): the rules hold exactly when the step's own count fits and the loss is
  empty at every datum. -/
theorem fitRuleM_iff (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ) :
    FitRuleM Γ xa kb c ↔ ∀ f, c f ≤ stepU xa kb f ∧ lossD Γ xa kb f = 0 := by
  constructor
  · intro hR f
    refine ⟨(hR f).1, ?_⟩
    by_contra hne
    have := (hR f).2; rw [fitCountM_top hne] at this; exact absurd this (by simp)
  · intro h f
    refine ⟨(h f).1, ?_⟩
    rw [fitCountM_loss_zero (h f).2]
    exact_mod_cast (lossD_eq_zero_iff _ _ _ _).1 (h f).2

/-- S4 (theorem): at a single concrete datum x, in any environment, some k puts the first step within n^k+k: the
  loss is empty and computation completion holds. -/
theorem small_datum_done (Γ : LangS) (x c : ℕ) :
    ∃ k, FitRuleM Γ (fun _ => x) (fun _ => k) (fun _ => c) := by
  refine ⟨(varCount x + 1) * 2 ^ varCount x + c, (fitRuleM_iff _ _ _ _).2 fun f => ?_⟩
  have hU : (varCount x + 1) * 2 ^ varCount x + c ≤
      stepU (fun _ => x) (fun _ => (varCount x + 1) * 2 ^ varCount x + c) f := by
    simp [stepU, polyBound]
  exact ⟨le_trans (Nat.le_add_left _ _) hU, (lossD_eq_zero_iff _ _ _ _).2
    (le_trans (firstSteps_le Γ x) (le_trans (Nat.le_add_right _ _) hU))⟩

/-- S4 at n = 1, every k (k = 0 included): m = 0 there, one candidate (the empty assignment, 0 cells) and its
  verdict cell: 1 cell, and n^k+k = 1+k ≥ 1; the loss is
  empty and the count is a natural number. -/
theorem n_one_done (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (hn : inputLen (xa f) = 1) :
    lossD Γ xa kb f = 0 ∧ fitCountM Γ xa kb f ≠ ⊤ := by
  have hm : varCount (xa f) = 0 := varCount_eq_zero_of_inputLen_le_one _ hn.le
  have hkept : firstSteps Γ (xa f) ≤ 1 := by
    have := firstSteps_le Γ (xa f); rw [hm] at this; simpa using this
  have hU : 1 ≤ stepU xa kb f := by simp only [stepU, polyBound, hn, one_pow]; omega
  have h0 : lossD Γ xa kb f = 0 := (lossD_eq_zero_iff _ _ _ _).2 (le_trans hkept hU)
  exact ⟨h0, by rw [fitCountM_loss_zero h0]; simp⟩

/-- (c) a nonempty loss: the first step alone is not within n^k+k and round 1 of the second compression is entered;
  round 0 of the second compression reads exactly the loss. -/
theorem loss_requires_second {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ} (h : lossD Γ xa kb f ≠ 0) :
    stepU xa kb f < firstSteps Γ (xa f) ∧ (∀ j ≤ 0, lossAt Γ xa kb f j ≠ 0) ∧ lossAt Γ xa kb f 0 = lossD Γ xa kb f :=
  ⟨by have := (lossD_eq_zero_iff Γ xa kb f).not.1 h; omega, (round_entered_iff _ _ _ _).2 h, rfl⟩

/-- ONE SOURCE for both round theorems (item 4): from `ImageAmong Γ` (for 3-SAT: `envOfSat_image_among`, i.e.
  `pol_threeSAT_proj`), (i) every round reads the same loss and (ii) every round carries the same task. -/
theorem rounds_same_of_among {Γ : LangS} (h : ImageAmong Γ) :
    (∀ (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ), lossAt Γ xa kb f i = lossD Γ xa kb f) ∧
    (∀ (n : ℕ) (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ),
      RoundTaskOpen Γ G S xa kb (i + 1) ↔ RoundTaskOpen Γ G S xa kb i) :=
  ⟨fun xa kb f i => lossAt_same Γ xa kb f i,
   fun _ G S xa kb i => roundTask_same_of_among h G S xa kb i⟩

/-! ### 5. the step's data reaches every datum at its fixed k; blocking; the two ends -/

/-- the step's data, at its fixed k, takes every natural number as datum (a property of the step, proved below for
  both end steps). -/
def FullRange (xa kb : (ℕ → ℕ) → ℕ) : Prop := ∀ (g : ℕ → ℕ) (x : ℕ), ∃ f, kb f = kb g ∧ xa f = x

theorem fullRange_target (k0 : SyntacticTerm ℒₒᵣ) : FullRange (targetData k0).1 (targetData k0).2.1 := by
  intro g x
  refine ⟨Function.update g 0 x, ?_, by simp [targetData]⟩
  simp only [targetData]
  congr 1

theorem fullRange_exs (m : ℕ) (k0 τ : SyntacticTerm ℒₒᵣ) (hk : m ∉ k0.freeVariables) :
    FullRange (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 := by
  have hkb : ∀ (g : ℕ → ℕ) (x : ℕ) (e e' : Fin 1 → ℕ),
      Semiterm.val (s := Arithmetic.standardModel ℕ) e (Function.update g m x) (Rew.bShift k0) =
        Semiterm.val (s := Arithmetic.standardModel ℕ) e' g (Rew.bShift k0) := by
    intro g x e e'
    rw [Semiterm.val_bShift', Semiterm.val_bShift']
    rw [show (fun i : Fin 0 => e i.succ) = (fun i => e' i.succ) from funext (fun i => i.elim0)]
    apply Semiterm.val_eq_of_funEqOn
    intro i hi
    have : i ≠ m := fun h => hk (h ▸ hi)
    simp [Function.update, this]
  intro g x
  refine ⟨Function.update g m x, ?_, by simp [exsData]⟩
  simp only [exsData]; exact hkb g x _ _

/-- (c) at the step's fixed k there is a datum (m as large as wished) with a nonempty loss when exponentially many
  candidates remain. -/
theorem loss_nonempty_at {Γ : LangS} (hΓ : ExpKept Γ) {xa kb : (ℕ → ℕ) → ℕ} (h : FullRange xa kb)
    (g : ℕ → ℕ) (M : ℕ) : ∃ f, kb f = kb g ∧ M ≤ varCount (xa f) ∧ lossD Γ xa kb f ≠ 0 := by
  obtain ⟨x, hM, hx⟩ := exists_datum_past (kb g + 2) (max M 1)
  obtain ⟨f, hk, rfl⟩ := h g x
  refine ⟨f, hk, le_trans (le_max_left _ _) hM, ?_⟩
  rw [lossD, lossAt, roundCells_zero, firstSteps_eq_card]
  have h1 : 1 ≤ varCount (xa f) := le_trans (le_max_right _ _) hM
  have hn : 1 ≤ inputLen (xa f) := le_trans h1 (varCount_le_inputLen _)
  have hE := hΓ (varCount (xa f))
  rw [settleCard_eq] at hE
  have hP : polyBound (xa f) (kb g) + 2 ≤ polyBound (xa f) (kb g + 2) := by
    unfold polyBound; have := Nat.pow_le_pow_right hn (Nat.le_add_right (kb g) 2); omega
  have hm : 2 * (keptCands Γ (varCount (xa f))).card ≤
      (varCount (xa f) + 1) * (keptCands Γ (varCount (xa f))).card := Nat.mul_le_mul_right _ (by omega)
  unfold stepU; rw [hk]; omega

/-- blocking: exponentially many candidates remain and every datum is reached at the fixed k ⇒ the rules are not
  met. -/
theorem fitRuleM_none {Γ : LangS} (hΓ : ExpKept Γ) {xa kb : (ℕ → ℕ) → ℕ} (h : FullRange xa kb)
    (c : (ℕ → ℕ) → ℕ) : ¬ FitRuleM Γ xa kb c := by
  intro hR
  obtain ⟨f, -, -, hf⟩ := loss_nonempty_at hΓ h (fun _ => 0) 0
  exact hf (((fitRuleM_iff _ _ _ _).1 hR f).2)

/-- (e) at most m + 2 remaining candidates: from some fixed k on, the rules reduce to the step's own count. -/
theorem fitRuleM_of_bound {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) :
    ∃ k₀, ∀ {xa kb c : (ℕ → ℕ) → ℕ}, (∀ f, k₀ ≤ kb f) → (FitRuleM Γ xa kb c ↔ meets xa kb c) := by
  obtain ⟨k₀, hk₀⟩ := firstSteps_fit hΓ
  refine ⟨k₀, fun {xa kb c} hk => ?_⟩
  rw [fitRuleM_iff]
  exact ⟨fun h f => (h f).1, fun h f => ⟨h f, (lossD_eq_zero_iff _ _ _ _).2 (hk₀ _ (hk f) _)⟩⟩

/-- at k = 0 (n^0+0 = 1): a datum with m ≥ 2 is blocked in every environment without a constant operation, since at
  least one candidate remains (`kept_nonempty`) and it alone is m + 1 ≥ 3 cells. -/
theorem fitRuleM_k_zero_blocked {Γ : LangS} (hΓ : ∀ f : (Fin 0 → Bool) → Bool, ¬ ClosedS Γ f)
    {xa kb c : (ℕ → ℕ) → ℕ} (h : ∃ f, kb f = 0 ∧ 2 ≤ varCount (xa f)) : ¬ FitRuleM Γ xa kb c := by
  intro hR
  obtain ⟨f, hk, hm⟩ := h
  have h0 := ((fitRuleM_iff _ _ _ _).1 hR f).2
  rw [lossD_eq_zero_iff, firstSteps_eq_card] at h0
  have hc := Finset.card_pos.2 (kept_nonempty hΓ (varCount (xa f)))
  have : stepU xa kb f = 1 := by simp [stepU, polyBound, hk]
  rw [this] at h0
  nlinarith

/-- n^k+k ≥ 1 at every datum and every k (k = 0 included: n^0+0 = 1). -/
theorem one_le_stepU (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) : 1 ≤ stepU xa kb f := by
  unfold stepU polyBound
  rcases Nat.eq_zero_or_pos (kb f) with h | h
  · rw [h]; simp
  · omega

/-- at one concrete datum x and one k: the rules hold exactly when the step's own count and the first step's
  (m+1)·2^m cells (3-SAT keeps all candidates) are within n^k+k. -/
theorem fitRuleM_envOfSat_const_iff (x k t : ℕ) :
    FitRuleM envOfSat (fun _ => x) (fun _ => k) (fun _ => t) ↔
      t ≤ polyBound x k ∧ (varCount x + 1) * 2 ^ varCount x ≤ polyBound x k := by
  rw [fitRuleM_iff]
  constructor
  · intro h
    have h0 := (h fun _ => 0).2
    rw [lossD_eq_zero_iff, firstSteps_envOfSat] at h0
    exact ⟨(h fun _ => 0).1, h0⟩
  · rintro ⟨ht, hm⟩ f
    refine ⟨ht, ?_⟩
    rw [lossD_eq_zero_iff, firstSteps_envOfSat]; exact hm

/-- a datum with n ≤ 1 (so m = 0): at every k, k = 0 included, the first step is one cell within n^k+k. -/
theorem fitRuleM_small_input (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ) (hn : ∀ f, inputLen (xa f) ≤ 1)
    (hc : meets xa kb c) : FitRuleM Γ xa kb c :=
  (fitRuleM_iff _ _ _ _).2 fun f => ⟨hc f, (lossD_eq_zero_iff _ _ _ _).2 (le_trans (firstSteps_le Γ (xa f))
    (by rw [varCount_eq_zero_of_inputLen_le_one _ (hn f)]; simpa using one_le_stepU xa kb f))⟩

/-! ### the target-negating step at the machine's own k. Clay 1.3: a machine fixes one k, which does not vary with n. The step is evaluated
  at such a fixed k: some k, constant in n, at which the first step of the target's data fits n^k+k at every datum,
  with the written t being n^k+k at that k.
-/

/-- the step meets the rules at a k fixed once (constant over every datum): Clay 1.3's ∃k. -/
def OwnKFit (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ k : ℕ, FitRuleM Γ xa (fun _ => k) (fun f => polyBound (xa f) k)

theorem ownKFit_iff (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFit Γ xa ↔ ∃ k : ℕ, ∀ f, firstSteps Γ (xa f) ≤ polyBound (xa f) k := by
  unfold OwnKFit
  simp only [fitRuleM_iff, lossD_eq_zero_iff, stepU, le_refl, true_and]

/-- monotone in the machine's k: meeting the rules at k gives every larger k (`polyBound_mono`). -/
theorem ownK_mono {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {k k' : ℕ} (h : k ≤ k')
    (hR : FitRuleM Γ xa (fun _ => k) (fun f => polyBound (xa f) k)) :
    FitRuleM Γ xa (fun _ => k') (fun f => polyBound (xa f) k') := by
  rw [fitRuleM_iff] at hR ⊢
  refine fun f => ⟨le_refl _, ?_⟩
  have := (lossD_eq_zero_iff _ _ _ _).1 (hR f).2
  exact (lossD_eq_zero_iff _ _ _ _).2 (le_trans this (polyBound_mono _ h))

/-- at most m + 2 remaining candidates: met at some fixed k. -/
theorem ownKFit_of_bound {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ) :
    OwnKFit Γ xa := by
  obtain ⟨k₀, hk₀⟩ := firstSteps_fit hΓ
  exact (ownKFit_iff Γ xa).2 ⟨k₀, fun f => hk₀ k₀ le_rfl _⟩

/-- exponentially many remaining candidates and data reaching every datum: at EVERY fixed k some datum (n as large
  as needed) has its first step past n^k+k, so no k fits. The blocking is at each fixed k, from the range of n. -/
theorem ownKFit_none {Γ : LangS} (hΓ : ExpKept Γ) {xa : (ℕ → ℕ) → ℕ} (h : ∀ x, ∃ f, xa f = x) :
    ¬ OwnKFit Γ xa := by
  rintro ⟨k, hR⟩
  exact fitRuleM_none hΓ (fun _ x => (h x).elim fun f hf => ⟨f, rfl, hf⟩) _ hR

theorem targetData_onto (k0 : SyntacticTerm ℒₒᵣ) : ∀ x, ∃ f, (targetData k0).1 f = x :=
  fun x => ⟨fun _ => x, by simp [targetData]⟩

/-- the delivery step's data take every natural number as datum (the datum is the value of the free variable m). -/
theorem exsData_onto (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) :
    ∀ x, ∃ f, (exsData &m k0 τ).1 f = x :=
  fun x => ⟨Function.update (fun _ => 0) m x, by simp [exsData]⟩

/-- the rules at both ends, each step evaluated at the machine's own fixed k (Clay 1.3).
  Both ends use the same fixed k.
-/
def ClayStepsRuleM (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ) : Prop :=
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m →
        ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          OwnKFit Γ (exsData &m (Rew.bShift (w 1)) τ).1) ∧
    (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → OwnKFit Γ (targetData (w 0)).1)

/-- derivable under the rules (the per-datum count above), in the environment read off σ_SAT. -/
def ClayDerivesRuleM (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRuleM envOfSat q.val

/-- (d)→ the two ends: neither σ_SAT nor ∼σ_SAT; only hCon. -/
theorem chainM (hCon : Entailment.Consistent 𝗣𝗔) :
    ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) := by
  constructor
  · rintro ⟨p, q, hE, -⟩
    obtain ⟨Δ, w, m, τ, h0, -, d, hd⟩ := deliveryStep_access hCon q.val q.property.1
    exact ownKFit_none envOfSat_expKept (exsData_onto m _ τ) (hE Δ w m τ h0 d hd)
  · rintro ⟨p, q, -, hT⟩
    obtain ⟨Δ, w, x, d, hd⟩ := descent_ne_target hCon q.val q.property.1
    exact ownKFit_none envOfSat_expKept (targetData_onto (w 0)) (hT Δ w x d hd)

theorem verumM : ClayDerivesRuleM ⊤ := by
  refine ⟨verumProof, ⟨verumProof, LK.Derivation.IsCutFree.verum, rfl⟩, ?_, ?_⟩
  · intro Δ w m τ _ d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this
  · intro Δ w x d h; have := isVerumStep_of_stepOf h rfl; simp [isVerumStep] at this


end RulesM
end PCNPStep2
