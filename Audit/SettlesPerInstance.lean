import Audit.DatumSettles
/-! SettlesAt: per instance, plus the same read set at every instance.

  Question: can chainH's cross-instance requirement (`SettlesAt`: one read set settles the target at every instance
  over the same m) be derived from the official facts — M and k fixed once for all inputs, the target σ_SAT and its
  environment the same for all inputs — together with what the environment supplies (`notSupplied_envOfSat`,
  `required_card_le_of_bound`)?

  What is proved:
  * the environment's structure is indeed cross-instance (`envSupplies_all_inst`, `envOfSat_supplies_nothing`): an
    operation of Γ carries solutions to solutions at every instance built from Γ; in 3-SAT it gives nothing new at
    every instance;
  * `SettlesAt` splits exactly into a per-instance part and one more condition, that the read set is the same at every
    instance over m (`settlesAt_iff_oblivious`);
  * the per-instance part together with every fact above is met by a single rule, the same for all inputs, reading at
    most one candidate per instance (`instRule_small`), also on the official cslib data with k = 1 fixed once
    (`selRule_fits`);
  * in 3-SAT's environment the gap is exactly that one condition: a read set the same for every instance over m is all
    2^m candidates, a read set allowed to depend on the instance needs at most 1 (`gap_envOfSat`); in 2-SAT's
    environment a read set the same for every instance needs at most m+2 (`oblivious_twoLangS`).
  So the cross-instance requirement is not derived from these facts; it is the condition that what is read depends on
  the input only through m.
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section SettlesPerInstance

/-! ### the environment's structure is cross-instance -/

/-- an operation of Γ carries solutions to solutions at every instance built from Γ. -/
theorem envSupplies_all_inst {Γ : LangS} {r : ℕ} {f : (Fin r → Bool) → Bool} (hf : ClosedS Γ f) {m : ℕ} :
    ∀ cs : List (Cons m), InstOf Γ cs → ∀ s : Fin r → Fin m → Bool, (∀ i, s i ∈ solSet cs) →
      colApply f s ∈ solSet cs :=
  fun _ hI _ hs => sol_closed hI hf hs

/-- in 3-SAT's environment the operations give nothing new, at every instance and from every set. -/
theorem envOfSat_supplies_nothing {m : ℕ} (B : Set (Fin m → Bool)) (t : Fin m → Bool) :
    Clo envOfSat B t ↔ t ∈ B :=
  ⟨clo_only envOfSat_only, Clo.base⟩

/-! ### SettlesAt = per instance + the same read set at every instance -/

/-- the target settled at one instance cs from the read set B (with what the environment's operations give). -/
def SettlesInst (Γ : LangS) {m : ℕ} (cs : List (Cons m)) (B : Finset (Fin m → Bool)) : Prop :=
  (∃ t, t ∈ solSet cs) → ∃ t, Clo Γ (↑B : Set (Fin m → Bool)) t ∧ t ∈ solSet cs

/-- a rule assigning a read set to each instance over m settles the target at every instance and its read set is
  the same at every instance, exactly when that common set meets `SettlesAt`. -/
theorem settlesAt_iff_oblivious (Γ : LangS) {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool)) :
    ((∀ cs, InstOf Γ cs → SettlesInst Γ cs (sel cs)) ∧ ∀ cs cs', sel cs = sel cs') ↔
      (SettlesAt Γ (sel []) ∧ ∀ cs, sel cs = sel []) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun cs hI hs => by rw [← h2 cs []]; exact h1 cs hI hs, fun cs => h2 cs []⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun cs hI hs => by rw [h2 cs]; exact h1 cs hI hs, fun cs cs' => by rw [h2 cs, h2 cs']⟩

/-- one rule, the same for every instance, reading at most one candidate per instance, settles the target at every
  instance, in every environment. -/
theorem instRule_small (Γ : LangS) (m : ℕ) :
    ∃ sel : List (Cons m) → Finset (Fin m → Bool), ∀ cs, (sel cs).card ≤ 1 ∧ SettlesInst Γ cs (sel cs) := by
  classical
  refine ⟨fun cs => if h : ∃ t, t ∈ solSet cs then {h.choose} else ∅, fun cs => ?_⟩
  by_cases h : ∃ t, t ∈ solSet cs
  · simp only [h, dite_true]
    exact ⟨by simp, fun _ => ⟨h.choose, Clo.base (by simp), h.choose_spec⟩⟩
  · simp only [h, dite_false]
    exact ⟨by simp, fun h' => absurd h' h⟩

/-- in 3-SAT's environment: a read set the same at every instance over m is all 2^m candidates; a read set allowed to
  depend on the instance needs at most one. -/
theorem gap_envOfSat (m : ℕ) :
    (∀ sel : List (Cons m) → Finset (Fin m → Bool), (∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs)) →
        (∀ cs cs', sel cs = sel cs') → ∀ cs, (sel cs).card = 2 ^ m) ∧
      ∃ sel : List (Cons m) → Finset (Fin m → Bool), ∀ cs, (sel cs).card ≤ 1 ∧ SettlesInst envOfSat cs (sel cs) := by
  refine ⟨fun sel h1 h2 cs => ?_, instRule_small envOfSat m⟩
  have := ((settlesAt_iff_oblivious envOfSat sel).1 ⟨h1, h2⟩)
  rw [this.2 cs, (settlesAt_envOfSat_iff _).1 this.1]; simp

/-- in 2-SAT's environment a read set the same at every instance over m needs at most m + 2 candidates. -/
theorem oblivious_twoLangS (m : ℕ) :
    ∃ C : Finset (Fin m → Bool), C.card ≤ m + 2 ∧ ∀ cs, InstOf twoLangS cs → SettlesInst twoLangS cs C :=
  ⟨keptCands twoLangS m, kept_maj twoLangS_maj m, fun cs hI => kept_settlesAt twoLangS m cs hI⟩

/-! ### the same on the official cslib data -/

/-- one rule for all data: at each datum at most one candidate (one with verdict 1 if there is one). -/
noncomputable def selRule (x : ℕ) : Finset (Fin (varCount x) → Bool) :=
  (settlesOwn1_card_le_one x).choose

theorem selRule_spec (x : ℕ) : (selRule x).card ≤ 1 ∧ SettlesOwn1 x (selRule x) :=
  (settlesOwn1_card_le_one x).choose_spec

/-- the rule, one k fixed once (k = 1), fits n^k + k at every datum, with one official step per candidate read. -/
theorem selRule_fits (x : ℕ) : readStepsG x (selRule x) ≤ (polyBound x 1 : ℕ∞) := by
  rw [readStepsG_eq]
  have h := (selRule_spec x).1
  have : (selRule x).card ≤ polyBound x 1 := by unfold polyBound; omega
  exact_mod_cast this

end SettlesPerInstance
end PCNPStep2
