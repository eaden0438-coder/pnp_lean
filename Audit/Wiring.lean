import Audit.CellsOnMachine
import Audit.CandidateObstacle
/-! stage A: wiring.
  (1) the Cook machine's input and the datum: one-to-one, with the same length (`inputLen`).
  (2) `kept_settles` wired to cslib CNF data: every CNF φ is an instance (`cnfInst`), its solutions are exactly the
      satisfying assignments, so reading the remaining candidates settles `φ.Satisfiable` and σ_SAT's predicate.
  (3) envOfSat's polymorphisms are exactly the projections; 3-SAT ⊆ envOfSat ⊆ CNF.
  (4) envOf2Sat contains every 2-clause relation, so envOf2Sat = twoLangS and the k = 0 item holds for envOf2Sat.
  Not in the default build. -/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section Wiring

/-! ### A1: Cook input ↔ datum -/

/-- the bit string a datum encodes (the Cook machine's input); [] if it encodes none. -/
def envInput (x : ℕ) : List Bool := (decode (α := List Bool) x).getD []

theorem inputLen_eq_envInput (x : ℕ) : inputLen x = (envInput x).length := by
  unfold inputLen envInput; cases decode (α := List Bool) x <;> rfl

theorem envInput_encode (w : List Bool) : envInput (encode w) = w := by
  simp [envInput, Encodable.encodek]

/-- one-to-one: the datum of a Cook input w is `encode w`; it gives back w, and its length is |w|. -/
theorem cook_input_one_one :
    Function.Injective (fun w : List Bool => (encode w : ℕ)) ∧
    (∀ w : List Bool, envInput (encode w) = w ∧ inputLen (encode w) = w.length) ∧
    (∀ x, inputLen x = (envInput x).length) :=
  ⟨fun a b h => by simpa [envInput_encode] using congrArg envInput h,
   fun w => ⟨envInput_encode w, inputLen_encode w⟩, inputLen_eq_envInput⟩

/-! ### A2: kept_settles on cslib CNF data -/

theorem idx_lt {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ) (j : Fin c.length) :
    φ.vars.dedup.idxOf (c.get j).1 < varC φ := by
  unfold varC
  apply List.idxOf_lt_length_of_mem
  apply List.mem_dedup.2
  simp only [CNF.vars, List.mem_map, List.mem_flatten]
  exact ⟨c.get j, ⟨c, hc, List.get_mem c j⟩, rfl⟩

/-- the instance of a CNF φ: one constraint per clause, its clause relation on the clause's variables (indexed as in
  `extendA`). -/
def cnfInst (φ : CNF ℕ) : List (Cons (varC φ)) :=
  φ.attach.map fun c => ⟨c.1.length, clauseRel (clauseSign c.1), fun j => ⟨_, idx_lt c.2 j⟩⟩

theorem cnfInst_inst {Γ : LangS} {φ : CNF ℕ} (h : InLangS Γ φ) : InstOf Γ (cnfInst φ) := by
  intro c hc
  obtain ⟨⟨c', hc'⟩, -, rfl⟩ := List.mem_map.1 hc
  exact h c' hc'

theorem cnfInst_sol (φ : CNF ℕ) (t : Fin (varC φ) → Bool) :
    t ∈ solSet (cnfInst φ) ↔ φ.eval (extendA φ t) = true := by
  have key : ∀ c (hc : c ∈ φ), clauseRel (clauseSign c) (fun j => t ⟨_, idx_lt hc j⟩) =
      Clause.eval (extendA φ t) c := by
    intro c hc; rw [clause_eval_eq]; congr 1; funext j; rw [extendA, dite_cond_eq_true (eq_true (idx_lt hc j))]
  simp only [solSet, cnfInst, List.mem_map, List.mem_attach, true_and, Set.mem_ofPred_eq, CNF.eval,
    List.all_eq_true]
  constructor
  · intro h c hc; exact (key c hc).symm.trans (h _ ⟨⟨c, hc⟩, rfl⟩)
  · rintro h _ ⟨⟨c, hc⟩, rfl⟩; exact (key c hc).trans (h c hc)

/-- reading Γ's remaining candidates settles every CNF of Γ: φ is satisfiable iff what Γ's operations give from
  them contains a satisfying assignment. -/
theorem kept_settles_cnf (Γ : LangS) (φ : CNF ℕ) (h : InLangS Γ φ) :
    φ.Satisfiable ↔ ∃ t, Clo Γ (↑(keptCands Γ (varC φ)) : Set (Fin (varC φ) → Bool)) t ∧
      φ.eval (extendA φ t) = true := by
  rw [satisfiable_iff_space]
  have := kept_settles Γ (cnfInst φ) (cnfInst_inst h)
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu, hs⟩ := this.1 ⟨t, (cnfInst_sol φ t).2 ht⟩
    exact ⟨u, hu, (cnfInst_sol φ u).1 hs⟩
  · rintro ⟨t, -, ht⟩; exact ⟨t, ht⟩

theorem inLang_cnf (φ : CNF ℕ) : InLangS cnfLangS φ := fun _ _ => ⟨_, _, rfl⟩

/-- at σ_SAT's own data (cslib's `encCNF`): σ_SAT's predicate holds iff reading the remaining candidates of CNF-SAT
  and applying its operations gives a satisfying assignment. -/
theorem sat_kept_settles (φ : CNF ℕ) :
    SatNat (encode (encCNF φ)) ↔ ∃ t, Clo cnfLangS (↑(keptCands cnfLangS (varC φ)) : Set _) t ∧
      φ.eval (extendA φ t) = true :=
  (SatNat_encCNF φ).trans (kept_settles_cnf cnfLangS φ (inLang_cnf φ))

/-- the same with σ_SAT's environment envOfSat (whose remaining candidates are all of {0,1}^m). -/
theorem satEnv_kept_settles (φ : CNF ℕ) :
    SatNat (encode (encCNF φ)) ↔ ∃ t, Clo envOfSat (↑(keptCands envOfSat (varC φ)) : Set _) t ∧
      φ.eval (extendA φ t) = true := by
  rw [SatNat_encCNF, satisfiable_iff_space, keptCands_envOfSat]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, Clo.base (by simp), ht⟩, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩

/-! ### A3: envOfSat from the CNF data -/

/-- every projection is an operation of every environment. -/
theorem proj_closedS (Γ : LangS) {m : ℕ} (i : Fin m) : ClosedS Γ (fun t => t i) :=
  fun R _ => proj_closed R.2 i

/-- envOfSat's operations are exactly the projections. -/
theorem envOfSat_pol_iff {m : ℕ} (f : (Fin m → Bool) → Bool) :
    ClosedS envOfSat f ↔ ∃ i, f = fun t => t i :=
  ⟨envOfSat_only _ f, by rintro ⟨i, rfl⟩; exact proj_closedS _ i⟩

/-- envOfSat lies between 3-SAT's relations and CNF's, both forced by σ_SAT's predicate. -/
theorem envOfSat_between : ofLang threeSATLang ⊆ envOfSat ∧ envOfSat ⊆ cnfLangS :=
  ⟨threeSAT_sub_envOfSat, envOfSat_sub_cnf⟩

/-- the environment read off a formula depends only on the formula's predicate. -/
theorem envOfFormula_congr {ρ ρ' : ArithmeticSemisentence 1} (h : ∀ x : ℕ, ρ.Evalb ![x] ↔ ρ'.Evalb ![x]) :
    envOfFormula ρ = envOfFormula ρ' := by
  ext R; simp only [envOfFormula, Set.mem_ofPred_eq, h]

/-! ### A4: envOf2Sat contains every 2-clause relation -/

theorem clause2_mem {Γ : LangS} (h : ∀ x, SATΓ twoLangS x ↔ SATΓ Γ x) (s : Fin 2 → Bool) :
    (⟨2, clauseRel s⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ Γ := by
  let c : Clause ℕ := [(0, s 0), (1, s 1)]
  let φ : CNF ℕ := [c]
  have hc : clauseRelOf c = ⟨2, clauseRel s⟩ := by
    unfold clauseRelOf clauseSign
    show (⟨2, clauseRel (fun j : Fin 2 => (c.get j).2)⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) = ⟨2, clauseRel s⟩
    congr 2; funext j; fin_cases j <;> rfl
  have hsat : SATΓ twoLangS (Encodable.encode (encCNF φ)) := by
    refine ⟨_, Encodable.encodek _, φ, rfl, fun c' hc' => ?_, fun _ => s 0, ?_⟩
    · simp only [φ, List.mem_singleton] at hc'; subst hc'; rw [hc]; exact ⟨s, rfl⟩
    · simp [φ, c, CNF.eval, Clause.eval, Literal.eval]
  obtain ⟨w, hw, φ', he, hin, -⟩ := (h _).1 hsat
  rw [Encodable.encodek] at hw
  cases Option.some.inj hw
  cases encCNF.injective he
  have hm := hin c (by simp [φ])
  rwa [hc] at hm

theorem two_sub_envOf2Sat : twoLangS ⊆ envOf2Sat := by
  rintro R ⟨s, rfl⟩ Γ hΓ
  exact clause2_mem (fun x => (sat2Formula_spec x).symm.trans (hΓ x)) s

theorem envOf2Sat_eq_two : envOf2Sat = twoLangS :=
  Set.Subset.antisymm envOf2Sat_sub_two two_sub_envOf2Sat

theorem envOf2Sat_k_zero_blocked (c : (ℕ → ℕ) → ℕ) :
    ¬ FitRuleM envOf2Sat (fun f => f 0) (fun _ => 0) c := by
  rw [envOf2Sat_eq_two]; exact twoSAT_k_zero_blocked c

end Wiring
end PCNPStep2
