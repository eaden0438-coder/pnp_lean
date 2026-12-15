import Audit.RequiredTask
/-! Search from decision.
  Level reached: decision functions D : ℕ → Bool correct on every input (`DecidesSat`), the search's questions
  counted as calls; the search itself is a Lean function, not composed into one official machine.

  The official target σ_SAT asks a 1-bit decision: one machine e, one k, correct on every input
  (`FitsWith SatNat e k`, `requirement_is_target`: ℕ ⊧ σ_SAT ↔ ∃ e k, FitsWith SatNat e k). From any decider D the
  search `srch` fixes the distinct variables of the input formula one by one, in order, asking D about the formula with
  the earlier variables fixed by unit clauses, trying true first. It asks exactly m questions (`srch_queries_eq`),
  each on a datum of length at most 8n²+12n (`srch_queryLen_le`), and on a satisfiable input its candidate meets
  the formula (`srch_sound`); an unsatisfiable instance requires nothing (`unsat_requires_nothing`).

  Bridge: the premise of `readSet_point` / `chainI` (a rule settling the target at every 3-SAT instance) holds for the
  decider's read sets (`deciderSel_settles`, through the faithful cslib CNF of each instance, `consCNF_eval`), and at
  ptCons t that read set is exactly {t} (`deciderSel_ptCons`; on cslib data `decider_yields_point`). `chainJ`: the
  conclusion of `chainI` / `requiredTask_necessary_envOfSat` for this rule (loop, neither end); `chainJ_target`: the
  target's own 1-bit answer; `chainJ_machine`: the one machine e at k answers every question within n^k+k. -/
open Encodable Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Encoding Turing.MultiTapeTM

namespace PCNPStep2
section SearchFromDecision

/-! ### fixing variables by unit clauses -/

/-- the unit clauses fixing the listed variable–value pairs. -/
def fixCNF (ls : List (ℕ × Bool)) : CNF ℕ := ls.map fun l => [l]

theorem vars_append (φ ψ : CNF ℕ) : (φ ++ ψ).vars = φ.vars ++ ψ.vars := by simp [CNF.vars]

theorem vars_fixCNF (ls : List (ℕ × Bool)) : (fixCNF ls).vars = ls.map Prod.fst := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [fixCNF, CNF.vars] at ih ⊢; exact ih

theorem fixCNF_append (a b : List (ℕ × Bool)) : fixCNF (a ++ b) = fixCNF a ++ fixCNF b := by
  simp [fixCNF]

/-- ψ is φ with some of φ's distinct variables fixed, each at most once, by unit clauses appended to φ. -/
def Restricts (φ ψ : CNF ℕ) : Prop :=
  ∃ ls : List (ℕ × Bool), ψ = φ ++ fixCNF ls ∧ (∀ l ∈ ls, l.1 ∈ φ.vars.dedup) ∧ ls.Pairwise (fun a b => a.1 ≠ b.1)

theorem restricts_refl (φ : CNF ℕ) : Restricts φ φ := ⟨[], by simp [fixCNF], by simp, List.Pairwise.nil⟩

theorem dedup_vars_restrict {φ : CNF ℕ} {ls : List (ℕ × Bool)} (hv : ∀ l ∈ ls, l.1 ∈ φ.vars.dedup) (v : ℕ) :
    v ∈ (φ ++ fixCNF ls).vars.dedup ↔ v ∈ φ.vars.dedup := by
  simp only [List.mem_dedup, vars_append, vars_fixCNF, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨l, hl, rfl⟩)
    · exact h
    · exact List.mem_dedup.1 (hv l hl)
  · exact Or.inl

theorem varC_restrict {φ ψ : CNF ℕ} (h : Restricts φ ψ) : varC ψ = varC φ := by
  obtain ⟨ls, rfl, hv, -⟩ := h
  unfold varC
  have hsub : ∀ v, v ∈ (φ ++ fixCNF ls).vars.dedup ↔ v ∈ φ.vars.dedup := dedup_vars_restrict hv
  have e : (φ ++ fixCNF ls).vars.dedup.toFinset = φ.vars.dedup.toFinset := Finset.ext fun v => by simpa using hsub v
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup (φ ++ fixCNF ls).vars),
    ← List.toFinset_card_of_nodup (List.nodup_dedup φ.vars), e]

/-! ### encoding lengths -/

theorem encCNF_cons_length (c : Clause ℕ) (l : CNF ℕ) :
    (encCNF (c :: l)).length = (encCNF l).length + 2 * ((Encoding.encList (Turing.MultiTapeTM.encPair Encoding.encNat Encoding.encBool)) c).length + 1 := by
  simp only [encCNF, Cslib.Encoding.length_encList, List.map_cons, List.sum_cons, List.length_cons]
  ring_nf

theorem encCNF_append_length (a b : CNF ℕ) :
    (encCNF (a ++ b)).length = (encCNF a).length + (encCNF b).length := by
  induction a with
  | nil => simp [encCNF, Cslib.Encoding.length_encList]
  | cons c a ih => rw [List.cons_append, encCNF_cons_length, encCNF_cons_length, ih]; ring

theorem encClause_singleton_length (l : ℕ × Bool) :
    ((Encoding.encList (Turing.MultiTapeTM.encPair Encoding.encNat Encoding.encBool)) [l]).length = 4 * l.1.size + 5 := by
  simp only [Cslib.Encoding.length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, length_encPair, Encoding.encBool]
  simp [Encoding.encNat, Nat.size_eq_bits_len]
  ring

/-- each distinct variable occurs in the formula, so its code is part of the formula's code. -/
theorem size_le_encCNF {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) : v.size ≤ (encCNF φ).length := by
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 hv
  have key : ∀ (α : Type) (e : α ↪ List Bool) (l : List α) (x : α), x ∈ l → (e x).length ≤ (encList e l).length := by
    intro α e l x hx
    rw [Cslib.Encoding.length_encList]
    have := List.single_le_sum (l := l.map fun a => (e a).length) (fun _ _ => Nat.zero_le _)
      _ (List.mem_map_of_mem (f := fun a => (e a).length) hx)
    omega
  have h1 := key _ (encPair encNat encBool) c (v, b) hb
  have h2 : ((Encoding.encList (Turing.MultiTapeTM.encPair Encoding.encNat Encoding.encBool)) c).length ≤ (encCNF φ).length := key _ _ φ c hc
  have h3 : v.size ≤ ((encPair encNat encBool) (v, b)).length := by
    rw [length_encPair]
    simp [Encoding.encNat, Nat.size_eq_bits_len]
    omega
  omega

theorem encCNF_fixCNF_le {φ : CNF ℕ} (ls : List (ℕ × Bool)) (hv : ∀ l ∈ ls, l.1 ∈ φ.vars.dedup) :
    (encCNF (fixCNF ls)).length ≤ ls.length * (8 * (encCNF φ).length + 11) := by
  induction ls with
  | nil => simp [fixCNF, encCNF, Cslib.Encoding.length_encList]
  | cons l ls ih =>
    have hl : l.1.size ≤ (encCNF φ).length := size_le_encCNF (List.mem_dedup.1 (hv l List.mem_cons_self))
    have ih' := ih fun l' hl' => hv l' (List.mem_cons_of_mem _ hl')
    have : fixCNF (l :: ls) = [l] :: fixCNF ls := rfl
    rw [this, encCNF_cons_length, encClause_singleton_length, List.length_cons]
    nlinarith

/-! ### evaluation with fixed variables -/

theorem eval_fixCNF (σ : ℕ → Bool) (ls : List (ℕ × Bool)) :
    (fixCNF ls).eval σ = true ↔ ∀ l ∈ ls, σ l.1 = l.2 := by
  induction ls with
  | nil => simp [fixCNF]
  | cons l ls ih =>
    have : fixCNF (l :: ls) = [l] :: fixCNF ls := rfl
    rw [this, CNF.eval_cons, Bool.and_eq_true, ih]
    simp [Clause.eval]

theorem eval_restrict (σ : ℕ → Bool) (φ : CNF ℕ) (ls : List (ℕ × Bool)) :
    (φ ++ fixCNF ls).eval σ = true ↔ φ.eval σ = true ∧ ∀ l ∈ ls, σ l.1 = l.2 := by
  rw [CNF.eval_append, Bool.and_eq_true, eval_fixCNF]

/-! ### the search -/

/-- a decider for the official target: correct (1 bit) on every input. -/
def DecidesSat (D : ℕ → Bool) : Prop := ∀ x, D x = true ↔ SatNat x

/-- the query: φ with the pairs ls fixed, as an official input datum. -/
noncomputable def qDatum (φ : CNF ℕ) (ls : List (ℕ × Bool)) : ℕ := encode (encCNF (φ ++ fixCNF ls))

/-- the search: fix the listed variables in order, trying true first, asking D each time. -/
noncomputable def srch (D : ℕ → Bool) (φ : CNF ℕ) : List ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | [], ls => ls
  | v :: vs, ls => if D (qDatum φ (ls ++ [(v, true)])) = true then srch D φ vs (ls ++ [(v, true)])
      else srch D φ vs (ls ++ [(v, false)])

/-- the queries the search asks, in order. -/
noncomputable def srchQueries (D : ℕ → Bool) (φ : CNF ℕ) : List ℕ → List (ℕ × Bool) → List ℕ
  | [], _ => []
  | v :: vs, ls => qDatum φ (ls ++ [(v, true)]) ::
      (if D (qDatum φ (ls ++ [(v, true)])) = true then srchQueries D φ vs (ls ++ [(v, true)])
        else srchQueries D φ vs (ls ++ [(v, false)]))

theorem srchQueries_length (D : ℕ → Bool) (φ : CNF ℕ) (vs : List ℕ) (ls : List (ℕ × Bool)) :
    (srchQueries D φ vs ls).length = vs.length := by
  induction vs generalizing ls with
  | nil => rfl
  | cons v vs ih => unfold srchQueries; split <;> simp [ih]

theorem srch_fst (D : ℕ → Bool) (φ : CNF ℕ) (vs : List ℕ) (ls : List (ℕ × Bool)) :
    (srch D φ vs ls).map Prod.fst = ls.map Prod.fst ++ vs := by
  induction vs generalizing ls with
  | nil => simp [srch]
  | cons v vs ih => unfold srch; split <;> simp [ih]

/-- every query fixes at most ls.length + vs.length pairs, all on variables from ls or vs. -/
theorem srchQueries_shape (D : ℕ → Bool) (φ : CNF ℕ) (vs : List ℕ) (ls : List (ℕ × Bool)) :
    ∀ q ∈ srchQueries D φ vs ls, ∃ L : List (ℕ × Bool), q = qDatum φ L ∧
      L.length ≤ ls.length + vs.length ∧ ∀ l ∈ L, l ∈ ls ∨ l.1 ∈ vs := by
  induction vs generalizing ls with
  | nil => simp [srchQueries]
  | cons v vs ih =>
    intro q hq
    unfold srchQueries at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · refine ⟨ls ++ [(v, true)], rfl, by simp, ?_⟩
      intro l hl; simp at hl; rcases hl with h | rfl
      · exact Or.inl h
      · exact Or.inr (by simp)
    · split at hq
      all_goals
        obtain ⟨L, rfl, hlen, hmem⟩ := ih _ q hq
        refine ⟨L, rfl, by simp at hlen ⊢; omega, ?_⟩
        intro l hl
        rcases hmem l hl with h | h
        · simp at h; rcases h with h | rfl
          · exact Or.inl h
          · exact Or.inr (by simp)
        · exact Or.inr (by simp [h])

/-- the search keeps the formula satisfiable (correct decider). -/
theorem srch_sat {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ) (vs : List ℕ) (ls : List (ℕ × Bool))
    (h : (φ ++ fixCNF ls).Satisfiable) : (φ ++ fixCNF (srch D φ vs ls)).Satisfiable := by
  induction vs generalizing ls with
  | nil => simpa [srch] using h
  | cons v vs ih =>
    unfold srch
    split
    · rename_i hq
      exact ih _ ((SatNat_encCNF _).1 ((hD _).1 hq))
    · rename_i hq
      apply ih
      obtain ⟨σ, hσ⟩ := h
      rw [eval_restrict] at hσ
      have hv : σ v = false := by
        by_contra hv
        apply hq
        apply (hD _).2
        rw [qDatum, SatNat_encCNF]
        refine ⟨σ, ?_⟩
        rw [eval_restrict]
        refine ⟨hσ.1, ?_⟩
        intro l hl
        simp at hl
        rcases hl with hl | rfl
        · exact hσ.2 l hl
        · simpa using hv
      refine ⟨σ, ?_⟩
      rw [eval_restrict]
      refine ⟨hσ.1, ?_⟩
      intro l hl
      simp at hl
      rcases hl with hl | rfl
      · exact hσ.2 l hl
      · exact hv

/-- the pairs the search fixes on φ's distinct variables. -/
noncomputable def srchPairs (D : ℕ → Bool) (φ : CNF ℕ) : List (ℕ × Bool) := srch D φ φ.vars.dedup []

open Classical in
/-- the candidate read off the fixed pairs (any assignment meeting the fixed formula; its values on the variables
  are forced, `srchCand_eq_of_mem`). -/
noncomputable def srchCand (D : ℕ → Bool) (φ : CNF ℕ) : Fin (varC φ) → Bool :=
  if h : (φ ++ fixCNF (srchPairs D φ)).Satisfiable then fun i => Classical.choose h (φ.vars.dedup.get i)
  else fun _ => false

theorem srchCand_spec {D : ℕ → Bool} (φ : CNF ℕ) (h : (φ ++ fixCNF (srchPairs D φ)).Satisfiable) :
    ∃ σ : ℕ → Bool, (φ ++ fixCNF (srchPairs D φ)).eval σ = true ∧
      ∀ i, srchCand D φ i = σ (φ.vars.dedup.get i) := by
  refine ⟨Classical.choose h, Classical.choose_spec h, fun i => ?_⟩
  simp [srchCand, h]

/-- the candidate is read off the pairs the search fixed. -/
theorem srchCand_eq_of_mem {D : ℕ → Bool} (φ : CNF ℕ) (h : (φ ++ fixCNF (srchPairs D φ)).Satisfiable)
    (i : Fin (varC φ)) (b : Bool) (hb : (φ.vars.dedup.get i, b) ∈ srchPairs D φ) : srchCand D φ i = b := by
  obtain ⟨σ, hσ, hc⟩ := srchCand_spec φ h
  rw [hc]
  exact ((eval_restrict σ φ _).1 hσ).2 _ hb

/-- the search's candidate: on a satisfiable input (correct decider) the candidate meets the formula. -/
theorem srch_sound {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ) (hφ : φ.Satisfiable) :
    φ.eval (extendA φ (srchCand D φ)) = true := by
  have h0 : (φ ++ fixCNF []).Satisfiable := by simpa [fixCNF] using hφ
  have h := srch_sat hD φ φ.vars.dedup [] h0
  obtain ⟨σ, hσ, hc⟩ := srchCand_spec φ h
  have hσ' := (eval_restrict σ φ _).1 hσ
  rw [← hσ'.1]
  apply CNF.eval_congr
  intro v hv
  have hv' : v ∈ φ.vars.dedup := List.mem_dedup.2 hv
  have hi : φ.vars.dedup.idxOf v < varC φ := List.idxOf_lt_length_iff.2 hv'
  simp only [extendA, hi, dite_true]
  rw [hc]
  exact congrArg σ (List.getElem_idxOf hi)

/-- the search asks exactly m questions. -/
theorem srch_queries_eq (D : ℕ → Bool) (φ : CNF ℕ) :
    (srchQueries D φ φ.vars.dedup []).length = varC φ := srchQueries_length _ _ _ _

/-- every query is an official datum of length at most 8 n² + 12 n, n the input's length. -/
theorem srch_queryLen_le (D : ℕ → Bool) (φ : CNF ℕ) :
    ∀ q ∈ srchQueries D φ φ.vars.dedup [],
      inputLen q ≤ 8 * inputLen (encode (encCNF φ)) ^ 2 + 12 * inputLen (encode (encCNF φ)) := by
  intro q hq
  obtain ⟨L, rfl, hlen, hmem⟩ := srchQueries_shape D φ _ [] q hq
  have hv : ∀ l ∈ L, l.1 ∈ φ.vars.dedup := fun l hl => by simpa using hmem l hl
  have hm : varC φ ≤ (encCNF φ).length := by
    have := varCount_le_inputLen (encode (encCNF φ))
    rwa [varCount_encCNF, inputLen_encode] at this
  have hL : L.length ≤ (encCNF φ).length := by
    have : L.length ≤ varC φ := by simpa [varC] using hlen
    omega
  rw [qDatum, inputLen_encode, inputLen_encode, encCNF_append_length]
  have := encCNF_fixCNF_le L hv
  nlinarith

/-! ### the decider of the official target -/

open Classical in
/-- the answers of the one machine e within n^k+k. -/
noncomputable def machineD (e k : ℕ) (x : ℕ) : Bool := decide (acceptsWithin e x (polyBound x k))

theorem machineD_decides {e k : ℕ} (h : FitsWith SatNat e k) : DecidesSat (machineD e k) := by
  intro x; simp [machineD, h x]

/-- the read set the decider gives at each instance: its candidate. -/
noncomputable def deciderRead (D : ℕ → Bool) (φ : CNF ℕ) : Finset (Fin (varC φ) → Bool) := {srchCand D φ}

/-- 1-bit target ⇒ every satisfiable instance is settled by the decider's read set; an unsatisfiable instance
  requires nothing (no candidate meets it). -/
theorem decider_settles {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ) :
    (φ.Satisfiable → ∃ t ∈ deciderRead D φ, φ.eval (extendA φ t) = true) ∧
    (¬ φ.Satisfiable → ∀ t : Fin (varC φ) → Bool, φ.eval (extendA φ t) = false) := by
  refine ⟨fun h => ⟨_, Finset.mem_singleton_self _, srch_sound hD φ h⟩, fun h t => ?_⟩
  cases ht : φ.eval (extendA φ t)
  · rfl
  · exact absurd ⟨_, ht⟩ h

/-! ### the point instance as cslib data -/

/-- the cslib CNF of the point instance: unit clauses x_j = t j. -/
def pointCNF (m : ℕ) (t : Fin m → Bool) : CNF ℕ := (List.finRange m).map fun j : Fin m => [((j : ℕ), t j)]

theorem pointCNF_eq_fix (m : ℕ) (t : Fin m → Bool) :
    pointCNF m t = fixCNF ((List.finRange m).map fun j : Fin m => ((j : ℕ), t j)) := by
  simp [pointCNF, fixCNF, Function.comp_def]

theorem vars_pointCNF (m : ℕ) (t : Fin m → Bool) : (pointCNF m t).vars = List.range m := by
  rw [pointCNF_eq_fix, vars_fixCNF, List.map_map]
  exact List.map_coe_finRange_eq_range

theorem varC_pointCNF (m : ℕ) (t : Fin m → Bool) : varC (pointCNF m t) = m := by
  simp [varC, vars_pointCNF, List.dedup_eq_self.2 (List.nodup_range)]

/-- the point instance has exactly one solution in {0,1}^m: t. -/
theorem pointCNF_sol_iff (m : ℕ) (t : Fin m → Bool) (u : Fin (varC (pointCNF m t)) → Bool) :
    (pointCNF m t).eval (extendA _ u) = true ↔ ∀ i, u i = t (Fin.cast (varC_pointCNF m t) i) := by
  have hev : ∀ σ : ℕ → Bool, (pointCNF m t).eval σ = true ↔ ∀ j : Fin m, σ j = t j := by
    intro σ
    rw [pointCNF_eq_fix, eval_fixCNF]
    simp
  have hd : (pointCNF m t).vars.dedup = List.range m := by
    rw [vars_pointCNF]; exact List.dedup_eq_self.2 List.nodup_range
  have key : ∀ i : Fin (varC (pointCNF m t)), extendA (pointCNF m t) u i = u i := by
    intro i
    have him : (i : ℕ) < m := by have := i.2; have hv := varC_pointCNF m t; omega
    have hmem : (i : ℕ) ∈ (pointCNF m t).vars.dedup := by rw [hd]; exact List.mem_range.2 him
    have hlt : (pointCNF m t).vars.dedup.idxOf (i : ℕ) < varC (pointCNF m t) := List.idxOf_lt_length_iff.2 hmem
    have hi : (pointCNF m t).vars.dedup.idxOf (i : ℕ) = i := by
      have h1 := List.getElem_idxOf hlt
      have h2 : ∀ (k : ℕ) (hk : k < (pointCNF m t).vars.dedup.length), (pointCNF m t).vars.dedup[k] = k := by
        intro k hk; simp only [hd, List.getElem_range]
      exact (h2 _ hlt).symm.trans h1
    unfold extendA
    rw [dif_pos hlt]
    congr 1; exact Fin.ext hi
  rw [hev]
  constructor
  · intro h i
    have := h (Fin.cast (varC_pointCNF m t) i)
    simp only [Fin.val_cast] at this
    rw [← key i]; exact this
  · intro h j
    have := key (Fin.cast (varC_pointCNF m t).symm j)
    simp only [Fin.val_cast] at this
    rw [this, h]; rfl

/-- bridge: on the point instance of t, the decider's read set is exactly {t} (what `readSet_point` asks at
  ptCons t). -/
theorem decider_yields_point {D : ℕ → Bool} (hD : DecidesSat D) (m : ℕ) (t : Fin m → Bool) :
    ∀ i, srchCand D (pointCNF m t) i = t (Fin.cast (varC_pointCNF m t) i) := by
  have hs : (pointCNF m t).Satisfiable :=
    ⟨fun v => if h : v < m then t ⟨v, h⟩ else false, by
      rw [pointCNF_eq_fix, eval_fixCNF]; intro l hl
      simp only [List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨j, rfl⟩ := hl; simp⟩
  exact (pointCNF_sol_iff m t _).1 (srch_sound hD _ hs)

/-! ### the Cons instances of 3-SAT's environment as cslib data -/

theorem clauseRel_of_cnf {m : ℕ} (c : Cons m) (h : (⟨c.w, c.R⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ cnfLangS) :
    ∃ s : Fin c.w → Bool, c.R = clauseRel s := by
  obtain ⟨w, s, hs⟩ := h
  simp only [Sigma.mk.inj_iff] at hs
  obtain ⟨rfl, hR⟩ := hs
  exact ⟨s, eq_of_heq hR⟩

open Classical in
/-- the clause of a constraint whose relation is a clause relation (other constraints: the empty clause). -/
noncomputable def consClause {m : ℕ} (c : Cons m) : Clause ℕ :=
  if h : ∃ s : Fin c.w → Bool, c.R = clauseRel s then (List.finRange c.w).map fun j => ((c.sc j : ℕ), h.choose j)
  else []

/-- the cslib CNF of an instance. -/
noncomputable def consCNF {m : ℕ} (cs : List (Cons m)) : CNF ℕ := cs.map consClause

theorem consClause_eval {m : ℕ} (c : Cons m) (hc : ∃ s : Fin c.w → Bool, c.R = clauseRel s) (σ : ℕ → Bool) :
    Clause.eval σ (consClause c) = c.R (fun j => σ (c.sc j)) := by
  unfold consClause
  rw [dif_pos hc]
  conv_rhs => rw [hc.choose_spec]
  simp [Clause.eval, clauseRel, List.any_map, Function.comp_def]

/-- faithfulness: the cslib CNF holds at σ exactly when σ's values on the m variables solve the instance. -/
theorem consCNF_eval {m : ℕ} {cs : List (Cons m)} (hI : InstOf envOfSat cs) (σ : ℕ → Bool) :
    (consCNF cs).eval σ = true ↔ (fun j : Fin m => σ j) ∈ solSet cs := by
  rw [CNF.eval_eq_true_iff]
  simp only [consCNF, List.mem_map, solSet, Set.mem_ofPred_eq]
  constructor
  · intro h c hc
    rw [← consClause_eval c (clauseRel_of_cnf c (envOfSat_sub_cnf (hI c hc)))]
    exact h _ ⟨c, hc, rfl⟩
  · rintro h _ ⟨c, hc, rfl⟩
    rw [consClause_eval c (clauseRel_of_cnf c (envOfSat_sub_cnf (hI c hc)))]
    exact h c hc

/-! ### the read set the decider gives at each Cons instance -/

/-- the decider's candidate at the instance (values of the search's candidate on the m variables). -/
noncomputable def deciderSel (D : ℕ → Bool) {m : ℕ} (cs : List (Cons m)) : Finset (Fin m → Bool) :=
  {fun j : Fin m => extendA (consCNF cs) (srchCand D (consCNF cs)) (j : ℕ)}

theorem deciderSel_card (D : ℕ → Bool) {m : ℕ} (cs : List (Cons m)) : (deciderSel D cs).card = 1 :=
  Finset.card_singleton _

/-- premise of `readSet_point` from the 1-bit target: the decider's read set settles the target at every 3-SAT
  instance over m. -/
theorem deciderSel_settles {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (cs : List (Cons m))
    (hI : InstOf envOfSat cs) : SettlesInst envOfSat cs (deciderSel D cs) := by
  rintro ⟨t, ht⟩
  have hs : (consCNF cs).Satisfiable :=
    ⟨fun v => if h : v < m then t ⟨v, h⟩ else false, by
      rw [consCNF_eval hI]; simpa using ht⟩
  refine ⟨_, Clo.base (Finset.mem_coe.2 (Finset.mem_singleton_self _)), ?_⟩
  exact (consCNF_eval hI _).1 (srch_sound hD _ hs)

/-- an instance with no solution requires nothing: every read set settles it. -/
theorem unsat_requires_nothing (Γ : LangS) {m : ℕ} (cs : List (Cons m)) (h : ¬ ∃ t, t ∈ solSet cs)
    (B : Finset (Fin m → Bool)) : SettlesInst Γ cs B := fun h' => absurd h' h

/-- bridge: at ptCons t the decider's read set is exactly {t}. -/
theorem deciderSel_ptCons {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (t : Fin m → Bool) :
    deciderSel D (ptCons t) = {t} := by
  have h := readSet_point (deciderSel D) (fun cs hI => deciderSel_settles hD cs hI) t
  rw [deciderSel, Finset.mem_singleton] at h
  rw [deciderSel, ← h]

/-! ### the target's own 1-bit answer, and the one machine's -/

open Classical in
/-- the target's 1-bit answer on every input. -/
noncomputable def targetD (x : ℕ) : Bool := decide (SatNat x)

theorem targetD_decides : DecidesSat targetD := fun x => by simp [targetD]

/-- chainJ. For any decider correct on
  every input: the premise of `readSet_point` / `chainI` holds for its read sets (one candidate each, settling the
  target at every 3-SAT instance; at ptCons t exactly {t}); the search asks m questions, each on a datum of length
  at most 8n²+12n; unsatisfiable instances require nothing; and for m ≥ 1 the conclusion of `chainI`
  (`requiredTask_necessary_envOfSat` and the loop) holds for this rule: its read set depends on the instance, and for
  every shared C with fewer than 2^m candidates the task that must be completed is the target's own task, the same at
  every round, open at every round, and each of its t is in the decider's read set at ptCons t. Neither end. -/
theorem chainJ {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (hm : 1 ≤ m) :
    (∀ cs : List (Cons m), InstOf envOfSat cs → SettlesInst envOfSat cs (deciderSel D cs)) ∧
    (∀ cs : List (Cons m), (deciderSel D cs).card = 1) ∧
    (∀ t : Fin m → Bool, deciderSel D (ptCons t) = {t}) ∧
    (∀ φ : CNF ℕ, (srchQueries D φ φ.vars.dedup []).length = varC φ ∧
      ∀ q ∈ srchQueries D φ φ.vars.dedup [],
        inputLen q ≤ 8 * inputLen (encode (encCNF φ)) ^ 2 + 12 * inputLen (encode (encCNF φ))) ∧
    (∀ (cs : List (Cons m)) (B : Finset (Fin m → Bool)), (¬ ∃ t, t ∈ solSet cs) → SettlesInst envOfSat cs B) ∧
    ((∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ deciderSel D cs ≠ deciderSel D cs') ∧
      ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m →
        (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧
          (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧
          ∀ i t, t ∈ compTaskI C i → t ∈ deciderSel D (ptCons t)) := by
  have hS : ∀ cs : List (Cons m), InstOf envOfSat cs → SettlesInst envOfSat cs (deciderSel D cs) :=
    fun cs hI => deciderSel_settles hD cs hI
  have hsmall : ∃ cs0 : List (Cons m), InstOf envOfSat cs0 ∧ (deciderSel D cs0).card < 2 ^ m := by
    refine ⟨[], fun c hc => by simp at hc, ?_⟩
    rw [deciderSel_card]
    exact Nat.one_lt_two_pow (by omega)
  exact ⟨hS, deciderSel_card D, deciderSel_ptCons hD,
    fun φ => ⟨srch_queries_eq D φ, srch_queryLen_le D φ⟩,
    fun cs B h => unsat_requires_nothing envOfSat cs h B, chainI (deciderSel D) hS hsmall⟩

/-- the target's own 1-bit answer meets chainJ's hypothesis. -/
theorem chainJ_target {m : ℕ} (hm : 1 ≤ m) :
    (∀ cs : List (Cons m), InstOf envOfSat cs → SettlesInst envOfSat cs (deciderSel targetD cs)) ∧
    ∀ t : Fin m → Bool, deciderSel targetD (ptCons t) = {t} :=
  ⟨(chainJ targetD_decides hm).1, (chainJ targetD_decides hm).2.2.1⟩

/-- the one machine e: if it meets the official requirement at k (one machine, one k, every input), each query of the
  search is answered by e itself within n^k+k on that query, and chainJ holds for its answers. Neither end. -/
theorem chainJ_machine {e k m : ℕ} (hfit : FitsWith SatNat e k) (hm : 1 ≤ m) :
    (∀ φ : CNF ℕ, ∀ q ∈ srchQueries (machineD e k) φ φ.vars.dedup [],
      (machineD e k q = true ↔ acceptsWithin e q (polyBound q k)) ∧ (acceptsWithin e q (polyBound q k) ↔ SatNat q)) ∧
    ∀ t : Fin m → Bool, deciderSel (machineD e k) (ptCons t) = {t} := by
  refine ⟨fun φ q _ => ⟨by simp [machineD], hfit q⟩, (chainJ (machineD_decides hfit) hm).2.2.1⟩

/-- the rule with the target-named task still derives ⊤ (unchanged). -/
theorem verumJ : ClayDerivesRuleH ⊤ := verumI

end SearchFromDecision
end PCNPStep2
