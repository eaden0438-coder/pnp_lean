import Audit.SearchFromDecision
import PCNPStep2.SATMemPIff

open Encodable
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInPolyTime
open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Encoding

/-! The two items left open in SearchFromDecision: the search as one official machine, and the reading of its read sets.

  1. The search as ONE official machine. `srchK d k` is the search with the questions answered by `universal` running
  the description d for |q|^k + k steps (`accCNF`), over the variable list of φ. It is computable in polynomial time
  in cslib's sense (`poly_stepK`, `poly_srchK`, `poly_srchBits`: one multi-tape machine, every step counted, the
  runs of d included). From that machine, `srchK_machine` gives one Gödel number e' and one K such that on every
  input x, `universal` running e' for |x|^K + K steps (the machine semantics and step count of `acceptsWithin` / n^k+k) has finished
  with the search's output (`outputsWithin`). K comes from the cslib composition certificates; it is not computed as
  a numeral. If e fits SatNat at k (stated, not claimed), the output read by lookup meets the formula on every
  satisfiable input (`srchK_sound`), and the machine search is SearchFromDecision's `srch` with e's answers (`srchK_eq_srch`).

  2. Faithful translation for every environment. `consCNFAll` turns each constraint (any relation, any arity) into
  one blocking clause per excluded value vector; `consCNFAll_eval` holds for every instance of every environment
  (3-SAT, 2-SAT, NAE, Horn, dual Horn, affine, 0/1-valid, any LangS), with no hypothesis on the relations.

  `chainK`: both items together with chainI's conclusion for the rule the machine gives. Neither end.
-/
namespace PCNPStep2
section SearchMachine

/-- the one machine d's answer on a CNF, run by `universal` for |encCNF ψ|^k + k steps. -/
def accCNF (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) (ψ : CNF ℕ) : Bool :=
  decide (universal (d, (encCNF ψ).map eBit, (encCNF ψ).length ^ k + k) = ([eBit true], true))

/-- one step of the search: ask about v = true with the earlier pairs fixed. -/
def stepK (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) (φ : CNF ℕ) (ls : List (ℕ × Bool)) (v : ℕ) : List (ℕ × Bool) :=
  if accCNF d k (φ ++ ((ls ++ [(v, true)]).map fun l => [l])) then ls ++ [(v, true)] else ls ++ [(v, false)]

/-- the search over the variable occurrences of φ, in order. -/
def srchK (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) (φ : CNF ℕ) : List (ℕ × Bool) := φ.vars.foldl (stepK d k φ) []

abbrev encPairs : List (ℕ × Bool) ↪ List Bool := Encoding.encList (Turing.MultiTapeTM.encPair Encoding.encNat Encoding.encBool)

theorem poly_vars : Turing.MultiTapeTM.ComputableInPolyTime (fun φ : CNF ℕ => φ.vars) encCNF (Encoding.encList Encoding.encNat) := by
  unfold CNF.vars
  have h1 : Turing.MultiTapeTM.ComputableInPolyTime (fun φ : CNF ℕ => φ.flatten) encCNF encPairs := flatten _
  have h2 := mapWith (f := fun p : Bool × (ℕ × Bool) => p.2.1) (encP := encBool)
    ((fst encNat encBool).comp (snd encBool (encPair encNat encBool))) (const false) h1
  simpa using h2

theorem poly_stepK (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : (CNF ℕ × List (ℕ × Bool)) × ℕ => stepK d k p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encCNF encPairs) Encoding.encNat) encPairs := by
  unfold stepK accCNF
  fun_prop

theorem encPairs_snoc_length (ls : List (ℕ × Bool)) (v : ℕ) (b : Bool) :
    (encPairs (ls ++ [(v, b)])).length = (encPairs ls).length + 4 * v.size + 5 := by
  simp only [encPairs, Cslib.Encoding.length_encList, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, length_encPair, Encoding.encBool]
  simp [Encoding.encNat, Nat.size_eq_bits_len]
  ring

theorem stepK_growth (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) (φ : CNF ℕ) (ls : List (ℕ × Bool)) (v : ℕ) (hv : v ∈ φ.vars) :
    (encPairs (stepK d k φ ls v)).length ≤ (encPairs ls).length + (4 * (encCNF φ).length + 5) := by
  have := size_le_encCNF hv
  unfold stepK; split <;> rw [encPairs_snoc_length] <;> omega

theorem poly_srchK (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) : Turing.MultiTapeTM.ComputableInPolyTime (srchK d k) encCNF encPairs := by
  unfold srchK
  exact foldlWith_of_bounded_growth (par := fun φ => φ) (step := stepK d k) (encP := encCNF) id' poly_vars (const [])
    (poly_stepK d k) (growth := fun φ => 4 * (encCNF φ).length + 5)
    ((PolyBounded.self.mul (PolyBounded.const 4)).add (PolyBounded.const 5) |>.mono (fun _ => by ring_nf; omega))
    (fun φ ls v hv => stepK_growth d k φ ls v hv)

/-! ### the search as one official machine -/

/-- the search on raw bit strings: decode, search, encode the fixed pairs. -/
def srchBits (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) (w : List Bool) : List Bool := encPairs (srchK d k (decCNF.decode w))

theorem poly_srchBits (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) : Turing.MultiTapeTM.ComputableInPolyTime (srchBits d k) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have hdec : Turing.MultiTapeTM.ComputableInPolyTime decCNF.decode Turing.MultiTapeTM.encBits encCNF := Decoder.computableInPolyTime decCNF
  exact encoding_comp ((poly_srchK d k).comp hdec)

/-- official output: the machine with Gödel number e, run by `universal` on the decoded bit string of x for T
  steps, has finished with output `out` (the same machine semantics and step count as `acceptsWithin`). -/
def outputsWithin (e x T : ℕ) (out : List Bool) : Prop :=
  match decode (α := Turing.MultiTapeTM.Universal.Desc) e, decode (α := List Bool) x with
  | some d, some w => universal (d, w.map eBit, T) = (out.map eBit, true)
  | _, _ => False

/-- one official machine e' and one K: on every input x the machine has finished within |x|^K + K official steps
  with the search's output (all bookkeeping between the questions, and the runs of d, counted as its steps). -/
theorem srchK_machine (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) :
    ∃ e' K : ℕ, ∀ w : List Bool, outputsWithin e' (encode w) (polyBound (encode w) K) (srchBits d k w) := by
  obtain ⟨t, s, ht, _, tapeK, State, hfin, tm, htm⟩ := (poly_srchBits d k).exists_bounds
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨K, hK⟩ := exists_le_pow_add_of_polynomiallyBounded ht
  refine ⟨encode (desc (stateEmb State) eBit tm), K, fun w => ?_⟩
  have hcomp : tm.ComputesInTimeAndSpace w (Turing.MultiTapeTM.encBits (srchBits d k w)) (t w.length) (s w.length) := htm w
  have hle : t w.length ≤ polyBound (encode w) K := by
    rw [polyBound, inputLen_encode]; exact hK w.length
  obtain ⟨hfin, hout⟩ := runFrom_stable_of_computesInTimeAndSpace tm hcomp hle
  simp only [outputsWithin, Encodable.encodek]
  rw [universal_desc (stateEmb State) eBit tm w, hfin, hout]
  rfl

/-! ### the machine's answers -/

/-- the answer of the machine e at k on x, computed from `universal` (no classical decision). -/
def machineB (e k : ℕ) (x : ℕ) : Bool :=
  match decode (α := Turing.MultiTapeTM.Universal.Desc) e, decode (α := List Bool) x with
  | some d, some w => decide (universal (d, w.map eBit, polyBound x k) = ([eBit true], true))
  | _, _ => false

theorem machineB_iff (e k x : ℕ) : machineB e k x = true ↔ acceptsWithin e x (polyBound x k) := by
  unfold machineB acceptsWithin
  split <;> simp_all

theorem machineB_decides {e k : ℕ} (h : FitsWith SatNat e k) : DecidesSat (machineB e k) :=
  fun x => (machineB_iff e k x).trans (h x)

theorem accCNF_eq {e k : ℕ} {d : Turing.MultiTapeTM.Universal.Desc} (hd : decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d) (ψ : CNF ℕ) :
    accCNF d k ψ = machineB e k (encode (encCNF ψ)) := by
  simp only [accCNF, machineB, hd, Encodable.encodek, polyBound, inputLen_encode]

theorem foldl_stepK_eq {e k : ℕ} {d : Turing.MultiTapeTM.Universal.Desc} (hd : decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d) (φ : CNF ℕ) :
    ∀ (vs : List ℕ) (ls : List (ℕ × Bool)), vs.foldl (stepK d k φ) ls = srch (machineB e k) φ vs ls := by
  intro vs
  induction vs with
  | nil => intro ls; rfl
  | cons v vs ih =>
    intro ls
    have hs : stepK d k φ ls v = if machineB e k (qDatum φ (ls ++ [(v, true)])) = true then ls ++ [(v, true)]
        else ls ++ [(v, false)] := by
      unfold stepK; rw [accCNF_eq hd]; rfl
    rw [List.foldl_cons, ih, hs]
    simp only [srch]
    split_ifs <;> rfl

/-- the machine-level search is the search `srch` of SearchFromDecision with the machine's answers, over φ's variable list. -/
theorem srchK_eq_srch {e k : ℕ} {d : Turing.MultiTapeTM.Universal.Desc} (hd : decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d) (φ : CNF ℕ) :
    srchK d k φ = srch (machineB e k) φ φ.vars [] := foldl_stepK_eq hd φ φ.vars []

/-! ### reading the output as an assignment (lookup, no choice) -/

/-- the assignment read off the fixed pairs (first pair of each variable; others false). -/
def asgOf (L : List (ℕ × Bool)) (v : ℕ) : Bool := (L.lookup v).getD false

theorem lookup_mem (L : List (ℕ × Bool)) (v : ℕ) (h : v ∈ L.map Prod.fst) :
    ∃ b, L.lookup v = some b ∧ (v, b) ∈ L := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases hv : v = a1
    · subst hv; exact ⟨a2, by simp [List.lookup], List.mem_cons_self⟩
    · have h' : v ∈ L.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h hv
        · exact h
      obtain ⟨b, hb, hm⟩ := ih h'
      refine ⟨b, ?_, List.mem_cons_of_mem _ hm⟩
      have : (v == a1) = false := by simpa using hv
      simp [List.lookup, this, hb]

/-- if the formula with all of L fixed is satisfiable and L covers φ's variables, the lookup assignment meets φ. -/
theorem eval_asgOf {φ : CNF ℕ} {L : List (ℕ × Bool)} (hs : (φ ++ fixCNF L).Satisfiable)
    (hcov : ∀ v ∈ φ.vars, v ∈ L.map Prod.fst) : φ.eval (asgOf L) = true := by
  obtain ⟨σ, hσ⟩ := hs
  have hσ' := (eval_restrict σ φ L).1 hσ
  rw [← hσ'.1]
  apply CNF.eval_congr
  intro v hv
  obtain ⟨b, hb, hm⟩ := lookup_mem L v (hcov v hv)
  rw [hσ'.2 _ hm]
  simp [asgOf, hb]

/-- the search over φ's variable list (correct decider): its pairs, read by lookup, meet φ when φ is satisfiable. -/
theorem srch_asg {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ) (hφ : φ.Satisfiable) :
    φ.eval (asgOf (srch D φ φ.vars [])) = true := by
  have h0 : (φ ++ fixCNF []).Satisfiable := by simpa [fixCNF] using hφ
  refine eval_asgOf (srch_sat hD φ φ.vars [] h0) fun v hv => ?_
  rw [srch_fst]; simpa using hv

/-- the machine's output meets the formula on every satisfiable input (e fits SatNat at k, stated not claimed). -/
theorem srchK_sound {e k : ℕ} {d : Turing.MultiTapeTM.Universal.Desc} (hfit : FitsWith SatNat e k) (hd : decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d)
    (φ : CNF ℕ) (hφ : φ.Satisfiable) : φ.eval (asgOf (srchK d k φ)) = true := by
  rw [srchK_eq_srch hd]; exact srch_asg (machineB_decides hfit) φ hφ

/-- the number of questions is the number of variable occurrences, at most the input length. -/
theorem srchK_questions_le (φ : CNF ℕ) : φ.vars.length ≤ (encCNF φ).length := by
  have key : ∀ c : Clause ℕ, c.length ≤ ((Encoding.encList (Turing.MultiTapeTM.encPair Encoding.encNat Encoding.encBool)) c).length := by
    intro c
    rw [Cslib.Encoding.length_encList]
    have : ∀ l : ℕ × Bool, 1 ≤ ((Turing.MultiTapeTM.encPair Encoding.encNat Encoding.encBool) l).length := by
      intro l; rw [length_encPair]; omega
    have hs : c.length ≤ (c.map fun a => ((Turing.MultiTapeTM.encPair Encoding.encNat Encoding.encBool) a).length).sum := by
      induction c with
      | nil => simp
      | cons a c ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := this a; omega
    omega
  induction φ with
  | nil => simp [CNF.vars]
  | cons c φ ih =>
    have hv : (CNF.vars (c :: φ)).length = c.length + (CNF.vars φ).length := by
      simp [CNF.vars, List.flatten_cons]
    rw [hv, encCNF_cons_length]
    have := key c
    omega

/-! ### faithful translation of every constraint instance (any environment) -/

/-- all Boolean vectors of length w. -/
def allVec : (w : ℕ) → List (Fin w → Bool)
  | 0 => [Fin.elim0]
  | w + 1 => (allVec w).flatMap fun u => [Fin.cons false u, Fin.cons true u]

theorem mem_allVec (w : ℕ) (u : Fin w → Bool) : u ∈ allVec w := by
  induction w with
  | zero => simp [allVec]; funext i; exact i.elim0
  | succ w ih =>
    simp only [allVec, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail u, ih _, ?_⟩
    have h := (Fin.cons_self_tail u).symm
    cases h0 : u 0
    · left; rw [← h0]; exact h
    · right; rw [← h0]; exact h

/-- the clause excluding exactly the value vector u on the scope. -/
def blockClause {m : ℕ} (c : Cons m) (u : Fin c.w → Bool) : Clause ℕ :=
  (List.finRange c.w).map fun j => ((c.sc j : ℕ), !u j)

/-- the cslib CNF of one constraint: one clause per excluded value vector. -/
def relCNF {m : ℕ} (c : Cons m) : CNF ℕ := ((allVec c.w).filter fun u => !c.R u).map (blockClause c)

/-- the cslib CNF of an instance of any environment. -/
def consCNFAll {m : ℕ} (cs : List (Cons m)) : CNF ℕ := cs.flatMap relCNF

theorem blockClause_eval {m : ℕ} (c : Cons m) (u : Fin c.w → Bool) (σ : ℕ → Bool) :
    Clause.eval σ (blockClause c u) = true ↔ (fun j => σ (c.sc j)) ≠ u := by
  simp only [blockClause, Clause.eval, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
    Function.comp_apply, Literal.eval_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩ he; rw [← he] at hj; simp at hj
  · intro hne
    by_contra hall
    push Not at hall
    apply hne; funext j
    have := hall j
    cases h : u j <;> simp_all

theorem relCNF_eval {m : ℕ} (c : Cons m) (σ : ℕ → Bool) :
    (relCNF c).eval σ = true ↔ c.R (fun j => σ (c.sc j)) = true := by
  rw [CNF.eval_eq_true_iff]
  simp only [relCNF, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro h
    cases hR : c.R (fun j => σ (c.sc j))
    · have := h _ ⟨_, ⟨mem_allVec _ _, by simpa using hR⟩, rfl⟩
      exact absurd rfl ((blockClause_eval c _ σ).1 this)
    · rfl
  · rintro hR _ ⟨u, ⟨_, hu⟩, rfl⟩
    rw [blockClause_eval]
    intro he; rw [he] at hR; simp_all

/-- faithfulness for every environment: the cslib CNF holds at σ exactly when σ's values on the m variables
  solve the instance. -/
theorem consCNFAll_eval {m : ℕ} (cs : List (Cons m)) (σ : ℕ → Bool) :
    (consCNFAll cs).eval σ = true ↔ (fun j : Fin m => σ j) ∈ solSet cs := by
  simp only [consCNFAll, solSet, Set.mem_ofPred_eq]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, CNF.eval_append, Bool.and_eq_true, ih, relCNF_eval]
    simp

/-! ### the read set from the decider, for every environment -/

/-- the decider's candidate at an instance: the lookup assignment of the search on its cslib CNF. -/
noncomputable def deciderSelK (D : ℕ → Bool) {m : ℕ} (cs : List (Cons m)) : Finset (Fin m → Bool) :=
  {fun j : Fin m => asgOf (srch D (consCNFAll cs) (consCNFAll cs).vars []) (j : ℕ)}

theorem deciderSelK_card (D : ℕ → Bool) {m : ℕ} (cs : List (Cons m)) : (deciderSelK D cs).card = 1 :=
  Finset.card_singleton _

/-- for every environment Γ and every instance: the decider's read set settles the target. -/
theorem deciderSelK_settles {D : ℕ → Bool} (hD : DecidesSat D) (Γ : LangS) {m : ℕ} (cs : List (Cons m)) :
    SettlesInst Γ cs (deciderSelK D cs) := by
  rintro ⟨t, ht⟩
  have hs : (consCNFAll cs).Satisfiable :=
    ⟨fun v => if h : v < m then t ⟨v, h⟩ else false, by rw [consCNFAll_eval]; simpa using ht⟩
  refine ⟨_, Clo.base (Finset.mem_coe.2 (Finset.mem_singleton_self _)), ?_⟩
  exact (consCNFAll_eval cs _).1 (srch_asg hD _ hs)

theorem deciderSelK_ptCons {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (t : Fin m → Bool) :
    deciderSelK D (ptCons t) = {t} := by
  have h := readSet_point (deciderSelK D) (fun cs _ => deciderSelK_settles hD envOfSat cs) t
  rw [deciderSelK, Finset.mem_singleton] at h
  rw [deciderSelK, ← h]

/-! ### chainK -/

/-- chainK. If the machine e meets the
  official requirement at k (stated, not claimed): there are one official machine e' and one K such that on every
  input the search has finished within |x|^K + K official steps, all bookkeeping counted; its output meets the formula
  on every satisfiable input; it asks at most n questions; the read set it gives settles the target at every
  instance of every environment, is {t} at ptCons t; and for m ≥ 1 the conclusion of `chainI` holds for this rule
  (the task that must be completed is the target's own task, the same and open at every round). Neither end. -/
theorem chainK {e k m : ℕ} (hfit : FitsWith SatNat e k) (hm : 1 ≤ m) :
    ∃ d : Turing.MultiTapeTM.Universal.Desc, decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d ∧
    (∃ e' K : ℕ, ∀ φ : CNF ℕ,
      outputsWithin e' (encode (encCNF φ)) (polyBound (encode (encCNF φ)) K) (encPairs (srchK d k φ)) ∧
      (φ.Satisfiable → φ.eval (asgOf (srchK d k φ)) = true) ∧
      srchK d k φ = srch (machineB e k) φ φ.vars [] ∧ φ.vars.length ≤ (encCNF φ).length) ∧
    (∀ (Γ : LangS) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK (machineB e k) cs)) ∧
    (∀ t : Fin m → Bool, deciderSelK (machineB e k) (ptCons t) = {t}) ∧
    ((∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧
        deciderSelK (machineB e k) cs ≠ deciderSelK (machineB e k) cs') ∧
      ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m →
        (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧
          (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧
          ∀ i t, t ∈ compTaskI C i → t ∈ deciderSelK (machineB e k) (ptCons t)) := by
  obtain ⟨d, hd⟩ := decode_eq_some_of_accepts_SatNat hfit
  have hD := machineB_decides hfit
  obtain ⟨e', K, hM⟩ := srchK_machine d k
  have hsmall : ∃ cs0 : List (Cons m), InstOf envOfSat cs0 ∧ (deciderSelK (machineB e k) cs0).card < 2 ^ m :=
    ⟨[], fun c hc => by simp at hc, by rw [deciderSelK_card]; exact Nat.one_lt_two_pow (by omega)⟩
  refine ⟨d, hd, ⟨e', K, fun φ => ⟨?_, srchK_sound hfit hd φ, srchK_eq_srch hd φ, srchK_questions_le φ⟩⟩,
    fun Γ cs => deciderSelK_settles hD Γ cs, deciderSelK_ptCons hD,
    chainI (deciderSelK (machineB e k)) (fun cs _ => deciderSelK_settles hD envOfSat cs) hsmall⟩
  have := hM (encCNF φ)
  simpa [srchBits, decCNF.decode_enc] using this

/-- machine level only: one official machine for the search, its official step bound |x|^K + K, and its output
  meeting the formula on satisfiable inputs (e fits SatNat at k, stated not claimed). -/
theorem chainK_machine {e k : ℕ} (hfit : FitsWith SatNat e k) :
    ∃ (d : Turing.MultiTapeTM.Universal.Desc) (e' K : ℕ), decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d ∧ ∀ φ : CNF ℕ,
      outputsWithin e' (encode (encCNF φ)) (polyBound (encode (encCNF φ)) K) (encPairs (srchK d k φ)) ∧
      (φ.Satisfiable → φ.eval (asgOf (srchK d k φ)) = true) := by
  obtain ⟨d, hd, ⟨e', K, h⟩, -⟩ := chainK (m := 1) hfit le_rfl
  exact ⟨d, e', K, hd, fun φ => ⟨(h φ).1, (h φ).2.1⟩⟩

/-- the rule with the target-named task still derives ⊤ (unchanged). -/
theorem verumK : ClayDerivesRuleH ⊤ := verumJ

end SearchMachine
end PCNPStep2
