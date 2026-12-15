import Audit.SearchMachine

/-! The read-set reading (AUDIT_required_task §3)
  as a theorem of the official 1-bit target.

  Scope: every procedure that is a correct 1-bit answerer on every input (`DecidesSat D`), and at machine level
  every e that meets `FitsWith SatNat e k` (stated, not claimed). Nothing is assumed about how D or e works
  (shortcut ≠ polymorphism): only their answers on official inputs are used. Procedures outside this class are
  not claimed to have a read set.

  What is proved: (1) every such D determines, via the official self-reduction search, a read set
  `deciderSelK D` that settles every instance of every environment in the `SettlesInst` sense
  (`deciderSelK_settles`, cited); (2) at ptCons t that read set is exactly {t} (`deciderSelK_ptCons`);
  (3) the official 1-bit answer is recovered from the search output / the unique candidate of the read set
  (`srch_iff_sat`, `satNat_iff_srch`, `solSet_iff_deciderSelK`): the instance is satisfiable exactly when the
  search output meets the formula, exactly when the unique candidate is a solution. So relative to a correct
  1-bit procedure the read-set representation neither adds nor loses anything. Every correct D has this read
  set (`every_decider_has_readSet`); it cannot avoid it, because the construction applies to every such D.
  Neither end. -/

open Encodable
open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Encoding

namespace PCNPStep2
section ReadSetTheorem

/-! ### recovery of the official 1-bit answer from the search output -/

/-- for a correct decider: the input formula is satisfiable exactly when the search's output (lookup assignment)
  meets the formula. The reverse needs no hypothesis on D. -/
theorem srch_iff_sat {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ) :
    φ.Satisfiable ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true :=
  ⟨srch_asg hD φ, fun h => ⟨_, h⟩⟩

/-- the official 1-bit answer on a CNF input is exactly whether the search output meets the formula. -/
theorem satNat_iff_srch {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ) :
    SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true :=
  (SatNat_encCNF φ).trans (srch_iff_sat hD φ)

/-- the unique candidate of the decider's read set (lookup of the search on the instance's cslib CNF). -/
noncomputable def deciderCand (D : ℕ → Bool) {m : ℕ} (cs : List (Cons m)) : Fin m → Bool :=
  fun j => asgOf (srch D (consCNFAll cs) (consCNFAll cs).vars []) (j : ℕ)

theorem deciderSelK_eq_cand (D : ℕ → Bool) {m : ℕ} (cs : List (Cons m)) :
    deciderSelK D cs = {deciderCand D cs} := rfl

/-- for any instance of any environment: it has a solution exactly when the unique candidate of the decider's
  read set is a solution (correct decider). -/
theorem solSet_iff_deciderCand {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (cs : List (Cons m)) :
    (∃ t, t ∈ solSet cs) ↔ deciderCand D cs ∈ solSet cs := by
  constructor
  · intro ⟨t, ht⟩
    have hs : (consCNFAll cs).Satisfiable :=
      ⟨fun v => if h : v < m then t ⟨v, h⟩ else false, by rw [consCNFAll_eval]; simpa using ht⟩
    exact (consCNFAll_eval cs _).1 (srch_asg hD _ hs)
  · intro h; exact ⟨_, h⟩

/-- the same recovery as SettlesInst: the instance has a solution exactly when the read set, through the
  environment's operations (here the identity, Clo.base), yields a solution that is the unique candidate. -/
theorem solSet_iff_deciderSelK {D : ℕ → Bool} (hD : DecidesSat D) (Γ : LangS) {m : ℕ} (cs : List (Cons m)) :
    (∃ t, t ∈ solSet cs) ↔ ∃ t, Clo Γ (↑(deciderSelK D cs) : Set (Fin m → Bool)) t ∧ t ∈ solSet cs := by
  constructor
  · intro h
    have := (deciderSelK_settles hD Γ cs) h
    exact this
  · rintro ⟨t, -, ht⟩; exact ⟨t, ht⟩

/-! ### every correct 1-bit procedure has this read set; it cannot avoid it -/

/-- every correct decider determines a read set (via the official search) that settles every instance of every
  environment, is {t} at ptCons t, and from which the official 1-bit answer is recovered. No assumption on how D
  works. A procedure outside `DecidesSat` is not claimed to have a read set. -/
theorem every_decider_has_readSet {D : ℕ → Bool} (hD : DecidesSat D) :
    (∀ (Γ : LangS) (m : ℕ) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK D cs)) ∧
    (∀ (m : ℕ) (t : Fin m → Bool), deciderSelK D (ptCons t) = {t}) ∧
    (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true) ∧
    (∀ (m : ℕ) (cs : List (Cons m)),
      (∃ t, t ∈ solSet cs) ↔ deciderCand D cs ∈ solSet cs) :=
  ⟨fun Γ _ cs => deciderSelK_settles hD Γ cs,
    fun _ t => deciderSelK_ptCons hD t,
    fun φ => satNat_iff_srch hD φ,
    fun _ cs => solSet_iff_deciderCand hD cs⟩

/-- machine level: if e meets FitsWith SatNat at k (stated, not claimed), its answers determine the same read set,
  and the 1-bit answer / solutions are recovered from it. -/
theorem every_machine_has_readSet {e k : ℕ} (hfit : FitsWith SatNat e k) :
    (∀ (Γ : LangS) (m : ℕ) (cs : List (Cons m)),
      SettlesInst Γ cs (deciderSelK (machineB e k) cs)) ∧
    (∀ (m : ℕ) (t : Fin m → Bool), deciderSelK (machineB e k) (ptCons t) = {t}) ∧
    (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔
      φ.eval (asgOf (srch (machineB e k) φ φ.vars [])) = true) ∧
    (∀ (m : ℕ) (cs : List (Cons m)),
      (∃ t, t ∈ solSet cs) ↔ deciderCand (machineB e k) cs ∈ solSet cs) :=
  every_decider_has_readSet (machineB_decides hfit)

/-- the target's own 1-bit answer has this read set (no premise). -/
theorem target_has_readSet :
    (∀ (Γ : LangS) (m : ℕ) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK targetD cs)) ∧
    (∀ (m : ℕ) (t : Fin m → Bool), deciderSelK targetD (ptCons t) = {t}) ∧
    (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔
      φ.eval (asgOf (srch targetD φ φ.vars [])) = true) :=
  ⟨(every_decider_has_readSet targetD_decides).1,
    (every_decider_has_readSet targetD_decides).2.1,
    (every_decider_has_readSet targetD_decides).2.2.1⟩

/-! ### the reading as a theorem -/

/-- the reading: representing a correct
  target-answering procedure by its read set is forced by the official 1-bit target. Every correct decider D
  (and every machine meeting FitsWith SatNat at k, stated not claimed) yields, via the official self-reduction
  search alone, a read set that settles every instance (`SettlesInst`), is {t} at ptCons t, and from which the
  official 1-bit answer and the solutions are recovered exactly. Relative to such procedures the read-set
  representation neither adds nor loses anything; every such procedure has this read set and cannot avoid it.
  Scope: only procedures that are correct 1-bit answerers (`DecidesSat` / `FitsWith SatNat`); a procedure outside
  that class is not claimed. Nothing is assumed about how the procedure works. Neither end. -/
theorem readSet_forced {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (hm : 1 ≤ m) :
    (∀ (Γ : LangS) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK D cs)) ∧
    (∀ t : Fin m → Bool, deciderSelK D (ptCons t) = {t}) ∧
    (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true) ∧
    (∀ cs : List (Cons m), (∃ t, t ∈ solSet cs) ↔ deciderCand D cs ∈ solSet cs) ∧
    (∀ cs : List (Cons m),
      (∃ t, t ∈ solSet cs) ↔
        ∃ t, Clo envOfSat (↑(deciderSelK D cs) : Set (Fin m → Bool)) t ∧ t ∈ solSet cs) ∧
    ((∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧
        deciderSelK D cs ≠ deciderSelK D cs') ∧
      ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m →
        (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧
          (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧
          ∀ i t, t ∈ compTaskI C i → t ∈ deciderSelK D (ptCons t)) := by
  have hS : ∀ cs : List (Cons m), InstOf envOfSat cs → SettlesInst envOfSat cs (deciderSelK D cs) :=
    fun cs _ => deciderSelK_settles hD envOfSat cs
  have hsmall : ∃ cs0 : List (Cons m), InstOf envOfSat cs0 ∧ (deciderSelK D cs0).card < 2 ^ m :=
    ⟨[], fun c hc => by simp at hc, by rw [deciderSelK_card]; exact Nat.one_lt_two_pow (by omega)⟩
  exact ⟨fun Γ cs => deciderSelK_settles hD Γ cs, fun t => deciderSelK_ptCons hD t,
    fun φ => satNat_iff_srch hD φ, fun cs => solSet_iff_deciderCand hD cs,
    fun cs => solSet_iff_deciderSelK hD envOfSat cs, chainI (deciderSelK D) hS hsmall⟩

/-- machine-level packaging of `readSet_forced`. -/
theorem readSet_forced_machine {e k m : ℕ} (hfit : FitsWith SatNat e k) (hm : 1 ≤ m) :
    (∀ (Γ : LangS) (cs : List (Cons m)),
      SettlesInst Γ cs (deciderSelK (machineB e k) cs)) ∧
    (∀ t : Fin m → Bool, deciderSelK (machineB e k) (ptCons t) = {t}) ∧
    (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔
      φ.eval (asgOf (srch (machineB e k) φ φ.vars [])) = true) :=
  ⟨(readSet_forced (machineB_decides hfit) hm).1,
    (readSet_forced (machineB_decides hfit) hm).2.1,
    (readSet_forced (machineB_decides hfit) hm).2.2.1⟩

/-- chainR: the reading is a theorem; with chainI's conclusion for the forced read set. Neither end. -/
theorem chainR {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (hm : 1 ≤ m) :
    (∀ (Γ : LangS) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK D cs)) ∧
    (∀ t : Fin m → Bool, deciderSelK D (ptCons t) = {t}) ∧
    (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true) ∧
    ((∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧
        deciderSelK D cs ≠ deciderSelK D cs') ∧
      ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m →
        (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧
          (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧
          ∀ i t, t ∈ compTaskI C i → t ∈ deciderSelK D (ptCons t)) :=
  let h := readSet_forced hD hm
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

theorem verumR : ClayDerivesRuleH ⊤ := verumK

end ReadSetTheorem
end PCNPStep2
