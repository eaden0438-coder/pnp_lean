# draft: environment language from satFormula; admissible delivery operators

File: `checks/draft_admissible.lean`, which is draft_access.lean plus sections EnvA and
Admissible. Commits: d9a9277 (part A), then part B.
No sorry. Axioms: propext / Classical.choice / Quot.sound. No models, soundness or completeness, and no machine
quantification. Committed files, φ_Clay, acceptsWithin, the build and 34c1dc8 are untouched.

## (A) The environment language from satFormula (theorems, formula evaluation only)
- `satFormula_csp`: satFormula.Evalb ![x] ↔ SATΓ cnfLangS x (the decoded instance is satisfiable as a CSP).
- `PresentsSat Γ` := ∀ x, satFormula.Evalb ![x] ↔ SATΓ Γ x. `presentsSat_cnf` gives one such Γ.
- **`threeSAT_sub_of_presents`**: EVERY presentation Γ of satFormula contains all 3-clause relations.
- `presents_onlyProjections`: so its polymorphisms are projections only.
- The chain takes Γ with `PresentsSat Γ` only. The language is read off satFormula, not chosen.

## (B) Admissible delivery operators and the upper bound
- `DOp := (Γ : LangS) → (n : ℕ) → Set (Fin n → Bool) → Set (Fin n → Bool)`.
- `DInvariant D` (i): D depends on Γ only through the pp-closure ⟨Γ, =⟩.
- `DCorrect D` (ii): for every instance relation R ∈ ⟨Γ, =⟩ (auxiliary variables allowed), if the candidates
  are solutions, so is everything D delivers.
- `Admissible D` := DInvariant D ∧ DCorrect D.
- **`admissible_le_forced`**: D Γ n T ⊆ relClosureS Γ T.
- **`forced_presents`**: in any presentation of satFormula, relClosureS Γ T ⊆ T (lift from the 3-clauses plus
  relClosure_threeSAT, i.e. Galois and projections only).
- `admissible_sat`, `dSet_sat`, **`no_deliveredD_sat`**.
- `ClayStepsD` / `ClayDerivesD` are keyed to the accessForm step.
- **`sat_side_chain_admissible hCon n hn Γ hΓ D hD`**: for every presentation Γ and every admissible D,
  ¬ClayDerivesD σ_SAT and ¬ClayDerivesD ∼σ_SAT. Only hCon is used. The chain does not use (i).

### Positive side and non-triviality
- `opD f` (add f's outputs when f preserves Γ), `opD_admissible`, `closedS_congr`.
- `idD`, `idD_admissible`.
- `twoSAT_admissible_delivers` (majority on the 2-SAT sample).
- `ones_admissible_delivers` (constant 1 from the empty start).
- `nonempty_admissible` (a white-box n is delivered), `clayDerivesD_verum` (every D gives ⊤).
- `admissible_nontrivial`: majority is admissible and genuinely adds a candidate in 2-SAT.

## Remaining clause beyond the Clay-rule encoding and the target's correctness requirement (verbatim)
> "A delivery operator receives only the environment language Γ and the current candidates T as input, not the
> instance's constraint list itself. Hence its correctness is required for every instance over ⟨Γ, =⟩ whose
> solutions contain T."

In Lean this is the type `DOp`: D has no instance argument, and DCorrect quantifies over all R ∈ ⟨Γ⟩.

This is not derived from the access theorem. deliveryStep_access shows that the step's formula contains only
polyBoundGraph / acceptsWithinFormula / satFormula plus terms, but the terms include the input x, i.e. the
instance. A D that also took the instance and were required to be correct only on that instance could deliver
Sol(I) directly. The upper bound would then no longer follow, and requiring it would be the SAT∉P shape.
So the point where "the step accesses only the environment's relations, not the particular instance's
constraints" enters is exactly this clause. Correctness (ii) itself is the target's requirement (agreement with
SatNat via targetReq). The universal quantification over instances comes only from this input restriction.
