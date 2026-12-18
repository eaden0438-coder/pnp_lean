# draft: delivery as "closing the goal with what the step can access"

File: `checks/draft_access.lean`, which is draft_claim.lean plus sections Galois, Access,
Rules, Glue and NonTriv.
Commits: 67d5449 (part 3), 68966fe (parts 1, 2 and the gluing), then the non-triviality checks.
No sorry. Axioms: propext / Classical.choice / Quot.sound. No models, soundness or completeness, and no machine
quantification anywhere.
Committed files, φ_Clay, acceptsWithin, the build and 34c1dc8 are untouched.

## (1) Syntactic access (theorems)
- `σ_SAT_matrix_access`: σ_SAT_matrix = accessMatrix polyBoundGraph acceptsWithinFormula satFormula (rfl).
- `ancEqA_moves`, **`deliveryStep_access hCon p hp`**: every cut-free proof of σ_SAT has an ∃t delivery step
  whose principal formula is exactly `accessForm polyBoundGraph acceptsWithinFormula satFormula w τ`, with
  w 0 = &m and m ∉ fv(w 1). The step is built only from the rule components (polyBoundGraph,
  acceptsWithinFormula), the environment component (satFormula) and the step's terms.
- `negTarget_access`: the step on the ≠ side is built from the same three components (rfl).
- `env_component`: the environment component is SAT(cnfLangS) (the existing formula spec).

## (2) The rule part supplies no compression (theorem)
`rules_supply_no_compression`:
- the rule components add no relation on the instance's bits (relClosure (L ++ []) = relClosure L);
- with an open task the rule loop has no last round;
- with no task, the step closes iff it meets the clock.

## (3) The Inv–Pol Galois connection (theorems, full Boolean version)
- `pp_of_pol` (the hard direction, Geiger / BKKR): if every polymorphism of L preserves R, then R is pp-definable
  from L ∪ {=}. Only the |R|-ary polymorphisms are used.
- `closed_eqRel2`: equality is preserved by every operation.
- **`galois_inv_pol`**: PPDefinable (= :: L) R ↔ every polymorphism of L preserves R.

## The new delivery clause and what is derived from it
- `relClosure L T` (the closure by accessible relations): t is forced from T if every relation pp-definable from
  the accessible components that holds on all of T also holds on t. **No operation g appears.**
- `relSet`, `MeetRoundA`, `DeliveredA`, `ClayStepsA`, `ClayDerivesA`: delivery = the goal closes in rounds where
  the candidates grow only by relClosure. `ClayStepsA` is keyed to the accessForm step given by (1).
- Derived:
  - **`relClosure_eq_polClosure`** (via pp_of_pol): access closure = closure along polymorphisms;
  - **`deliveredA_iff_route`**: access-based delivery = route-based delivery, in every environment L;
  - `polClosure_threeSAT`, `relClosure_threeSAT`, `relSet_threeSAT`;
  - **`route_invariance_access`**: DeliveredA threeSATLang G S ↔ GoalCond G S;
  - `no_access_delivery`.
- **`sat_side_chain_access_wired hCon n hn`**: ¬ClayDerivesA σ_SAT and ¬ClayDerivesA ∼σ_SAT, with
  G := solutions of x₀∨x₁∨x₂ and S := ∅. No hG, no route g, no per-substitution item.

## Non-triviality
- `twoSAT_access`: on the 2-SAT sample, majority (via polClosure ⊆ relClosure) forces 000, and delivery holds.
- `ones_access`: all-ones from the EMPTY start; the constant 1 is forced, and delivery holds.
- `nonempty_access` (a white-box n is delivered), `clayDerivesA_verum`.
- `access_empty_start`: in SAT's environment nothing is forced from ∅.

## aa691f1's truth-connection gap
**Removed.** DeliveredA has no "for every substitution f" item and no route g, so no PA-provable → true link is
needed anywhere. The restriction to polymorphisms is now a consequence of Galois (relClosure_eq_polClosure),
not a definition.

## The single remaining clause beyond the Clay-rule encoding (verbatim)
> "At the delivery step, the step closes its goal (G := the instance's solution set, starting from no given
> assignment, S := ∅) only through candidate assignments forced by the relations it can access: those
> pp-definable, with equality, from the environment component's relation language L (for satFormula:
> threeSATLang). The rule components contribute no relation."

In Lean, this is the definition of `relClosure` used in `MeetRoundA` / `ClayStepsA`, together with the choice
of the parameters L = threeSATLang, G and S.

What is a theorem and what is not:
- That satFormula is the ONLY environment component is a theorem (deliveryStep_access).
- That its predicate is SAT(cnfLangS) is the existing formula spec.
- The step from "satFormula" to "the Boolean language threeSATLang whose pp-closure is the accessible
  relations" is not derived from the syntax; it is the reading. cnfLangS and threeSATLang have the same
  polymorphisms (projections only), but that is not wired here.
- "Closing = forced by every accessible relation" is the gluing sentence itself. It is not a part of the 1.1/1.2
  encoding (the 1-bit count / one step per cell) that Lean can show.

## Ban check
No ¬InP SAT or ∀machine shapes, no lower bound, no emptiness. No wording on the ban list.
