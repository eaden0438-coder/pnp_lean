# SAT-side chain (1)–(4) composed (after redirect) (scratch)

File: `checks/draft_ownloop.lean` (copy of draft_dichotomy.lean + sections OwnLoop, Chain).
It compiles with no sorry; axioms [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8, the build,
φ_Clay and acceptsWithin are untouched. The padding route (section OwnLoop) is kept only as a record; per
 it is not part of the chain.

## Composed theorem: `sat_side_chain (hCon)`
Conjuncts:
1. `OnlyProjectionsS cnfLangS`, and every round producing something new is own work (`new_imp_own_cnf`), and
   `¬DischargedEnv satFormula`. The environment supplies nothing.
2. + 3. For every PA proof of σ_SAT and its cut-free form there is a delivery step d (n free, k fixed first) where:
   - delivery reduces to the own process on THAT step's data:
     GoalDelivered ↔ OwnProcessDelivers (exsData …), via `secondStep_necessary`. This is step 2 given step 1's goal;
   - that goal is SecondCompressionTask (exsData …) (命题 A (iii), `secondCompressionTask_exs`).
4. ¬OwnProcessDelivers at that step (no last round, `ownProcess_no_last`), and
   ¬ClayDerivesF satFormula σ_SAT ∧ ¬ClayDerivesF satFormula (∼σ_SAT).
Companions: `twoSAT_side` (majority uniformly sound, DischargedEnv, any PA proof derives) and `nonempty_side`
(on a single white-box n the goal is delivered, also in SAT's environment; ⊤ derivable).

## Where Lean makes the encoding differ from (1)–(4), honestly
- (2) is encoded by the meaning of step 2: `OwnProcessDelivers xa kb t0` takes the delivery step's own data, so
  step 2 is given step 1's goal by construction. It is not a hypothesis of any theorem. In Lean it is the
  definition of OwnProcessDelivers (plus GoalDelivered's two sources), i.e. paper 2.2.1 steps 3–4 written into
  the clause, not derived from a separate statement.
- (1) feeds the chain through `not_dischargedEnv_sat` (every presentation of SatNat contains all 3-clause
  relations ⇒ projection-only ⇒ no closure op). `onlyProjections_cnf` and `new_imp_own_cnf` appear as conjuncts,
  but the step "environment supplies nothing ⇒ delivery is own" uses `secondStep_necessary` on ¬DischargedEnv,
  not the round-map lemmas directly.
- The ≠ end uses the negation step's data (`secondCompressionTask_target`), the same chain via `clay_ne_endF`.
- No ¬InP satFormula, no "∀ machine ¬fits", no lower bound: the chain section mentions neither acceptsWithin nor
  InP. Shortcuts stay usable: `nonempty_side`, `ownProcess_bounded`, `own_round_can_deliver`.
