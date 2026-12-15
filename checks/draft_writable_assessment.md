# assessment: 写得下但是算不完 (writable, but not computed to completion)

File: checks/draft_writable.lean (copy of draft_identity.lean + section Writable).
Compile: 0 error, 0 sorryAx. New theorems use only [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8,
φ_Clay, acceptsWithin, the build and the paper are untouched. All prior results are kept, and
sat_side_chain_writable = sat_side_chain_97_cnf uses only hCon. No ¬fits anywhere: the reading route is GRANTED.

## Located earlier result
checks/dayone_models.lean: dayone_pure_math_one_step (math layer, unit free: SAT is one step, P=NP there),
dayone_block_under_clay, physics_model_exceeds_budget. (Its endpoint theorems still contain sorry and are not used.)
math_layer_writable restates the first one locally, with the one step ≤ n^k+k for every k.

## Theorems
- math_layer_writable: written in the math layer, within the window.
- reading_granted: the reading route writes a solution whenever one exists, at every white-box n.
- reading_by_cells: under 1.1 the block is read cell by cell. While j < U cells are read the rest is positive, and U is
  unbounded at fixed k ≥ 1.
- reading_round_task: at free n, the reading round's task is the residual's task, i.e. the second compression (命题 A),
  at every ρ > 0.
- reading_round_same_env: the reading round is in the same environment, so retention97 = 1.
- writable_exists: a count fitting n^k+k at every data exists, so the grant is satisfiable.
- writable_not_completed: GRANTED a reading count c that fits n^k+k at every data, the clause at free n still has no
  last round, while each white-box n (n = 1 included) closes at round 0.

## Honest audit of "the reading time must be compressed again"
writable_not_completed shows where the blocking comes from. It is NOT from the reading failing to fit: c fits at every
data by hypothesis. It is from ResidualOpen(retention97 = 1) at free n, i.e. from the target-layer residual with the
environment's retained fraction assigned to the reading round.
- Rule-derived (R/T): 1.2 reading is computation, 1.1 one cell per step, 1.3 counted in the same n^k+k; the reading
  round's data at free n is SecondCompressionTask (命题 A, theorem); the reading round is in the 3-SAT environment
  (theorem).
- Not rule-derived: that a reading round whose count already fits n^k+k at every data still leaves a positive
  fraction of the target's amount. By 1.1–1.3 alone, such a round satisfies the rules (counted, 1 bit per cell, within
  the window), and nothing more is required of it. Saying that something still remains for it is the pure-physics
  premise ("reading the compressed bit always leaves residual") carried in through retention97's value for the
  reading round. It is not a ¬fits statement about processes, and no lower bound appears. But it is a stipulation, not
  a rule.

## Audit of sat_side_chain_writable
(R) 9, (T) 10, (S) 1.
(S), exact sentence: "at free n the reading round's retained fraction of the target's amount is the environment's
(positive); reading steps do not settle the residual in the 3-SAT environment". This is the same content as's
(S), now located precisely: it is what makes a fitting writable route still have no last round. Removing it leaves two
options:
- the rules then let a fitting route close, and the = end is no longer blocked by the chain; or
- one adds that no reading route fits, which is the banned ∀-process shape.
