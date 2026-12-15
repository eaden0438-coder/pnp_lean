# assessment: the task is completed in its environment; instance reading folded in

File: checks/draft_inenv.lean (copy of draft_onebit.lean + section InEnv).
Compile: 0 error, 0 sorryAx. New theorems use only [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8,
φ_Clay, acceptsWithin, the build and the paper are untouched. All results are kept, and the endpoint chain
sat_side_chain_inEnv = sat_side_chain_97_cnf uses only hCon.

## Theorems
- reading_completes_whitebox: at every white-box n, reading the instance completes. Each output bit is a finite read
  tree, and the written assignment is a solution whenever one exists (paper 1.6/1.7).
- reading_adds_no_pol: reading adds no operation to the construction. Pol(3-SAT) is still projections, the rounds are
  unchanged, and retention97 = 1.
- inEnv_staged: at the target layer, for any route, each white-box n (n = 1 included) closes at round 0 with no round 1.
  At free n the step data is SecondCompressionTask and there is no last round.
- readRetention / readRetention_zero (audit): if the reading route is counted in the environment, the retained fraction
  is 0 at EVERY white-box instance.
- two_counts: side by side, the construction retains 1 and the reading route retains 0 at each white-box instance.

## 1. Is "completed in its environment" rule encoding?
Part of it is. Task = SAT(Γ) with Γ = 3-SAT's clauses is the Clay setting (R). The environment supplies Pol(Γ) =
projections, which is a theorem (T). But "completed in the environment" is rule encoding only if it includes everything
a 1-bit step may do under 1.1, and that includes reading instance cells. Counting completion only through the
construction (Pol combining candidate solutions) is the (S); this round does not change it.

## 2. Folding reading in
- White-box n: reading completes (theorem), and the clause closes at round 0 (theorem). Consistent with 1.6/1.7.
- Free n: the clause's data at free n is SecondCompressionTask (theorem, 命题 A). That part is route-independent.
  "No last round" at free n then comes from ResidualOpen(retention97 = 1), and that 1 is the construction's count.
- The reading route's own retained fraction is 0 at each white-box instance (readRetention_zero). A positive retained
  fraction for the reading route at free n is not a set-level or per-n fact. It would be a statement that the count of
  reads cannot be brought within n^k+k as n grows: "∀ reading process ¬fits", the machine lower-bound shape. That is
  banned, so it is not stated.
- step1_is_step2_goal does not supply it either. Its loop MeetRoundD carries the persisting sentence in `again` (
  audit), so using it for the reading route would only restate the persisting sentence.

## Audit of sat_side_chain_inEnv (= sat_side_chain_97_cnf)
(R) 9, (T) 9, (S) 1. readRetention is an audit-only definition and is not in the chain's closure.
(S): retention97's identification, the same as: "the round's computation amount is counted through the
environment-supplied construction (Pol on candidates); instance reads are not counted".
Precise reason: once reading is folded in, the per-n facts give retention 0 at every white-box n, and they give no
positive fraction at free n. Getting a positive fraction at free n for the reading route requires "∀ reading process
¬fits", which is banned. Excluding reading keeps the theorem, but only through this stipulation. On the routes examined
here, (S) = 0 is not reachable without a banned statement.
