# draft: route invariance, then G/S wiring

Files: `checks/draft_route.lean` (section `Route`), `checks/draft_gs.lean` (copy + section `GS`).
Axioms: everything listed below uses only `propext, Classical.choice, Quot.sound` (some fewer). No sorry.
Committed files, 34c1dc8, the build, φ_Clay, acceptsWithin untouched.

## Route invariance 
- `CertifiedFree Γ g` (g sound on every instance at every size) and `certifiedFree_iff : CertifiedFree ↔ UniformlySound`.
- `routeStep / routeSet`: one round along any route g (any arity, any bit rule).
- `routeStep_cnf`, `routeSet_cnf`: in SAT's environment, every route leaves the candidates unchanged.
- `route_invariance : DeliveredR cnfLangS g G S xa kb t0 ↔ GoalCond G S xa kb t0` for EVERY g.
  GoalCond depends only on the step data and (G, S), not the route.
- `own_branch_goal`, `env_branch_goal`: both branches of the dichotomy are theorems (instances of route_invariance).
- `goalCond_not_constant`: GoalCond is closed for a finished instance and has no last round at free data.
- `twoSAT_route`: in 2-SAT, majority delivers where GoalCond does not, so the route matters there. Invariance holds only for SAT.
- `ClayStepsR / ClayDerivesR`: each delivery step needs SOME route that delivers. No GoalDelivered disjunction.
- `sat_side_chain'' hCon G S hG`: OnlyProjections, invariance for all routes, the σ_SAT delivery step carries
  SecondCompressionTask and no route delivers it, ¬ClayDerivesR σ_SAT, ¬ClayDerivesR ∼σ_SAT.
- `clayDerivesR_verum`, `nonempty_route` (a single white-box n is delivered along any route).

## G/S wiring 
- `Con Γ n`, `SolI I` (G := the instance's solutions), `LCfull I` (consistent with some constraint).
- `sol_subset_lc`: every solution is locally consistent, so G ⊆ S.
- `lc_full_trivializes`: so with S := local consistency on FULL assignments the residual is empty, and the goal
  closes at round 0 in every environment, SAT's included. **hG cannot be a theorem for this S.** Encoding gap:
  local consistency is a family of PARTIAL assignments (pairs/constraints), while G consists of full assignments.
  The rounds have to assemble partial assignments into full ones, and the current round model (`Fin n → Bool`
  only) cannot say that.
- `clauseInst n hn`, `allTrue_sol`, `hG_empty_start`: with S := ∅ (no assignment given before the work), hG is a
  theorem at every n ≥ 3 (the instance x₀∨x₁∨x₂). This is an instance construction only, with no machine.
- `sat_side_chain_wired hCon n hn`: ¬ClayDerivesR for σ_SAT and ∼σ_SAT with G, S wired, no hG premise.
- `routeSet_two_empty`: but S := ∅ also blocks 2-SAT, because no route produces anything from ∅. So (2) needs
  the partial start.

## (2) 2-SAT in general: not proved. What remains
Statement to prove after the type change:
candidates = partial assignments on ≤2 variables, S := the (2,3)-consistent family of the instance.
Round = majority applied to partial assignments, plus assembly.
Theorem: for a majority-closed Γ (2-SAT), if S is nonempty on every pair, then the assembled family contains a
full solution (Baker–Pixley / Jeavons–Cohen–Cooper: majority ⇒ 2-decomposable, strict width 2).
For SAT's language (projections only), assembly adds no full assignment that was not already present.
Remaining work: a new partial-assignment round type, (2,3)-consistency as a definition, the Baker–Pixley
decomposition proof, and re-proving route invariance on the new type. Estimate: several days.
Horn would follow the same path with AND (arc consistency, width 1).

## (3) XOR
Not covered by local consistency: affine relations have unbounded width. They need Gaussian elimination
(Mal'cev x⊕y⊕z). Marked in the file.

## Ban check
No theorem of the form ∀ machine ¬fits or ¬InP SAT. No lower bound. The S := ∅ chain is not empty:
`clayDerivesR_verum`, `nonempty_route`.
