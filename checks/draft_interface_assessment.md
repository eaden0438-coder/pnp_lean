# delivery wired through the only interface (projection) (scratch)

File: `checks/draft_interface.lean` (copy of draft_ownloop.lean + section Interface). It compiles
with no sorry; axioms [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8, the build, φ_Clay and
acceptsWithin are untouched. The new section uses none of GoalDelivered, DischargedEnv, secondStep_necessary,
OwnProcessDelivers, InP or acceptsWithin (grep 0).

## Theorems
- `connection_dichotomy_cnf`: any connection g to SAT's environment either hooks in (a polymorphism), in which case
  it hands back an input unchanged and the round changes nothing (roundStep = T), or it does not hook in (own
  work). Built from delivery_dichotomy + sound_round_proj_cnf + roundStep_cnf.
- `same_goal_every_round`: the round task at every round equals round 0's (from roundTask_same_cnf).
- `ClayStepsI` / `ClayDerivesI Γ G S φ`: every delivery step (∃t, ∀t, negation) must reach a last round of the
  single round loop `lastMeetAtS` (interface rounds = polymorphism rounds; counted own rounds = `again`).
  There is no disjunction of sources.
- `sat_side_chain' hCon G S hG`: projection-only; the connection dichotomy; for every PA proof of σ_SAT a delivery
  step whose round task is the same at every round, where SecondCompressionTask holds (命题 A (iii)) and there is
  no last round; and ¬ClayDerivesI σ_SAT ∧ ¬ClayDerivesI (∼σ_SAT).
- `twoSAT_interface`: on the SAME interface clause, 2-SAT's majority hooks in and closes the residual (sample
  instance), so a last round exists.
- `clayDerivesI_verum`, `nonempty_interface`: ⊤ is derivable, and a single white-box n is delivered in SAT's
  environment.
- Kept: `sat_side_chain`, `twoSAT_side`, `nonempty_side` (old wiring).

## Where the old wiring is still needed, honestly
- The SAT side no longer uses the GoalDelivered disjunction. The case split is on a real property (polymorphism
  or not), and both branches land in the same loop with the same (xa, kb).
- New premise hG : (residual G S).Nonempty: G, S are the delivery instance, still unwired (: do not wire S
  yet). It says the goal is not already among the starting candidates. Without it (G ⊆ S) every environment
  closes at round 0. It is about the instance, not about machines.
- 2-SAT for an ARBITRARY PA proof still goes through the old `twoSAT_side` (ClayDerivesF via DischargedEnv). On
  the interface clause, 2-SAT is shown only for the sample instance (`twoSAT_interface`). A general 2-SAT pass
  on ClayDerivesI needs the G/S wiring (local-consistency start).
- The own branch: own work enters as the loop's counted `again` rounds, which do not add candidates. That is the
  meaning of step 2 (it runs step 1's goal), carried by the loop's shape rather than by a separate theorem.
