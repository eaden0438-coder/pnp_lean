# assessment (with): the projection construction itself, 1 bit per step

File: checks/draft_onebit.lean (copy of draft_limit.lean + section OneBit).
Compile: 0 error, 0 sorryAx. The new theorems use a subset of [propext, Classical.choice, Quot.sound]. Committed
files, 34c1dc8, φ_Clay, acceptsWithin, the build and the paper are untouched.

## Encoding
- PolSettlesNothing Γ: every round of the environment's supplied operations (its polymorphisms combining candidate
  solutions; roundStep) returns the given candidates. One round = one application, counted per step.
- retention97 Γ := 1 if PolSettlesNothing Γ, else stepRetention Γ 1. MeetRound97 / Last97 / ClayDerives97 use
  ResidualOpen (retention97 Γ). There is no free ratio parameter. The chain needs only retention > 0, and the size
  does not matter (residual_open_all holds for every ρ > 0).

## Theorems
- polSettlesNothing_of_only / _cnf / _presents: only projections ⇒ the construction settles nothing (any n, any
  candidates). polSettles_rounds: unchanged after every finite round.
- polSettlesNothing_noSchaefer: if it settles nothing, none of the six is supplied. Proved with explicit candidates at
  n = 3: majority/minority of 100, 010, 001; AND/OR of 100, 010; constants of 111 / 000.
- absorbs_not_polSettles, schaefer_construction_folds: the six settle a new candidate in round 1 (the loss is folded
  into the first compression), and retention97 = 0.
- proj_construction_keeps_residual (CORE): with only projections, after every finite round the residual is unchanged and
  nonempty, and the retained fraction is 1 > 0. This is a theorem.
- retention97_cnf, retention97_only, retention97_noSchaefer: retention 1 for 3-SAT, every presentation and NAE.
  amount_link_cnf97: ρ = 0 is impossible for 3-SAT. This closes the witness, because retention is no longer a
  parameter.
- no_last97, staged_97, last97_whitebox, last97_n_one, absorbed_last97, six_step1_free97, cnf_blocked97_free,
  nae_blocked97_free, clayDerives97_verum.
- sat_side_chain_97 / _cnf / _presents / _nae: neither end, only hCon.
- reads_vs_pol: instance-bit reads build a solution writer at every n, while the projection construction gives ∅ from ∅.

## Audit of sat_side_chain_97_cnf
(R) 9 (loop shape now MeetRound97 / Last97 / ClaySteps97 / ClayDerives97).
(T) 9: CutFreeForm, SecondCompressionTask, NoSchaefer, polymorphism vocabulary, LangS etc., Step1Direct/AbsorbsLoss,
ResidualOpen, roundStep/roundSet (the construction the environment supplies: Pol applied to candidates, B2
roundStep_cnf), PolSettlesNothing (polSettlesNothing_of_only, polSettlesNothing_noSchaefer).
(S) 1, now a different sentence: retention97's identification "the round's computation amount is counted through the
environment's supplied construction (Pol combining candidate solutions), so a construction that settles nothing retains
the whole amount".

Why this is (S):
- What is a theorem: for the projection construction, at 1 bit per step, the residual is never folded at any finite
  round, and ρ > 0. This is a statement about the construction the environment supplies, at the target layer. It is not
  a statement about all machines: no machine quantification, no lower bound, no ¬InP shape.
- What is not a theorem: that the target's computation amount (the 1-bit step count of rule 1.1) is counted only
  through this construction. Rule 1.1 allows a 1-bit step to read ANY cell, including instance cells. Instance reading
  is kept out here only by defining the amount through roundStep, which combines candidate SOLUTIONS by Pol. 1.1–1.3 do
  not say that, so keeping instance reads out is a stipulation, not rule encoding.
- If instance reading is included among the environment's operations (reads_vs_pol / read_bridge_counterexample):
  reads build a correct solution writer at every finite n, so at every white-box n the construction settles the
  residual and the retention would be 0 at each n. The remaining question would then be how the count of such reads
  grows with n compared with n^k+k. That is exactly the machine lower-bound / "∀ machine ¬fits" shape, which is banned.
  So, on this route, including reads cannot reach (S) = 0 without a banned statement. Excluding reads reaches the theorem
  only by the stipulation above.

## Notes
- NAE: retention97 = 1 is derived by case analysis (either branch gives 1 under NoSchaefer). The branch where NAE's
  complement operation settles new candidates uses stepRetention's nonzero branch, which is still the sentence for
  NAE-type environments (neither only-projections nor one of the six). 3-SAT and every presentation do not use it.
