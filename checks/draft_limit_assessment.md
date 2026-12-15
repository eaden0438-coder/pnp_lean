# assessment : loss absorbed by the environment's operation vs. only projections

File: checks/draft_limit.lean (copy of draft_residual.lean + section Limit).
Compile: 0 error, 0 sorryAx. All 13 new theorems use a subset of [propext, Classical.choice, Quot.sound]. Committed
files, 34c1dc8, φ_Clay, acceptsWithin, the build and the paper are untouched.

## Encoding
- AbsorbsLoss Γ := ¬NoSchaefer Γ: the environment's own Schaefer operation folds the loss into the first compression,
  so no residual is left for a second step (absorbsLoss_iff_step1: the same as Step1Direct).
- The loop and clause are unchanged from (MeetRound92 / Last92 / ClayDerives92). stepRetention is 0 when the
  loss is absorbed and ρ otherwise.

## Theorems
- onlyProj_not_absorbs, cnf_not_absorbs, presents_not_absorbs: only projections ⇒ nothing absorbs the loss.
- six_absorb: 2-SAT, Horn, dual-Horn, XOR, ones and zeros absorb it (backed by six_backed_all counted processes).
- loss_stays_set_cnf: in 3-SAT's environment the residual set of the goal is the same at every finite round r
  (roundSet_cnf). loss_stays_set_presents: for every admissible operator in every presentation the residual only grows.
- absorbed_last92: absorbed ⇒ last round at round 0 at free n, no round 1. notAbsorbed_no_last92: not absorbed and
  ρ > 0 ⇒ no last round.
- sat_side_chain_94 / _cnf / _presents: neither end, keyed on ¬AbsorbsLoss, which is a theorem for 3-SAT and every
  presentation. Only hCon.
- Kept: staged_92, last92_whitebox, last92_n_one, clayDerives92_verum, six_step1_free92, cnf/nae_blocked92_free.
- amount_link_not_from_sets (audit witness), see below.

## Audit of sat_side_chain_94_cnf
The same closure as sat_side_chain_92_cnf, plus AbsorbsLoss (T).
(R) 9, (T) 8 (adds AbsorbsLoss, backed by onlyProj_not_absorbs and six_absorb), (S) 1.

(S): "when the loss is not absorbed, the retained fraction ρ of the computation amount W is positive", i.e. the
nonzero branch of stepRetention. This is the step from the solution/set layer to the amount layer.

Why it is still (S), and not a theorem:
1. amount_link_not_from_sets proves, in Lean, that all set-layer facts about 3-SAT's environment hold together
   (OnlyProjectionsS, ¬AbsorbsLoss, residual set unchanged at every finite round). Yet with retained fraction 0 the
   clause closes at free n at round 0, and with 1/100 it is blocked. The set-layer facts do not mention the amount, so
   they cannot force ρ > 0.
2. read_bridge_counterexample: reading instance bits is also a projection, and projection-reads of INSTANCE coordinates
   build every function, including a solver that writes a solution whenever one exists. "Only projections" constrains
   the x-blind combination of SOLUTION coordinates (Pol), not the computation that reads the instance. So
   only-projections at the solution layer says nothing about how much computation remains.
3. W in SecondCompressionTask is existential (residualOpen_iff_unbounded), so the amount is not bound to any
   function of n.

Would reaching 0 need something banned? Yes, on every route visible here:
- Deriving ρ > 0 for the target's amount as a statement about computation means stating that whatever reads the
  instance cannot do the remaining work within n^k+k. That is the machine lower bound / ∀machine ¬fits shape.
- Defining the amount from the sets (e.g. ratio := card(residual set)/card(goal set), or an indicator of
  "residual set nonempty") would make positivity a theorem. But that definition is itself the link, a new artificial
  definition, and point 2 shows it does not describe computation.
So (S) = 1. The sentence stays exactly: "with no operation beyond projections to absorb the loss, a positive fraction
of the computation amount remains for the second compression".
