# assessment: the delivered step count is the OUTPUT of the second-compression computation

File: checks/draft_output.lean (copy of draft_twomeasures.lean at 1d265f0 + section Output).
Compile: 0 error, 0 sorryAx. All new theorems use [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8,
φ_Clay, acceptsWithin, the build and the paper are untouched. No ¬fits, no "exceeds": 算不完 appears only as "no last
round".

## Correction of the justification
 said "by 1.1–1.3 alone a fitting step count already satisfies the rules". That is wrong under paper 2.2.1 steps
3–4 (1.2 the fitting process is itself a computation, 1.1 one step per cell, 1.3 its steps count within n^k+k;
2.2.4 point 8). A fitting count is not a free variable to hand over. It is the output of the second-compression
computation, and the equation reading_fits_iff_second_compression identifies the two.

## Encoding
DeliveredOut Γ xa kb c := meets xa kb c ∧ Last97 Γ xa kb c: the count fits AND it is the output of a completed run
(a last round) of the 2.2.1 steps 3–4 loop. ClayStepsOutput / ClayDerivesOutput use DeliveredOut at both ends.

## Theorems
- deliveredOut_none: without the six, at data handing the second compression, no count is a delivered output (no last
  round). deliveredOut_cnf_free, deliveredOut_nae_free.
- fitting_is_not_output: at free n a fitting function exists, and none of them is a delivered output. So the clause is
  not "no fitting count exists".
- deliveredOut_whitebox, deliveredOut_n_one: white-box n (n = 1 included) delivers at round 0. The clause is not empty.
- deliveredOut_six, six_deliveredOut_free: 2-SAT, Horn, dual-Horn, XOR, ones and zeros deliver at step 1 at free n
  (the loss is folded into the first compression; counted processes in six_backed_all).
- sat_side_chain_output / _cnf / _presents / _nae: neither end, only hCon. clayDerivesOutput_verum.
- Circularity: DeliveredOut contains no loop of its own. The loop's `again` is "the remaining amount is not within
  n^k+k" (R). Persistence is residual_open_all (theorem) with retention97 cnfLangS = 1 (theorem: projections settle
  nothing, and the environment identity is Galois). No ∀ process, no ¬InP, no lower bound.

## Audit of sat_side_chain_output_cnf
(R) 10: φ_Clay group; acceptsWithinCheck + TM; polyBound, inputLen; SAT encoding; accessMatrix/accessForm;
negTargetBody; exsData, targetData, stepU, meets; derivation bookkeeping; loop shape MeetRound97/Last97;
DeliveredOut/ClayStepsOutput/ClayDerivesOutput. The last two are classified (R) because 算完 = completed run of the
fitting computation, by paper 2.2.1 steps 3–4 / 2.2.4 point 8.
(T) 10: CutFreeForm; SecondCompressionTask; NoSchaefer; polymorphism vocabulary; LangS etc.;
Step1Direct/AbsorbsLoss; ResidualOpen; roundStep/roundSet; PolSettlesNothing; the environment identity
(env_identity_cnf / env_galois_threeSAT / leaving_env).
(S) 0 for what the 3-SAT chain uses. The sentence becomes (R) by the rule derivation. retention97's value
for 3-SAT is fixed by the PolSettlesNothing branch, which is a theorem.

Caveats, stated precisely:
1. retention97's else-branch (stepRetention Γ 1, the nonzero-loss sentence) is still a stipulation for
   environments that are neither only-projections nor one of the six (NAE-type). It sits syntactically in the
   definition, but for cnfLangS and every presentation that branch is never taken (theorem). NAE's blocking
   (sat_side_chain_output_nae) relies on it, so for NAE alone (S) = 1.
2. The (R) classification of "delivery = completed run with the residual's task closed" rests on the paper's rule
   reading (2.2.1 steps 3–4, 2.2.4 point 8). In Lean, ResidualOpen at free n is the unbounded n-range at fixed k with
   W existential (residualOpen_iff_unbounded). The Lean object is the target-layer task, not a measured process count.
