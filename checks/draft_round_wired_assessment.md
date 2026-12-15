# assessment: round-indexed loop wired into the chain + definition audit

File: checks/draft_round_wired.lean (copy of draft_def_audit.lean + section Round). Commit f18cb8e.
Compile: 0 error, 0 sorryAx. Every new theorem uses only [propext, Classical.choice, Quot.sound]
(roundStepA_only uses only [propext, Quot.sound]). Committed files, 34c1dc8, φ_Clay, acceptsWithin, the build and the paper are untouched.

## New objects
- roundStepA / roundSetA:'s round maps on official CNF assignments ℕ → Bool.
- goalOf x: the satisfying assignments of the CNF that x encodes, i.e. G fixed by the official target from the step's x.
  Theorem: goalOf_nonempty_iff (nonempty ↔ SatNat x).
- oneBitS: start family fixed by a rule reading of 1.1 (at most one bit written from blank). aStar_not_oneBit + aStar_mem_goal
  show it does not contain G (no S ⊇ G trivial choice).
- RoundOpenA Γ S xa kb i: one coupled predicate. Along the unbounded n-range at fixed k there are n where goalOf(x) \ roundSetA Γ S i
  is nonempty. roundOpenA_window: it implies SecondCompressionTask.
- MeetRound87 / Last87: the loop with `again` keyed on RoundOpenA at round i. Delivered87 = DeliveredC ∧ Last87.
  ClaySteps87 / ClayDerives87 have the same shape as ClayStepsSch.

## Theorems
- (1) roundStepA_only, roundSetA_only, roundOpenA_same_only, last87_only_iff: in every projection-only environment
  (CNF, every presentation) round i+1 carries the same task as round i, and Last87 ⇔ task closed at round 0 ∧ t0 fits.
- roundStepA_sub_oneBit, roundSetA_sub_oneBit: in every environment containing the 2-clause ¬x∨¬y (negNeg2_cnf, negNeg2_two,
  negNeg2_horn) the rounds stay inside oneBitS.
- witC_long, aStar_mem_goal, freeData_exs, freeData_target, freeData_free, roundOpenA_free: on free step data the task is open at
  every round in those environments.
- (3) staged_cnf (3-SAT, fixed k): every bounded n-range → last round; the unbounded range → no last round. last87_whitebox:
  white-box n (any Γ, including n = 1) → last round. Stated only as last round / no last round.
- (4) sat_side_chain_round (hCon, any Γ containing ¬x∨¬y), sat_side_chain_round_cnf: neither end. clayDerives87_verum: ⊤ derivable.
  whitebox_delivered87: white-box delivery on the new loop.
- Diagnostics: twoSAT_blocked87_free, horn_blocked87_free (OVERBLOCKING: 2-SAT and Horn have no last round at free n either,
  so the k=170 / k=644 counted deliveries are not delivered on this loop); cnf_block87_independent_of_cost (DeliveredC holds
  for the declared-cost-0 process while Delivered87 is false for every process); nae_round_moves (NAE rounds are not the identity).

## gaps
- (a) rounds = polymorphism round maps: still a classification, not a rule. roundSetA_sub_oneBit shows that for 2-SAT/Horn the
  round maps never produce the witness, although their counted processes are delivered (twoSAT_deliveredC k=170,
  horn_deliveredC k=644). So round maps are not those environments' computation. Claiming it for all algorithms would be
  SAT∉P (banned). ENCODING GAP.
- (b) coupling: now one predicate (RoundOpenA). The residual is taken exactly at the n of the unbounded range where it is
  nonempty; roundOpenA_window. Resolved as an encoding; the reading "time task open ⇔ residual nonempty" is still the definition.
- (c) G is now fixed by the official target from x (R). S is fixed by the oneBitS rule, not S ⊇ G. But oneBitS is a rule
  reading, not a rule, and with it 2-SAT/Horn are overblocked. ENCODING GAP for S.
- NAE: naeLangS does not contain ¬x∨¬y, and its rounds move (nae_round_moves), so persistence is not proved for NAE on the new
  loop (it would need Post's classification: every polymorphism without the six is essentially unary). NAE stays blocked at
  free n only on the Schaefer loop (nae_blocked_free).

## Definition audit of sat_side_chain_round_cnf (dependency closure, same meta-traversal as)
(R), 10 groups:
1. φ_Clay group (SigmaSAT)
2. acceptsWithinCheck
3. polyBound, inputLen
4. SAT encoding group
5. accessMatrix/accessForm
6. negTargetBody
7. exsData, targetData, stepU, meets
8. derivation bookkeeping (StepOf, AncEqK, StopEqA, StopEqK, AncNeX, StopNeX, unshiftDeriv)
9. CCorrect
10. goalOf (official solution set of x; goalOf_nonempty_iff)

(T), 6:
1. CutFreeForm (hauptsatzForm)
2. constraint encoding: LangS, Con, SolI, clauseRel, cnfLangS, InstFam (satNat_iff_SATΓ)
3. Closed, ClosedS
4. negNeg2 (negNeg2_cnf/two/horn)
5. FreeData (freeData_exs, freeData_target)
6. witC, aStar (proof-only witnesses)

(S), 9:
1. roundStepA/roundSetA: "a round = Γ's polymorphisms applied coordinatewise to candidates" (gap a).
2. oneBitS: start family `{a | ∀ i j, a i = true → a j = true → i = j}` (gap c).
3. RoundOpenA: built from (S)1 and (S)2.
4. MeetRound87.again: `MeetRound87 … i W → meets xa kb W → RoundOpenA Γ S xa kb i → (∀ f, j f < stepU xa kb f) → MeetRound87 … (i+1) …`.
   Its 2.2.1 steps 3–4 part (task open ⇒ compute on) is rule-shaped. But "task open" is RoundOpenA, i.e. (S)1–2. The round is
   not a step of P and P's cost never enters it. It overblocks 2-SAT/Horn (theorems). So it is NOT reclassified to (R):
   roundTask_same_cnf / roundOpenA_same_only prove persistence of the round-indexed task once that task is defined; they do
   not prove that the delivering computation must take another round.
5. Last87, 6. Delivered87, 7. ClaySteps87: inherit (S)4. The chain uses no_last87_of_open at both ends; the DeliveredC part is never used.
8. ClayDerives87: shell is R (2.2.1 steps 3–4 framing), content inherits (S)7.
9. CProc.cost / DeliveredC: declared cost not tied to execution (zeroCost_deliveredC). Weakening direction; unchanged .

Precise statement: chain delivery is still rule-text delivery (DeliveredC) ∧ last round, and the block comes only from the
last-round conjunct, independent of P and its cost (cnf_block87_independent_of_cost). The block now comes from the
round-indexed theorem roundOpenA_free rather than from the Schaefer key. The same theorem also blocks 2-SAT and Horn.
The OnlyProjections / Schaefer keys and SC2S are no longer in the closure.
