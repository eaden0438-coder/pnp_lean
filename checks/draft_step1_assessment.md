# assessment: step 1 at round 0 uses the environment's construction

File: checks/draft_step1.lean (copy of draft_round_fixed.lean + section Step). Commit 45ffa59.
Compile: 0 error, 0 sorryAx. New theorems use only [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8,
φ_Clay, acceptsWithin, the build and the paper are untouched.

## Encoding (target layer, no process/cost in the clause)
- Step1Direct Γ := ¬NoSchaefer Γ: the environment's construction supplies one of the six, so step 1 completes directly.
- Task2 Γ xa kb := ¬Step1Direct Γ ∧ SecondCompressionTask xa kb. This is step 2's task; its goal is step 1's goal.
  No round index: every round carries the same task. opsAt (S1) is gone.
- MeetRound91 / Last91 / ClaySteps91 / ClayDerives91: the 2.2.1 steps 3–4 loop and clause.

## Theorems
- last91_iff: 算完 ⇔ ¬Task2 ∧ t0 fits.
- step1_completes: with one of the six, a last round at ROUND 0 at every data, including free n; no round 1 exists, so no
  second compression arises.
- six_step1_free: 2-SAT, Horn, dual-Horn, XOR, all-ones and all-zeros complete step 1 at round 0 at free n.
- six_backed_all: their counted processes: pcProc k=170 (2-SAT, ones, zeros), hornProc k=644 (Horn), hornProc k=644
  (dual-Horn, NEW: gluedOr_correct, dual_decision, hornProc_correct_or, dualHorn_deliveredC), xorProc k=12.
- task2_noSchaefer, no_last91: without the six, step 2's task persists exactly when 命题 A hands the second compression.
- staged_91: bounded n-range → last round; unbounded → no last round. last91_whitebox, last91_n_one: white-box n
  (n = 1 included) closes at round 0 with no round 1.
- sat_side_chain_91 (hCon, any Γ without the six), _cnf, _presents, _nae; clayDerives91_verum; nae_blocked91_free.
- last91_cnf_iff: in SAT's environment Last91 ⇔ ¬SecondCompressionTask ∧ t0 fits, the same right-hand side as
  step1_is_step2_goal.

## Is step1_is_step2_goal theorem-backed, or does it hide the persisting sentence?
It hides it. Its loop MeetRoundD has `again : … → (residual G (DSet D Γ S i)).Nonempty ∧ SecondCompressionTask xa kb → …`.
The theorem then derives "delivery ⇔ ¬SecondCompressionTask ∧ t0 fits" from that constructor plus the theorem eSet_sat
(SAT's environment adds nothing by construction). The theorem-backed parts are:
- "the environment does not complete step 1 directly" (eSet_sat / entryP_empty_of_proj from onlyProjections_cnf);
- the hypothesis that the residual is nonempty.
The persisting direction ("not done directly ∧ second compression handed ⇒ another round") is MeetRoundD's `again`.
So step1_is_step2_goal cannot be used to derive the persisting direction without circularity. Task2 here has the same
content, and last91_cnf_iff shows the two agree.

## Audit of sat_side_chain_91_cnf (meta-traversal)
No CProc / cost / instance family / opsAt / schaeferSix in the closure.

(R), 9:
1. φ_Clay group
2. acceptsWithinCheck + Env.* TM
3. polyBound, inputLen
4. SAT encoding
5. accessMatrix/accessForm
6. negTargetBody
7. exsData, targetData, stepU, meets
8. derivation bookkeeping (StepOf, AncEqK, StopEqA, StopEqK, AncNeX, StopNeX, unshiftDeriv)
9. loop shape: MeetRound91, Last91, ClaySteps91, ClayDerives91 (2.2.1 steps 3–4)

(T), 6:
1. CutFreeForm
2. SecondCompressionTask
3. NoSchaefer
4. polymorphism vocabulary (Closed, ClosedS, ClosedL, ClosedP, op0..opMin, OnlyProjections(S), PPDefinable, Atom, ppRel,
   rel*, unitV)
5. LangS, Lang, ofLang, clauseRel, cnfLangS, threeSATLang
6. Step1Direct: the closing direction is backed for all six canonical environments by six_backed_all. Caveat: for an
   arbitrary Γ with one of the six the cost bound is proved only under bounded arity (pcProc Arity2, hornProc Arity3);
   this affects only non-triviality, not the chain.

(S), 1:
- Task2 as the trigger of MeetRound91.again: "step 1 not done directly by the environment ∧ SecondCompressionTask ⇒ the
  target requires a further round". In 3-SAT / presentations / NAE both conjuncts are theorems. The remaining stipulation
  is the IMPLICATION: that, when step 1 is not done directly, the unbounded n-range at fixed k (the Lean content of
  SecondCompressionTask; W is existential, secondCompressionTask_iff_unbounded) is a task that needs a further round.
  1.1–1.3 do not state it, and no theorem derives it (step1_is_step2_goal contains it in MeetRoundD.again). It cannot be
  made a theorem about computation without a lower bound (banned). This is exactly the content: 命题 A +
  unbounded n-range + no-last-round loop.
