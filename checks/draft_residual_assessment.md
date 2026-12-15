# assessment: the next round is the residual's task (residual arithmetic)

File: checks/draft_residual.lean (copy of draft_step1.lean + section Residual).
Compile: 0 error, 0 sorryAx. All 23 new theorems use only [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8,
φ_Clay, acceptsWithin, the build and the paper are untouched.

## Encoding (target layer, no process/cost in the clause)
- ResidualOpen ρ xa kb i: on the target's unbounded n-range at the fixed k, the residual amount ρ^(i+1)·W is not within n^k+k.
- stepRetention Γ ρ := 0 if Step1Direct Γ (the six), else ρ: the fraction step 1 leaves.
- MeetRound92.again: a further round exactly while ResidualOpen (stepRetention Γ ρ) xa kb i, i.e. the current round's
  residual is not within the limit (2.2.1 steps 3–4 with 1.3). The trigger is now the residual's amount; Task2 is gone.
- ClaySteps92 / ClayDerives92 take ρ; the chain is proved for EVERY ρ > 0 (no ratio is fixed).

## Theorems
- residual_open_all: ρ > 0 ∧ SecondCompressionTask ⇒ ResidualOpen ρ at every round i. residual_one_percent: ρ = 1/100.
- residual_zero: ρ = 0 ⇒ no residual task. residual_window / residual_iff: for ρ > 0, ResidualOpen ⇔ SecondCompressionTask.
- no_last92: without the six and ρ > 0, no last round, DERIVED from residual_open_all (not from a constructor premise
  that asserts persistence).
- step1_completes92, six_step1_free92: the six close at round 0 at free n (zero residual), no round 1.
- staged_92: bounded n-range → last round at step 1; unbounded → no last round. last92_whitebox, last92_n_one.
- sat_side_chain_92 (hCon, any Γ without the six, any ρ > 0), _cnf, _nae, _presents; clayDerives92_verum;
  cnf_blocked92_free, nae_blocked92_free.
- Satisfiability check: Last92 holds at white-box data, bounded ranges and for the six at free n, so the clause is not empty.
- residualOpen_iff_unbounded (honest check): ResidualOpen ⇔ unbounded n-range at the fixed k.

## Audit of sat_side_chain_92_cnf
No CProc / cost / instance family / opsAt / schaeferSix / Task2 in the closure.

(R), 9: φ_Clay group; acceptsWithinCheck + TM; polyBound, inputLen; SAT encoding; accessMatrix/accessForm; negTargetBody;
exsData, targetData, stepU, meets; derivation bookkeeping; loop shape MeetRound92/Last92/ClaySteps92/ClayDerives92. The
`again` condition is now the rule "what remains is not within n^k+k ⇒ it must be made to fit again" (2.2.1 steps 3–4, 1.3).

(T), 7: CutFreeForm; SecondCompressionTask; NoSchaefer; polymorphism vocabulary; LangS/cnfLangS etc.; Step1Direct
(six_backed_all); ResidualOpen (residual_iff).

(S), 1:
- stepRetention's nonzero branch: "with none of the six supplied, step 1 leaves a positive fraction ρ of the amount"
  (nonzero loss). What is theorem-backed is the SET level: in SAT's environment the construction adds no entry (eSet_sat,
  entryP_empty_of_proj), so the residual set equals the goal and is nonempty. Passing from "residual set nonempty" to
  "a positive fraction of the amount W remains" is not stated by 1.1–1.3 and not derived. The chain does not depend on
  the size of ρ (it is proved for every ρ > 0); only on ρ ≠ 0 when the six are absent.

## Notes
- The residual arithmetic is short (residual_open_all is one line) because W in SecondCompressionTask is existential and
  the task is quantified over every ratio r > 0. residualOpen_iff_unbounded shows the residual's task carries exactly the
  unbounded n-range at the fixed k. W is not bound to a definite amount function of n. Making W a fixed function of n,
  independent of k, while keeping residual_open_all would require that function to outgrow every n^k+k. Stated as an
  amount for processes, that is the banned machine lower-bound shape, so it is kept out.
- Compared with: the (S) moved from "not done directly ∧ second compression ⇒ another round" (the loop trigger) to
  the single nonzero-loss link. Persistence of the residual is a theorem; the loop's trigger is the rule.
