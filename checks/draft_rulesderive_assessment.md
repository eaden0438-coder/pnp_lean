# assessment: rules-only opening definitions; the 算完 clause derived as a theorem

File: checks/draft_rulesderive.lean (on e188e9f: copy of draft_envfromsentence.lean + section
RulesDerive). Compile: 0 error, 0 sorryAx. All 15 new theorems use [propext, Classical.choice, Quot.sound].
Committed files, 34c1dc8, φ_Clay, acceptsWithin, the build and the paper are untouched.

## Opening definitions (rules only, no machine)
- FitOpen xa kb: at the fixed k (Clay 1.3, k fixed once) the n the step's data ranges over is unbounded (each n a
  white box, 1.7).
- TaskHanded Γ xa kb := FitOpen ∧ ¬AbsorbsLoss Γ: the fitting task is handed, and the environment's construction does
  not fold it.
- FitDone Γ xa kb c (inductive), for a fitting process with count c (1.1) that is within n^k+k at every datum (1.3):
  * direct: no fitting task is handed;
  * fitted (1.2): the fitting process is itself a computation of the same task, and that fitting process is completed.
- ClayStepsRule / ClayDerivesRule (on envOfSat, read off σ_SAT). The opening definitions do not use DeliveredOut,
  Last97, MeetRound97, ResidualOpen, retention or a no-last-round statement.

## Derived (steps 3–4)
- fitDone_none: if the task is handed, the fitting process is never completed. Proved by induction on the rules: the
  fitting of the fitting is the same task, so no derivation is finite.
- fitDone_iff_direct: FitDone ⇔ ¬TaskHanded ∧ meets.
- fitDone_iff_deliveredOut: THE CLAUSE, DERIVED: FitDone Γ ⇔ DeliveredOut Γ (fits ∧ last round of the residual loop),
  for every Γ.
- clayStepsRule_iff, clayDerivesRule_iff: ClayDerivesRule ⇔ ClayDerivesS.
- sat_side_chain_rule: ¬ClayDerivesRule σ_SAT ∧ ¬ClayDerivesRule (∼σ_SAT), from hCon only, directly by fitDone_none. The
  clause, Last97 and retention97 are not in the chain's dependency closure; they appear only in the iff theorem.
- clayDerivesRule_verum; fitDone_whitebox, fitDone_n_one (not empty); fitDone_six, fitDone_2sat_sentence_free (the six
  and the 2-SAT sentence's environment complete directly at free n); fitDone_free_none, fitDone_nae_free.

## Honest audit
1. Machines: none. No acceptsWithin bridge, no ∀ process, no ¬InP, no lower bound, no "exceeds".
2. Definitional emptiness: none. FitDone holds at white-box n (n = 1 included), for the six at free n, and for the
   2-SAT sentence's environment at free n.
3. Is the clause hidden in the opening definition? Not syntactically, and the `fitted` constructor states completion,
   not persistence. But fitDone_iff_direct shows that the inductive is equivalent to "no fitting task handed ∧ fits".
   The `fitted` constructor never adds a case, because its inner premise is the same handed task. So what blocks the
   chain is the `direct` premise ¬TaskHanded: "a fitting process is completed directly only when the step hands no
   fitting task". Together with `fitted`, which requires the fitting of the same task, that is the content of 2.2.1
   steps 3–4 written as rules.
   - Under the paper rule derivation (1.2/1.1/1.3, 2.2.4 point 8) this is rule encoding (R).
   - By the strict "Lean alone" criterion, the one sentence 1.1–1.3 do not literally state is that the fitting
     process's task is the SAME task (the `fitted` premise, with ¬AbsorbsLoss keying it). For 3-SAT that is
     backed by roundTask_same_cnf / reading_fits_iff_second_compression and the projection identity (T), so I
     classify it as (R).

## Audit of sat_side_chain_rule
(R) 10: φ_Clay group; acceptsWithinCheck + TM; polyBound, inputLen; SAT encoding; accessMatrix/accessForm;
negTargetBody; exsData, targetData, stepU, meets; derivation bookkeeping; FitOpen; FitDone/ClayStepsRule/ClayDerivesRule.
(T) 7: CutFreeForm; SecondCompressionTask; NoSchaefer/AbsorbsLoss; polymorphism vocabulary; LangS/cnfLangS/SATΓ/
threeSATLang/PresentsSat; envOfFormula/envOfSat (envOfSat_only); TaskHanded (its ¬AbsorbsLoss conjunct is a theorem
for envOfSat).
(S) 0 under the paper rule derivation. Strict caveat: 1, the `fitted` premise "the fitting process's task is the same
task", which for 3-SAT is backed by theorems.
