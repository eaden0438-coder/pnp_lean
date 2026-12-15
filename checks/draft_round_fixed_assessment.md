# assessment: over-blocking fixed; delivery re-encoded at the TARGET-TASK layer

File: checks/draft_round_fixed.lean (copy of draft_round_wired.lean + section Target). Commit 2cf7b5f.
Compile: 0 error, 0 sorryAx. New theorems use only [propext, Classical.choice, Quot.sound] (six_free_iff: [propext]).
Committed files, 34c1dc8, φ_Clay, acceptsWithin, the build and the paper are untouched.

## Encoding (no process P in the clause)
- opsAt Γ i: the operations the environment has supplied by round i. Round 0 supplies none (the handed t); from round 1
  on, its polymorphisms (opsAt_succ).
- TaskOpenTg Γ xa kb i := SecondCompressionTask xa kb ∧ none of Schaefer's six is in opsAt Γ i.
- MeetRoundTg / LastTg: the 2.2.1 steps 3–4 loop at the target layer. While the task is open the step computes a
  further round that meets the same fixed n^k+k; 算完 = a round meets the limit and no further round is required.
- ClayStepsTg / ClayDerivesTg: every delivery step and every target-negating step must reach LastTg at its own
  data (exsData / targetData). No CProc, cost or instance family appears.

## Theorems
- Persistence: taskOpenTg_noSchaefer, taskOpenTg_same (round i+1 = round i in every environment without the six;
  generalizes roundTask_same_cnf). taskOpenTg_schaefer: with one of the six the task closes at round 1.
- no_lastTg_noSchaefer, lastTg_schaefer, lastTg_closed0, lastTg_iff_noSchaefer (without the six:
  算完 ⇔ ¬SecondCompressionTask ∧ t0 fits).
- Staged: staged_tg (no six, fixed k: every bounded n-range → last round; unbounded range → no last round);
  lastTg_whitebox, lastTg_n_one.
- Chain: sat_side_chain_target (hCon, any Γ without the six), _cnf, _presents, _nae. clayDerivesTg_verum.
- Non-triviality at FREE n (last round), each with its counted process:
  - twoSAT_deliveredTg_free (k=170)
  - horn_deliveredTg_free (k=644)
  - xor_deliveredTg_free (k=12)
  - ones_deliveredTg_free (k=170)
  - zeros_deliveredTg_free (k=170, new zeros_deliveredC)
  - dualHorn_deliveredTg_free (last round only; no counted process)
- Blocked at free n: nae_blockedTg_free, cnf_blockedTg_free.
- six_backed: the counted processes behind the closing direction.

## Audit of sat_side_chain_target_cnf (same meta-traversal)
CProc, DeliveredC, InstFam, Con, SolI are NOT in the closure. The declared-cost diagnostic (zeroCost_deliveredC) is
process-layer and no longer touches target delivery.

(R), 9:
1. φ_Clay group
2. acceptsWithinCheck + Env.* TM
3. polyBound, inputLen
4. SAT encoding
5. accessMatrix/accessForm
6. negTargetBody
7. exsData, targetData, stepU, meets
8. derivation bookkeeping (StepOf, AncEqK, StopEqA, StopEqK, AncNeX, StopNeX, unshiftDeriv)
9. loop shape: MeetRoundTg, LastTg, ClayStepsTg, ClayDerivesTg (2.2.1 steps 3–4 from 1.2/1.1/1.3; the content
   enters only through TaskOpenTg)

(T), 6:
1. CutFreeForm
2. SecondCompressionTask (命题 A; secondCompressionTask_exs/_target; not_secondCompressionTask_closed)
3. NoSchaefer (noSchaefer_cnf/_presents/_nae)
4. polymorphism vocabulary (Closed, ClosedS, ClosedL, ClosedP, op0..opMin, OnlyProjections(S), PPDefinable, Atom,
   ppRel, rel*, unitV)
5. LangS, Lang, ofLang, clauseRel, cnfLangS, threeSATLang
6. OpB, schaeferSix

(S), 2:
1. opsAt: "round 0 supplies nothing; from round 1 the environment supplies all its polymorphisms". This reads a round
   as "the environment supplying combining operations". 1.1–1.3 do not say this. opsAt_succ only computes it.
2. TaskOpenTg's second conjunct "none of the six supplied ⇒ the task is still open" (one supplied ⇒ closed).
   - Closing direction: matches a counted process for 2-SAT, Horn, XOR, ones and zeros (six_backed). OR / dual-Horn
     has no counted process yet.
   - Persisting direction: neither a rule nor a theorem. "Without the six the handed second compression cannot close"
     is the sentence at the target layer. As a theorem about computation it would need a lower bound
     (banned); it is not claimed as one.

How the chain uses them: in 3-SAT / presentations / NAE the conjunct is TRUE BY THEOREM (NoSchaefer), so there the chain
needs only SecondCompressionTask + the loop (lastTg_iff_noSchaefer). The block comes from 命题 A + the unbounded
n-range + no last round (standard), independent of any process cost. (S)1–2 decide only which environments close,
i.e. they carry the non-triviality: without them the loop is language-blind and blocks 2-SAT .
