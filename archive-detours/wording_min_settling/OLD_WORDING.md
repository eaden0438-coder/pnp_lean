# 归档：旧措辞（未删除，替换前原文）

写下不等于到达终点。

## Audit/RunPremiseRemoved.lean
OLD:
  fits n^k + k. Nothing is said about which machine decides the target (no machine lower bound). Not in the default
  build. -/
NEW:
  fits n^k + k. Nothing is said about which machine decides the target (no machine lower bound).
  note : fitSteps and the cell count are the task's SIZE only. Writing those cells is not
  reaching the end: in 3-SAT each round's writing hands the same task to the next round. The direction proved
  elsewhere (Audit/SettlingSetMinimum.lean, `reach_target_done`) is: reaching the target ⇒ the task is completed. Not in the default
  build. -/

## Audit/RunPremiseRemoved.lean
OLD:
/-- RULE 1.2 + 1.1 on the official model: the step count of the computation that writes C cells beyond the input w
  (the fitting computation): the least t_M(w) over all Env machines whose run on w writes them. -/
NEW:
/-- RULE 1.2 + 1.1 on the official model: the size of a task of C cells on input w, measured as the least t_M(w) over
  Env machines whose run on w has C cells beyond w. A size only: having those cells is not reaching the end. -/

## Audit/RunPremiseRemoved.lean
OLD:
/-- 3-SAT's environment without a run premise: at every fixed k there are data, n as large as wished, at which the
  fitting computation of the first step's cells exceeds |w|^k + k. -/
theorem fitSteps_exceeds_envOfSat
NEW:
/-- 3-SAT's environment without a run premise: at every fixed k there are data, n as large as wished, at which the
  size of the first step's task is larger than |w|^k + k. -/
theorem fitSteps_gt_envOfSat

## Audit/CellsOnMachine.lean
OLD:
  (n^k + k) this is the per-datum count of `FitRuleM`: a run that writes out the first step's cells within n^k + k
  steps forces the loss to be empty. What is NOT proved (it would be a machine lower bound): that a machine deciding
  the target must write those cells. Not in the default build. -/
NEW:
  (n^k + k) this is the per-datum count of `FitRuleM`. Cell counts are the task's size only; having the cells is not
  reaching the end . Nothing is stated about what a machine deciding the target produces (no
  machine lower bound). Not in the default build. -/

## Audit/Defs.lean
OLD:
  per step. 'Writable' is (a) within n^k+k; '算完' is (b): actually reading out what was written. -/
NEW:
  per step. 'Writable' is (a) within n^k+k; (b) is the read-out count. Both are counts only: writing is not
  reaching the end. -/

## Audit/Defs.lean
OLD:
/-- a 1-bit written object: written length = read-out count, so writable ⇒ read out within the window (算完). -/
NEW:
/-- a 1-bit written object: written length = read-out count, so its read-out count is within U (a count only; not
  reaching the end). -/

## Audit/Defs.lean
OLD:
/-- a 1-bit written object that is writable at every data has no read-out task: it is read out (算完). -/
NEW:
/-- a 1-bit written object of length within the limit at every datum: its read-out count is within the limit (a count
  only; not reaching the end). -/
- 定理名 fitSteps_exceeds_envOfSat 在 改名为 fitSteps_gt_envOfSat（措辞禁用 exceeds）。
