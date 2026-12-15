# assessment (with): two measures; the equation reading-fits = second compression

File: checks/draft_twomeasures.lean (copy of draft_writable.lean + section TwoMeasures).
Compile: 0 error, 0 sorryAx. New theorems use a subset of [propext, Classical.choice, Quot.sound]. Committed files,
34c1dc8, φ_Clay, acceptsWithin, the build and the paper are untouched. All prior results are kept, and
sat_side_chain_twoMeasures = sat_side_chain_97_cnf uses only hCon. No ¬fits, no "exceeds": 算不完 appears only as "no last
round".

## Two measures
Only the day-one model was found in the repo; no separate subdivision encoding.
- Written (List ℕ, the bits carried per cell), cellsOf = math-layer written length, bitsOf = 1-bit read-out count.
- WritableIn U w := cells ≤ U (an existence condition; writable_compressed_exists shows it is satisfiable).
- readout_needs_all: reading a cell of m bits on fewer than m positions leaves two different contents that read the
  same. This counts the written object only; it is not about machines for SAT.
- readout_residual, cells_le_bits (via length_le_sum), onebit_written_completes (via sum_all_one): an object with
  1 bit per cell that is writable is read out within the window.
- ReadOutOpen wr xa kb: the written object's bit count is not within n^k+k on the unbounded n-range at fixed k.
  readOut_is_task: it is SecondCompressionTask, so the residual is open at every round. readOut_whitebox: no read-out
  task at white-box data (n = 1 included). readOut_free_exists: satisfiable at free n. onebit_no_readOut: an object
  with 1 bit per cell that is writable everywhere has no read-out task.
- written_not_carried: written, but 1 bit does not carry it to a last round. Under ReadOutOpen at free n, the clause
  has no last round for any handed count.

## The equation 
- SecondCompressionFits xa kb c := meets xa kb c. reading_fits_iff_second_compression is Iff.rfl: fitting on every
  datum at free n IS the second compression's window condition (whole task, all n, one window).
- reading_is_second_compression: the reading round is the second compression round in 3-SAT's environment, so its
  retention is the environment's, retention97 cnfLangS = 1 by theorem. No separate assignment for reading: the
  reading-round retention is gone. At free n there is no last round; at white-box n it finishes.
- Circularity check: the equation is definitional (rfl) and contains no loop. Persistence comes from
  residual_open_all (theorem) under retention > 0 (theorem for projections), not from a constructor premise. The loop's
  `again` is the rule-shaped condition "the remaining amount is not within n^k+k" (R). No ¬InP, no ∀ process.

## Audit of sat_side_chain_twoMeasures
(R) 9, (T) 10, (S) 1.
The reading-specific stipulation is removed by the equation. What remains is exhibited by fits_vs_last_gap: at free n
a fitting count exists (SecondCompressionFits is satisfiable), and the residual's task is open there without
mentioning the count.
(S), exact sentence: "the second compression's 算完 at free n requires the residual's task to close, not only the
handed count to fit n^k+k at every datum". In Lean, Last97 needs ¬ResidualOpen besides meets. ResidualOpen at free n is
the unbounded n-range at fixed k with W existential (residualOpen_iff_unbounded), so it is independent of the count.
- Why it is (S) by the strict criterion: by 1.1–1.3, a count that fits at every datum satisfies the rules. The extra
  requirement is the target-layer reading of delivery (the target's task, not the process's count).
  It is the intended encoding in that framework, but 1.1–1.3 do not state it.
- What the two measures supply: a theorem that IF the written object at free n carries more bits than cells
  (ReadOutOpen), there is no last round. Why 3-SAT's written object at free n must be such an object, and cannot be
  1 bit per cell within the window (onebit_no_readOut), is not derived. Deriving it would be the statement that no
  1-bit form of 3-SAT fits the window, which is the banned ∀-process / ¬InP shape.
