# what is read 1 bit at a time in loop, mapped onto φ_Clay (notes, draft)

Read in full:,;
script scan of all for lines with 读 + (1bit|一格|逐步|压缩), all hits read.

## Objects says are read 1 bit at a time
1. The input n and the shortcut formula itself —, (the formula may be longer than n; inputting n already costs 1-bit time).
2. The compressed object, after n is compressed — ("然后这时候1bit处理器要进去读数了然后把读数过程按n再等比例压缩进多项式时间内").
3. The time of the 1-bit reading rule itself; executing that compression must again read 1 bit at a time —.
4. Correction: reading the written formula is very simple; the loop is in the computation stage: each compression's own computation amount must again be compressed (W, C(W), W′ … ; paper W_{i+1}=|C(W_i)|).
5.: reading 1 bit costs time; compressing the computation time is a computation; reading that compressed computation time is again computation.
6.: the loop triggers only after "1bit读取后的极限" — before that point it has not triggered, but that does not cover all n.

## Mapping onto the build
- acceptsWithin e x t (MachineCodes.lean:169) = `universal (d, w, t)` = `simulate d x t` (cslib-frontier Universal/Machine.lean:47):
  t counts simulated steps of the machine described by d on input w (multi-tape TM; each step writes one cell per tape and moves each head one cell).
- σ_SAT_matrix: PolyBound(t,x,k) ∧ (AcceptsWithin(e,x,t) ↔ Sat(x)), t = inputLen x ^ k + k.
1. Input n: read by the machine cell by cell inside the simulated run; every such read is one of the t ≤ |x|^k+k steps. Present, bounded.
2/3/4/5. Compressed object, compression's own computation, reading it: in φ_Clay the only computation is that one run (Cook 1.2: the computation is the configuration sequence itself). Any compression the decider performs, any re-reading of intermediate results, and the computation that compresses them, are configurations of the same run, each 1 cell per step, all counted once in the same t ≤ |x|^k+k. The final output is one bit (eBit true), read in O(1). Present, bounded by the same U.
- The formula n^k+k (polyBoundGraph) and the description e are not read by the machine: e is the machine (fixed before ∀x), and U is a bound stated in the formula, not data on the tape. The derivation's handling of U is logic, not a run.

## Finding
The existing encoding already contains the 1-bit reading of every object names, and it is bounded: for each x it is one finite run of ≤ |x|^k+k cell-steps. There is no object in φ_Clay whose reading creates a further computation outside that run. The divergence is exactly W′: counts the compression's own computation as a new computation requiring a new ≤ U; Cook 1.2, as encoded, counts it as part of the same configuration sequence, once. No Lean object represents a second round without adding one (Rounds — rejected) or changing φ_Clay.
