# all-ones, one-step supplied, σ_SAT side (scratch)

File: `checks/draft_onestep.lean` (copy of draft_necessity.lean + section OneStep). It compiles with
no sorry; standard axioms only (`decide +kernel` is used once, in the kernel, no extra axiom). Committed files,
34c1dc8, the build, φ_Clay and acceptsWithin are untouched.

## (1) confirmed under 27c5a13
`onesFormula` (codeOfPartrec' of a primrec all-ones check) with `onesFormula_spec : … ↔ AllOnes x`.
`not_dischargedEnv_ones`: the word [true] is all ones but not a CNF encoding, so no Γ presents it.
`blockedF_of_not_discharged` (generic) and `ones_blockedF hCon : ¬ClayDerivesF onesFormula (targetSentence onesFormula)`.

## (2) One-step supplied (target/environment-side; no proof-level locality, no machine quantifier)
`FiniteScan P := ∃ q s0 δ acc, ∀x, P x ↔ ∃w, decode x = some w ∧ acc (w.foldl δ s0)`. This is a direct scan of the
input, one bounded update per cell (n+1 updates). Equivalently (Myhill–Nerode), the predicate has finitely many
residual classes, which is a property of the predicate only.
`OneStep ρ := DischargedEnv ρ ∨ FiniteScan (ρ's predicate)`.
Proved:
- `finiteScan_ones`, `oneStep_ones`, `oneStep_2sat`.
- `ClayDerives1` (ClayStepsG with D := OneStep ρ).
- `ones_derives1 p` and `twoSAT_derives1 p`: any PA proof works, no HandsWithin.
- `clayDerives1_iff_of_oneStep`: = provability on the supplied side.
- `blocked1_of_not` (generic, hCon only), `clayDerives1_verum`, `be5ab56_check1`.
- Horn/XOR are supplied via DischargedEnv once their target formulas exist (Gap 3, still a statement draft).
Stability: `oneStep_congr` (and `dischargedEnv_congr`): OneStep depends only on the predicate, so rewriting the
formula cannot switch it. `not_dischargedEnv_of_presents_sat`: EVERY formula presenting SatNat is not
environment-discharged.

## (3) σ_SAT
- `not_oneStep_sat_iff : ¬OneStep satFormula ↔ ¬FiniteScan SAT`. The environment half is a theorem.
- `clay_core1 (hScan : ¬FiniteScan SAT) hCon`: both ends, conditional on hScan.
- hScan (SAT is not a finite scan, i.e. infinitely many residual classes) is TRUE and provable without any
  independence claim or P≠NP. It is pure combinatorics of the encoding, using pairs of clauses (x_i), (¬x_i) for
  unboundedly many i. It is NOT done here: it needs encCNF's bit layout, about 1 day. Its shape is a lower bound
  against finite-state scans, a weak class, provable. Read via Myhill–Nerode it is a property of the predicate.
  Whether that counts as a "machine lower bound" under the ban is call.
- Coverage limit (objection moves, it does not vanish): FiniteScan covers all-ones, parity and regular
  predicates. It does NOT cover palindromes, sorted-check, reachability, matching, or primality. These are P
  predicates that are neither finite scans nor closure-op CSPs, so they are still blocked.
  Widening (i) to "a direct evaluation bounded by polyBound with fixed k":
  - Predicate-level (∃ some bounded evaluation) is SAT ∈ P. Then the SAT side is SAT∉P (forbidden).
  - "Bounded increment per cell" (linear time) makes the SAT side an open linear-time lower bound.
  - Formula-level ("natural evaluation of the defining formula") is NOT stable. In this repo onesFormula and
    satFormula have the SAME shape (codeOfPartrec' g /[‘1’, #0]); the difference sits only in the primrec program
    behind g. Replacing satCheck's 2^n enumeration by another correct program leaves the predicate unchanged.
    Whether a poly program exists is P vs NP, so "rewriting cannot switch (i) on for SAT" is itself the
    SAT∉P shape.
  - Pinning to the official Cook definition (SAT = satisfiable CNF; NP = ∃-certificate form): (i) is then off for
    SAT by a syntactic fact about the pinned definition (∃ assignment of length ~n), with no lower bound. But the
    stability then comes from the pin, a choice of presentation. Every P problem whose official definition is
    ∃-form without a closure op (reachability "∃ path", matching "∃ matching", composites "∃ factor") is blocked
    the same way, so objection reappears there.
- Proof-level locality is not used anywhere.

Ban list: no machine quantifier in OneStep (existential upper bound only); no P≠NP; no independence claim; no
emptiness; no fail/失效/halting/timeout/'exceeds poly time' in the new section.
