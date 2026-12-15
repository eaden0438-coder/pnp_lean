# pnp_lean

Lean 4 formalization of a derivability analysis of the P versus NP problem under the Clay problem rules
(rules 1.1–1.3), over Peano arithmetic (PA).

Author: Eaden Xu

License: Apache License 2.0 (see `LICENSE`). The vendored `pins/Foundation/` keeps its own `LICENSE`.

## Main theorems

The theorems in the table are in namespace `PCNPStep2`. `Audit/Challenge.lean` and `Audit/Solution.lean`
state them in namespace `Audit` under names with the prefix `x_` or `m_` (for example `Audit.x_chainO`).
`ClayDerivesRuleM φ` is the derivability notion defined in `Audit/RulesM.lean` from the official rules 1.1–1.3
and PA. `σ_SAT` is the sentence for 3-SAT (`PCNPStep2/SigmaSAT.lean`), and `hCon` is the single hypothesis
`Entailment.Consistent 𝗣𝗔` (PA is consistent).

| Theorem | File | Statement |
|---|---|---|
| `chainO` | `Audit/NeverEmptyEnds.lean` | Assuming `hCon`: neither `σ_SAT` nor `∼σ_SAT` is `ClayDerivesRuleM`-derivable. |
| `verumM` | `Audit/RulesM.lean` | `⊤` is `ClayDerivesRuleM`-derivable. |
| `chainT` | `Audit/NeverEmptyBridge.lean` | Assuming `hCon`: the conclusion of `chainO`, together with statements about the read sets and rounds of the task (for every `m`), the cell count of every round, and the derivability of `⊤`. |
| `chainK` | `Audit/SearchMachine.lean` | For a machine fitting `SatNat` at `k` (`FitsWith SatNat e k`) and `m ≥ 1`: the search built from it yields read sets that settle the target at every 3-SAT instance. It does not assert either end. |
| `chainJ` | `Audit/SearchFromDecision.lean` | For any decider `D` of satisfiability and `m ≥ 1`: the search built from it yields read sets that settle the target at every 3-SAT instance. It does not assert either end. |
| `race_official` | `Audit/StepsRuleIff.lean` | A statement about the window `n^k + k` against the count `(m+1)·2^m`, using only objects matched to the official definitions. It is side information; `chainO` does not use it. |
| `settlesAt_official` | `Audit/OfficialMatch.lean` | In σ_SAT's environment, a candidate set `B ⊆ {0,1}^m` settles the target exactly when, at every `cslib` CNF with `m` distinct variables, σ_SAT's predicate holds iff some candidate in `B` satisfies the formula under `cslib`'s evaluation. |
| `taskCells_official` | `Audit/OfficialMatch.lean` | At every datum `x`, `taskCells envOfSat x` is the least value, over such candidate sets, of the sum of `cslib` code lengths of the candidates and their verdicts; at a CNF `φ` it equals `(varC φ + 1)·2^(varC φ)`. |
| `firstSteps_official` | `Audit/OfficialMatch.lean` | `firstSteps envOfSat x` is that same least value, and it lies within the window `|w|^k + k` exactly when some official `Env` machine, run on the Cook input `w` of `x`, has that many cells beyond `w` and an official step count within `|w|^k + k`. |
| `shortcut_task_as_m_grows` | `Audit/OfficialMatch.lean` | For a machine meeting the requirement at its `k` (taken as a premise), at data where the number of distinct variables `m` grows (with `n` at most polynomial in `m`): the target's required count `(m+1)·2^m` is past the window `n^k + k`, and the task that must be completed is the same at every round and nonempty at every round. Neither end is asserted. |

In short: under `hCon`, neither end (`σ_SAT` or `∼σ_SAT`) is derivable, and `⊤` is.

## Layout

- `Audit/` – definitions, the theorem chain, and the comparator modules `Audit/Challenge.lean`
  (statements, proofs replaced by `sorry`) and `Audit/Solution.lean` (the same statements with proofs).
- `PCNP/`, `PCNPBridge/`, `Millennium/`, `MillenniumBridge/`, `PnpLean/` – the P/NP model, the port of the
  official Millennium file, and their bridges to `cslib`.
- `PCNPStep2/` – the PA-side development (built on the vendored `Foundation` library).
- `pins/` – pinned dependencies and their records: `pins/Foundation/` is the vendored
  FormalizedFormalLogic/Foundation (see `pins/FOUNDATION_PORT_EDITS.md`); `pins/pins.json` and the
  `pins/*.rev` files record the pinned commits.
- `comparator.json` – configuration of the comparator run (1365 theorem names).
- `archive-detours/` – earlier constructions kept for the record. They belong to no lake target and no kept
  file imports them (see `archive-detours/README.md`).
- `checks/` – check scripts, drafts and logs (for example `checks/port_diff.py` and the axioms logs). Not part of
  any lake target; some of these files may contain `sorry`.
- `attic/`, `sources/` – retired material and the vendored source files used by the port-difference scripts.
- `STATUS.md` – the status log of the `PCNPStep2` development.
- `PORT_EDITS.md` – every difference between the ported `Millennium/` sources and the LeanMillennium source
  at the pinned commit `603053dc`.

## Build

The toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) and the dependencies in
`lake-manifest.json`.

```
lake build Audit.Challenge Audit.Solution
```

## Verify

Axioms of the main theorems:

```
lake env lean CheckAxioms.lean
```

Each of `chainO`, `verumM`, `chainT`, `chainK`, `chainJ`, `race_official`, `settlesAt_official`,
`taskCells_official`, `firstSteps_official`, `shortcut_task_as_m_grows` depends only on
`propext`, `Classical.choice`, `Quot.sound`.

Comparator (statement match between `Audit/Challenge.lean` and `Audit/Solution.lean`, permitted axioms,
independent kernel checks):

```
lake comparator --paranoid --json
```

In the modules of the lake targets `Audit`, `PCNP`, `PCNPBridge`, `PCNPStep2`, `Millennium`,
`MillenniumBridge` and `PnpLean`, the only `sorry` occurrences are in `Audit/Challenge.lean`, which holds
statements only. Files under `checks/` and `archive-detours/` are outside the build and are not covered by this statement.
