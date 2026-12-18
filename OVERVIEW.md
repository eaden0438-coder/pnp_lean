# Overview: P versus NP under the Strict Clay Rules

Author: Eaden Xu, independent researcher.

This note is a short introduction to the paper and the Lean 4 formalization in this repository. It is drawn from the paper's own text (the abstract, §0, the statement of the main theorem `chainO`, and §15).

## Contents of this repository

| Path | Content |
|---|---|
| `README.md` | Description of the Lean 4 formalization, its main theorems, layout, build and verification |
| `paper/P_C_NP_en.pdf`, `paper/P_C_NP_en.md`, `paper/P_C_NP_en.tex` | The paper, English version |
| `OVERVIEW.md` | This introduction, in English |

The Lean code originates from commit `6e59531` (the root commit of this branch); subsequent commits added the paper and this overview and translated source comments into English while preserving all Lean definitions, theorem statements, proofs, and line numbers. The paper refers to commit `6e59531`, the root commit of branch `main` of this repository, so all Lean locations cited in the paper match both `6e59531` and current `main`.

## The result

The paper presents, for the reader's examination, a formal result on the Clay Millennium Problem "P versus NP". The proof system is Peano arithmetic (\mathsf{PA}) (the Foundation library, LK calculus, cut-free form), and the sole premise is that (\mathsf{PA}) is consistent. The official problem is expressed by the sentence (\sigma_{\mathrm{SAT}}). The Lean theorem `step1_official` shows that it is exactly the official P versus NP statement, and `neg_sigma_SAT_models` shows that \(\sim\sigma_{\mathrm{SAT}}\) is exactly the negation of the official statement.

"Derivation under the strict Clay rules 1.1–1.3" is written as the Lean definition `ClayDerivesRuleM`. In this sense, the main theorem of the paper is the Lean theorem `chainO` (`Audit/NeverEmptyEnds.lean:79`):

$$
\mathrm{Consistent}(\mathsf{PA})\;\longrightarrow\;\neg\,\mathrm{ClayDerivesRuleM}(\sigma_{\mathrm{SAT}})\;\wedge\;\neg\,\mathrm{ClayDerivesRuleM}(\sim\sigma_{\mathrm{SAT}}),
$$

and under the same predicate \(\top\) is derivable (`verumM`, `Audit/RulesM.lean:1171`); `chainT` (`Audit/NeverEmptyBridge.lean:60`) states the conclusions for both ends together with `verumM` in a single theorem.

This is a proved positive theorem: using only the consistency of \(\mathsf{PA}\) (the premise `hCon`), in the strict Clay environment both ends of the official P versus NP statement, \(P=NP\) and \(P\neq NP\), are underivable, while \(\top\) is derivable. Each end of `chainO` is derived via "the task that must be completed never becomes empty", and the last step uses the nonempty task of round 0 (§7.2).

**What "underivable" means.** "Underivable" means: under the premise that \(\mathsf{PA}\) is consistent, there exists no derivation written according to rules 1.1–1.3 whose conclusion is that end, i.e. `ClayDerivesRuleM` cannot derive it. It does not say that either end is false, nor does it say "no derivation has been found for now"; it says that such a derivation does not exist, and this has been proved (§15.0).

**What the result is not.** This result is proof-theoretic. It is not "\(\mathsf{PA}\) cannot derive \(\sigma_{\mathrm{SAT}}\)", not \(P\neq NP\), not \(P=NP\), and still less a lower bound for any machine.

**The rules.** Rules 1.1–1.3 are definitions in the official description written by Cook for the Clay problem: 1.1 is the machine, 1.2 is computation and step count, and 1.3 is worst-case running time and polynomial time. They are not treated as premises; they are the content of the Lean definitions (§0).

## The independent chapter (§15)

§15 is an independent chapter. It does not start from the Lean theorems of the main line, but from numbers themselves: the natural numbers have no largest one, and a huge natural number is still a natural number; that a regularity holds throughout the range already computed does not mean that it also holds where nothing has yet been computed; a finite symbol can write down an infinite object, but writing it down is not completing the computation. Starting from these three points, the chapter uses nine perspectives (§15.1–§15.9) to look at one and the same thing, namely why both ends of the official problem are underivable under the strict Clay rules: how quus appears in mathematics, the legitimacy of the huge limit \(n\ge N\), Gödel incompleteness, the Basel problem (putting the infinite into a finite symbol), large-number counterexamples and galactic algorithms, the unbounded \(k\) (Boolean circuits have no final point of completion), the 1 bit that cannot be seen (the horizon of reading), Ramsey theory (order that must emerge beyond an invisible threshold), and universal induction at the scale of this problem. The reasoning of this chapter holds in the numbers; every step can be checked directly in the natural numbers.

The chapter is not used as a premise of the main theorem, and the statement and proof of the main theorem (§7, `chainO`) are not changed by it; conversely, the reasoning of the chapter does not depend on the Lean theorems of the main line either; the two hold each on its own and point to the same conclusion.

## Build and verify

The toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) and the dependencies in `lake-manifest.json`.

Build:

```
lake build Audit.Challenge Audit.Solution
```

Axioms of the main theorems:

```
lake env lean CheckAxioms.lean
```

Each of `chainO`, `verumM`, `chainT`, `chainK`, `chainJ`, `race_official`, `settlesAt_official`, `taskCells_official`, `firstSteps_official`, `shortcut_task_as_m_grows` depends only on `propext`, `Classical.choice`, `Quot.sound`.

Comparator (statement match between `Audit/Challenge.lean` and `Audit/Solution.lean`, permitted axioms, independent kernel checks):

```
lake comparator --paranoid --json
```

See `README.md` and §12 of the paper for details.

## License

The Lean code is under the Apache License 2.0 (see `LICENSE`).
