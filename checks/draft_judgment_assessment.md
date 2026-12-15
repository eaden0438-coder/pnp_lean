# first-step judgment, and the derivation-layer switch (scratch)

File: `checks/draft_judgment.lean`, a standalone copy of `clay_gateP.lean` with `section Judgment` added.
It compiles with no `sorry`, and every theorem below uses only [propext, Classical.choice, Quot.sound].
Committed files, 34c1dc8, the build, φ_Clay and acceptsWithin are untouched.

## (1) Judgment, proved on both sides
- `EnvSupplies Γ := ClosedS Γ op0 ∨ op1 ∨ opAnd ∨ opOr ∨ opMaj ∨ opMin` (the six closure operations). It is about Γ only and quantifies over no machine.
- `envSupplies_2SAT : EnvSupplies twoLangS` (majority).
- `not_envSupplies_cnf : ¬ EnvSupplies cnfLangS` (via `onlyProjections_cnf`, i.e. pol_threeSAT_proj). No machine is mentioned, so this is not the SAT∉P shape.
- `not_only_of_envSupplies : EnvSupplies Γ → ¬ OnlyProjectionsS Γ`.
- `someNonProj_iff : SomeNonProj Γ ↔ ¬ OnlyProjectionsS Γ`. Defining the judgment as "some non-projection polymorphism" would just be the gate under a new name.
- NEW, NAE-3SAT: `not_onlyProjections_nae` (closed under negation) and `not_envSupplies_nae`, hence
  `envSupplies_ne_someNonProj : ¬ ∀ Γ, EnvSupplies Γ ↔ ¬ OnlyProjectionsS Γ`.
  EnvSupplies is a genuinely separate notion. This also shows the committed OnlyProjections gate wrongly reads
  NAE-3SAT (NP-complete) as unblocked. The judgment (the six operations) is the correct one.
- Not proved: that each of the six operations yields a concrete procedure with step count ≤ polyBound (the upper-bound half of Schaefer). For 2-SAT that means the implication-graph criterion plus a step count, roughly 2–4 days. Bridging to acceptsWithin TM steps would take more.
  So "environment constructs" is formalized as "environment has the closure operation". The procedure is not built.

## (2) Bridge: still definitional
- `task_language_blind`: at the free instance with fixed k, 2-SAT has EnvSupplies AND the rule-level task (命题 A (iii)).
- `bridge_not_theorem : ¬ ∀ Γ, SecondCompressionTask … ↔ ¬ EnvSupplies Γ`.
  The rule-level count is language-blind, so "task arises iff ¬EnvSupplies" cannot be a theorem. It enters as a
  clause: `TaskE E := E ∧ SecondCompressionTask`, with E := ¬EnvSupplies Γ. This is honest, but it is a definitional switch.

## (3) Endpoints
- `clay_coreJ hCon : ¬ClayDerivesJ satTarget.lang satTarget.sentence ∧ ¬ClayDerivesJ … (∼…)` (hCon only).
- `twoSAT_not_blockedJ p (h : HandsWithin …)`: the HandsWithin premise is still there.
- `clayDerivesJ_verum` (not empty), `be5ab56_checkJ` (bounded single n: 算完 holds), `clayStepsE_off_iff`.

## derivation-layer switch
- `ClayDerivesU U φ`: step two switched by ¬U(cut-free proof), for any predicate U on proofs.
- `clay_eq_endU`: for ANY U that is false on every cut-free proof of σ_SAT, σ_SAT is blocked (hCon only).
- `derivesU_of_uses`: a proof with U true and HandsWithin is derivable.
- Where it stops, for each way of defining U:
  (a) Syntactic (the proof contains an induction instance or sub-derivation of a fixed "closure-op" schema). By the
      subformula property, a cut-free PA proof carries its constructions only inside induction-axiom instances,
      which are arbitrary formulas. Whether such a formula "is" a closure principle is not syntactically
      invariant. The 3-SAT side can be made a theorem by soundness: a closed sub-derivation of "cnfLangS closed
      under op_i" is impossible because that sentence is false. That needs an arithmetization of ClosedS (about
      1–2 days, not done). But the 2-SAT side then depends on proof style: a correct 2-SAT proof that avoids the
      schema is blocked. So the classification is about the shape of the proof, not the environment.
  (b) Semantic (the proof's sub-derivation of ∀x ∀t-bound delivers the fit). Every PA proof of σ_SAT has that
      sub-derivation, by soundness and the shape of σ_SAT. So U holds for every proof, and ClayDerivesU ⇔ PA ⊢ φ.
      That is the collapse to PA provability (as b2cb7d8 layer_eq_end_iff).
  (c) U := "the target's environment has a closure op" is the judgment route again (definitional switch).
- Core obstruction: for unbounded n, a finite sub-derivation carries the compression through ONE induction
  instance. Making the no-last-round loop apply to that instance amounts to claiming no finite induction covers
  unbounded n for SAT, i.e. PA ⊬ σ_SAT. That is an independence claim, and it does not follow from hCon.
- No be5ab56 emptiness in (a), (b) or (c): verum and bounded-range checks hold.

## Ban list
No machine lower bound. No ⇔ P≠NP (the 3-SAT side uses only Pol = projections). No ClayPVersusNP. No emptiness.
No collapse, except U-reading (b), which collapses as stated. The switch E / U is a definitional clause in all readings.
No 'fail'/'失效'/halting/timeout wording.
