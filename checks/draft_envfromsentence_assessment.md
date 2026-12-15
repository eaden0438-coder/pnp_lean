# assessment: environment read off the sentence (point 4); 算完 clause from the rules (point 3)

File: checks/draft_envfromsentence.lean (on 129302e: copy of draft_output.lean + section EnvSentence).
Compile: 0 error, 0 sorryAx. All 23 new theorems use [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8,
φ_Clay, acceptsWithin, the build and the paper are untouched.

## Point 4: environment from the sentence (DONE, by theorem)
(1) What satFormula decides: SatNat = general CNF-SAT on the decoded word, any clause width (satFormula_spec,
    satNat_iff_SATΓ). satFormula_is_cnfSat combines the two.
(2) envOfFormula ρ := {R | every Γ with ∀x, ρ x ↔ SATΓ Γ x contains R}: the relations that every CSP presentation of the
    sentence's predicate must contain. envOfSat := envOfFormula satFormula. Real theorems:
    - threeSAT_sub_envOfSat: every 3-clause relation is forced (clause3_mem: from a satisfiable one-clause instance).
    - envOfSat_sub_cnf: it lies inside cnfLangS (cnfLangS presents satFormula).
    - envOfSat_only: polymorphisms are projections (pol_threeSAT_proj + monotonicity). envOfSat_pol_eq: the same Pol as
      cnfLangS. envOfSat_noSchaefer, envOfSat_not_absorbs.
    Equality envOfSat = cnfLangS was not proved. Width-0 (the empty clause) cannot be forced by a satisfiable instance;
    widths ≥ 4 would need a width-w generalisation of clause3_mem. Neither is needed: Pol, which determines the
    environment, is proved equal.
(3) ClayDerivesS φ := ClayDerivesOutput envOfSat φ, with no Γ parameter.
    - sat_side_chain_S: ¬ClayDerivesS σ_SAT ∧ ¬ClayDerivesS (∼σ_SAT), from hCon only.
    - clayDerivesS_verum.
    - deliveredS_whitebox, deliveredS_n_one: white-box n, n = 1 included.
    - deliveredS_free_none: no last round at free n.
(4) 2-SAT at sentence level: envOf2Sat := envOfFormula sat2Formula (the existing 2-SAT decider formula).
    - envOf2Sat_sub_two: it lies inside twoLangS.
    - envOf2Sat_absorbs: majority-closed by carving (galois_carve).
    - envOf2Sat_delivers_free: delivers at step 1 at free n.
    A full σ_2SAT sentence (access matrix + descent with sat2Formula in place of satFormula) is NOT built, so
    non-blocking is shown at the level of the environment read off the 2-SAT formula, not as a chain on a σ_2SAT
    sentence. The six-environment and NAE results stay as separate theorems.
Audit of sat_side_chain_S: (R) 10, (T) 11 (adds envOfFormula/envOfSat with envOfSat_only), (S) 0 for point 4. The
environment is no longer chosen: it is read off σ_SAT's own satFormula, by theorem. The NAE caveat from
(retention97's else-branch) is unchanged and does not enter this chain: envOfSat is projection-only, by theorem.

## Point 3: the 算完 clause derived from rules 1.1–1.3 (STOPPED; would require a banned shape)
Rule-level delivery tied to the committed Cook semantics (σ_SAT_matrix_spec):
  RuleDelivered e k := ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x
(every step from input to halt counted within |x|^k+k, so any making-it-fit process inside the machine is counted:
1.1–1.3, 1.2).
For the clause to be a derived lemma of the rules, the chain needs the rule-to-clause direction:
  ∀ e k c, RuleDelivered e k → DeliveredOut envOfSat (fun f => f 0) (fun _ => k) c
Together with the proved deliveredS_free_none, this gives
  ∀ e k, ¬ RuleDelivered e k
i.e. ¬InP SAT, the "∀ machine ¬fits" shape (equivalent to P≠NP for SAT). That is banned, so I stopped there and did not
add it to Lean. The other direction (clause ⇒ rule-level) would not make the clause derived. So point 3 remains the
paper-derived clause (2.2.1 steps 3–4, 2.2.4 point 8).
Point 3 counts, by the strict "Lean, no manual" criterion: (R) 9, (T) 11, (S) 1. The (S) is the clause
DeliveredOut / Last97 (a completed run with the residual's task closed, ResidualOpen with existential W at free n).
It cannot be turned into a theorem from acceptsWithin without ¬InP. Under the rule reading it is counted as (R),
which gives the 10/11/0 above.
