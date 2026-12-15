# same goal, two discharge sources, language-free ClayDerivesF (scratch)

File: `checks/draft_necessity.lean`, a copy of draft_judgment.lean. It compiles with no sorry; standard
axioms only. Committed files, 34c1dc8, the build, φ_Clay and acceptsWithin are untouched.

(0) Gate switched to ¬EnvSupplies (`SecondCompressionTaskG Γ := ¬EnvSupplies Γ ∧ task`). clay_coreTP,
    twoSAT_not_blocked, horn/dualHorn/xor_not_blocked and be5ab56_check all re-proved under the new gate.
(1) `goal_universal k : SecondCompressionTask (fun f => f 0) (fun _ => k)` (命题 A (iii), no language).
(2) `DischargedEnv ρ := ∃ Γ, (∀x, ρ.Evalb ![x] ↔ SATΓ Γ x) ∧ EnvSupplies Γ`. This is read off the target's own
    semantics; no machine is quantified.
    `not_dischargedEnv_sat`: no Γ presenting σ_SAT's predicate supplies a closure op. NEW real theorem: any such
    Γ contains every 3-clause relation (`clause3_mem`, via one-clause CNF instances), so it is projection-only
    (`envOf_sat_only`). Not SAT∉P: it is about presentations of the predicate, not machines.
    `dischargedEnv_2sat`. NOT done: the procedure with a step count (Schaefer upper bound). Effort: about 2–4 days
    for 2-SAT in an abstract cost model, more to reach acceptsWithin steps.
(3) Same goal, second source: `OwnProcessDelivers := lastMeetAtE True` (the rounds continue while the SAME goal
    is open). `secondStep_necessary : ¬DischargedEnv ρ → (GoalDelivered ρ … ↔ OwnProcessDelivers …)` is a theorem
    with no switch. `ownProcess_no_last` (goal open ⇒ no last round). `ownProcess_bounded`: on a single white-box n
    the own process delivers, so no shortcut is denied.
(4) `ClayStepsF ρ` / `ClayDerivesF ρ φ`: every arising goal is delivered by the environment or by the own process.
    There is no Γ parameter and no gate. Proved: `clay_coreF hCon` (both ends of σ_SAT); `twoSAT_derivesF p` (any PA
    proof, NO HandsWithin now); `clayDerivesF_verum`; `be5ab56_checkF`.

## Honest assessment
- Where the language reference sneaks back: inside `GoalDelivered`, through the generic notion `DischargedEnv`
  (SATΓ + EnvSupplies). No target-specific Γ remains, and which environment discharges what is now left to
  theorems. But the definition must name "discharge by environment closure operations" as a source. Without it,
  the definition cannot see the language and blocks every target.
- Collapse: `clayDerivesF_iff_of_discharged`: on the environment-discharged side, ClayDerivesF = PA provability.
  That is intended for tractable targets, and it is why HandsWithin disappears.
- Same-goal formulation and the independence obstacle: "no last round" now follows from 命题 A (iii) with only hCon.
  It does not need PA ⊬ σ_SAT. It avoids that claim only because the own-process source is read per delivery step
  at free n: the goal is open there for EVERY target, so OwnProcessDelivers can never hold at a free-n delivery step.
  A derivation's own induction instance covering all n (for example a PA-proved fit of a hypothetical magic
  shortcut) is not accepted as delivering the goal.
  Consequences:
  (i) No lower bound is stated: shortcuts exist or not, and bounded n delivers.
  (ii) But the own-process source is empty at free n by construction. So ClayDerivesF on a target sentence
       is decided by DischargedEnv (plus provability). A P predicate not presented as SAT(Γ) with a closure op
       (e.g. a trivial non-CSP predicate) would be blocked too.
  (iii) If the induction is admitted as the own process delivering, the clause becomes provability (collapse,
        b2cb7d8). Blocking σ_SAT would then need the independence claim.
  So the obstacle is relocated into the reading "own process = per-step round loop, not the derivation's
  induction". It is not removed. This is exactly MyDerives point in its sharpest form.
- Ban list: no machine lower bound, no ⇔ P≠NP, no ClayPVersusNP, no emptiness (verum, bounded n), no
  'fail'/'失效'/halting/timeout/'exceeds poly time'.
