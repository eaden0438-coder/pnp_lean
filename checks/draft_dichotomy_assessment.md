# delivery dichotomy as a split on the SOURCE of the step's work (scratch)

File: `checks/draft_dichotomy.lean` (copy of draft_bridge.lean + section Dichotomy). It compiles
with no sorry; every theorem uses at most [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8, the
build, φ_Clay and acceptsWithin are untouched.

## Statements (all proved)
- `applyRound g ts`: a counted round, one step per cell (1.1), the same bit rule g at every cell.
- `UniformlySound Γ g`: the round's output stays in every relation of Γ whenever its inputs do, for every
  instance. `uniformlySound_iff : UniformlySound Γ g ↔ ClosedS Γ g` (rfl).
  Environment-supplied = uniformly sound = a polymorphism.
- `delivery_dichotomy`: UniformlySound Γ g ∨ ¬UniformlySound Γ g (excluded middle on the source).
- Content:
  - `sound_round_proj_cnf`: in SAT's environment an environment-supplied round hands back one input unchanged.
  - `new_imp_own_cnf`: in SAT's environment anything that produces something new is own work.
  - `sound_new_two`: in 2-SAT majority is environment-supplied AND produces something new.
  - `own_nonempty_cnf`: AND/OR/majority/minority are own work in SAT's environment (complement not empty).
  - `own_unsound_somewhere`: own work is unsound on some instance of the language (its output must be
    certified per instance by its own counted work).
  - `own_round_can_deliver`: at ONE instance an own round can produce the goal outright (AND(100, 010) = 000).
    Shortcuts stay usable.
  - `roundStep_eq_sound` (rfl): Bridge's round maps are exactly the uniformly sound rounds, so the
    environment branch has the round structure (`roundTask_same_cnf`, `meetRoundS_cnf_iff`,
    `no_lastMeetAtS_cnf`) by theorem.

## Is the dichotomy now rule-derived?
Partly.
- The split is a case split on a meaningful, rule-level predicate (the source: is the step's bit rule uniformly
  sound for the target's language?). It is not a bare relabeling: the env side is projection-only in SAT's
  environment (deep fact), the own side is nonempty, and 2-SAT's env side produces new things.
- The split is applied uniformly to every shortcut by SOURCE. It is not a claim that algorithms combine
  solutions coordinatewise: any step's work either is supplied by the environment's operations or is its own.
  In SAT's environment the first option supplies only projections, so all new work is own (`new_imp_own_cnf`).
- What stays definitional (encoding gap):
  1. Own work ⇒ the round structure / no last round. Rules alone do NOT give it: `own_round_can_deliver`
     shows an own round can close the residual at a fixed instance. "Own" is defined by NOT being uniformly
     sound, and the rules only say own work is counted (1.2/1.3). Routing it to the step-2 loop
     (OwnProcessDelivers, the free-n window task, 命题 A (iii)) is the classification clause. It is exactly
     the source classification describes, and it is still a clause, not a theorem.
  2. Mapping a general machine step to "a bit rule on candidate tuples" (applyRound) is the model choice for
     the source split. The source predicate is defined for rounds in this form; extending "source" to arbitrary
     TM transitions (finite control, cell index) needs a definition of "supplied by Γ's operations" for them.
     That is not built.

## Non-collapse check (mandatory)
- The new section mentions none of: acceptsWithin, InP, SatNat, polyBound, satFormula, ClayPVersusNP, Proof
  (grep count 0). Its theorems speak only about Γ, bit rules and candidate tuples.
- No theorem of the form "∀ machine, ¬fits" or ¬InP satFormula is stated or derivable from it. It quantifies over
  no machine, and the only statements about SAT's environment are `sound_round_proj_cnf` / `new_imp_own_cnf`
  (about Γ's polymorphisms).
- Positive evidence that shortcuts stay usable: `own_round_can_deliver` (an own round delivers at one instance)
  and the earlier `ownProcess_bounded` (on any single white-box n the own process delivers).
- So the conclusion stays at the ClayDerives level (`clay_coreF` / `clay_core1`: neither end derivable). The own
  process is counted, only its remaining computation at free n is outside the observation window n^k+k
  (命题 A (iii)), and it never becomes ¬InP SAT (judgment_barrier not triggered).

## G and S at the delivery step (proposal only, not proved)
- G := the solution set of the instance decoded from x (assignments on its variables).
- S, the starting candidates, has three honest options:
  - S := ∅ (canonical, no presentation choice). Then only 0-/1-valid environments produce anything, and 2-SAT
    would be BLOCKED (majority of nothing is nothing). Not acceptable.
  - S ⊇ G closes every environment at round 0. Trivial; not acceptable.
  - S := the local-consistency family of the instance (assignments consistent with each constraint, or each
    pair of variables). This is the standard start for bounded-width algorithms. It covers 2-SAT and Horn
    (width ≤ 2) but NOT XOR (not bounded width; it needs Gaussian elimination / few subpowers).
  So no single S rule covers 2-SAT, Horn and XOR uniformly. A rule per environment type is a form choice.
  Recommendation: show the local-consistency option, plus the XOR caveat, before any wiring.
