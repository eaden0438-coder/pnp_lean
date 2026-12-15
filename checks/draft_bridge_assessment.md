# J7 link 2 (B4) as a theorem (scratch)

File: `checks/draft_bridge.lean` (copy of draft_onestep.lean + section Bridge). It compiles with
no sorry; every theorem uses only [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8, the build,
φ_Clay and acceptsWithin are untouched.

Construction: the round's task is built from the solution-side state.
- `roundStep Γ S`: one round of round maps (Γ's polymorphisms applied to candidates). `roundSet Γ S i`: round i.
- `residual G S := G \ S` (goal not yet produced).
- `RoundTaskOpen Γ G S xa kb i := (residual G (roundSet Γ S i)).Nonempty ∧ SecondCompressionTask xa kb`.
- `MeetRoundS` / `lastMeetAtS`: the existing loop, with the round-indexed task in `again`.

Proved:
- B2: `roundStep_cnf`, `roundSet_cnf`. In SAT's environment a round generates nothing new (from onlyProjections_cnf).
- B3: `maj_mem_round_two`. In 2-SAT's environment majority(100, 010, 001) = 000 is new.
- Congruence: `roundTask_congr` (equal round state ⇒ equal task).
- B4 AS A THEOREM: `roundTask_same_cnf`. In SAT's environment round i+1 carries the same task as round i.
- Not constant: `roundTask_changes_two`. In 2-SAT's environment, with the same window task open, the task is
  open at round 0 and closed at round 1. `lastMeetAtS_cnf_done`: in SAT's environment too the task closes when
  the goal is already produced.
- Existing lemmas apply: `meetRoundS_cnf_iff` and `lastMeetAtS_cnf_iff`. In SAT's environment the round-indexed
  loop IS the existing `MeetRoundE`/`lastMeetAtE` with E := residual nonempty, by theorem.
- No last round: `no_lastMeetAtS_cnf`, `no_lastMeetAtS_cnf_free` (free instance, 命题 A (iii)).
- 2-SAT contrast with the SAME data: `lastMeetAtS_two` and `two_vs_cnf_free` (2-SAT has a last round at round 1,
  SAT's environment has none).
- Not empty: `lastMeetAtS_cnf_bounded` (single white-box n) and `lastMeetAtS_cnf_done`.

What remains definitional (encoding gap):
1. Link 1 (classification): rounds are round maps (`roundStep`). It is never claimed for all algorithms; as a
   theorem about all algorithms it would give SAT∉P.
2. The coupling inside `RoundTaskOpen`: the time-side window task (SecondCompressionTask xa kb, language-blind) is
   open exactly while the solution-side residual is nonempty. This is a definition of the task's content as a
   function of the round state, as asked. It is not constant, and 2-SAT behaves differently by theorem. But WHY
   the time task is tied to the residual this way is a reading, not a theorem.
3. Not wired into ClayDerives: at a delivery step of a PA proof, G (the goal set) and S (the initial candidates)
   are not determined by the step data (τ, x, k). Wiring needs a rule fixing G, S from the instance, e.g. G := its
   solution set and S := a fixed starting family. Choosing S is a presentation choice: with S ⊇ G every
   environment closes at round 0.
