# draft: operators may read the instance; reclassified by 1.1–1.3

File: `checks/draft_counted.lean`, which is draft_blind.lean plus section Counted.
No sorry. Axioms: propext / Classical.choice / Quot.sound. No models, soundness or completeness, and no machine
quantification. Committed files, φ_Clay, acceptsWithin, the build and 34c1dc8 are untouched.

## STEP 0 (checked first)
1. **The counted loop's no-last-round uses only the step data.** `counted_loop_data_only`:
   SecondCompressionTask xa kb → ¬ lastMeetAt xa kb t0. No operator appears in the statement.
   `counted_loop_language_blind` shows the same holds at any target's free-n data (命题 A (iii) is language-blind).
2. **The chain is not the ¬InP / judgment_barrier shape.** What the chain blocks is the closure of the counted loop
   in the encoding, and it blocks it for EVERY target in the same way (language-blind). So it carries no SAT-vs-P
   separation and cannot express ¬InP SAT. No "∀ machine ¬fits" theorem is derivable from it.
3. **No shortcut is denied.** `whitebox_solX_delivers`: on a single white-box n, the instance-reading operator
   solX DOES deliver (the counted loop closes).
4. **The price (reported plainly).** Because the counted loop is language-blind, ANY target whose solutions
   depend on x lands in the same counted loop at free n as soon as its delivery reads x. That includes REAL 2-SAT
   from the empty start: the entry of any per-instance-correct operator from ∅ is ∅ there too (an unsatisfiable
   instance exists in its language). So 2-SAT and 3-SAT are now separated only at the entry with given candidates
   (the candS sample), not at free n from S = ∅. All-ones passes because its solution does not depend on x.
   This is overblocking of P targets. It is not ¬InP, but it is the same symmetric blocking that the
   language-blind trigger produced in earlier rounds (. the history).

## (a)–(d)
- (a) `OpX`: an operator that may read the instance (the constraint list).
  `CorrectOnInstance`: correctness per instance only (the target's requirement).
- (c) `entryOf O` (what O delivers for every instance = the part that does not depend on x).
  `countedPart` (the x-dependent part). `op_split`: O = entry ∪ counted.
  `countedPart_empty_of_blind`: an operator that does not read the instance has no counted part.
  The instance-free DOp is now a derived restriction, not a type ban:
  - `entry_correct`: the entry is correct on EVERY instance, derived from per-instance correctness;
  - `cnf_exact`: in SAT's language every candidate set is the exact solution set of some instance;
  - `entry_sat`: the entry of any correct O adds nothing.
- (d) **`sat_side_chain_counted hCon n hn O hO`**: for EVERY per-instance-correct operator O (instance reading
  allowed), ¬ClayDerivesO σ_SAT and ¬ClayDerivesO ∼σ_SAT. Only hCon is used.
- Non-triviality:
  - `solX_correct`, `solX_counted` (the trap operator's contribution is counted work);
  - `whitebox_solX_delivers`;
  - `twoSAT_counted_delivers` and `ones_counted_delivers` (entry, via `entry_blindX`);
  - `opD_correct_on_instance`, `clayDerivesO_verum`.

## (b) Cannot be derived; stipulated (verbatim)
> "O 中依赖实例的部分（countedPart，随 I 改变的输出）是读取 x 的计算：按 1.1–1.3 它只能经计数轮（lastMeetAt，规则循环）交付，不经交付入口。"

In Lean this is the definition `DeliveredO O := DeliveredD (entryOf O) ∨ lastMeetAt`: the counted branch
looks only at the rule loop and ignores what countedPart computes.

Why it is not a theorem: tying "the output depends on I" to "at least one cell of x is read, one step per cell,
counted within n^k+k" requires the TM internals of acceptsWithin (that a machine's output depending on its input
means its run reads those cells). The round model is not connected to acceptsWithin's run (the gap). Even
with that connected, it would only give ≥1 counted step, while the counted loop's closure condition is
¬SecondCompressionTask on the step data, which is independent of the cost.
