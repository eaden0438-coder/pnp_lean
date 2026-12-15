# assessment: the task's environment IS 3-SAT, identified with (Γ, Pol Γ) by Galois

File: checks/draft_identity.lean (copy of draft_inenv.lean + section Identity).
Compile: 0 error, 0 sorryAx. New theorems use only [propext, Classical.choice, Quot.sound]. Committed files, 34c1dc8,
φ_Clay, acceptsWithin, the build and the paper are untouched. All prior results are kept, and the chain
sat_side_chain_identity = sat_side_chain_97_cnf uses only hCon.

## Theorems
- env_identity_cnf: ClosedS cnfLangS f ⇔ f is a projection. The 3-SAT environment's construction is exactly the
  projections.
- env_galois_threeSAT: OnlyProjections threeSATLang and, by galois_pair, every relation is pp-definable. The
  environment is determined by its Pol.
- leaving_env: if a language is closed under a non-projection operation, it does not present SAT. A construction using
  an operation outside Pol is in a different environment. six_leave_env: each of the six leaves the 3-SAT environment.
- env_count_identity: in every presentation, counting over the environment's construction means counting over
  projections. PolSettlesNothing holds and retention97 = 1, by theorem.
- reading_keeps_env: at every n the read writer completes, while cnfLangS still presents SAT, its Pol is still
  projections, and readRetention = 0.

## What the identity turns into (R)/(T)
"The constructions available in the 3-SAT environment are the projections" is now a theorem (env_identity_cnf,
env_galois_threeSAT, leaving_env). Restricting to the construction that combines candidate solutions within the
environment is no longer an added restriction: any other combining operation leaves the environment, by theorem. That
part of the (S) moves to (T).

## How instance reading is classified
Reading the instance is not an operation f : (Fin m → Bool) → Bool that combines candidate solutions. It is the rule 1.1
interface: a 1-bit step reads a tape cell, and it is the same in every environment (2-SAT as well as 3-SAT).
- It does not change the environment: reading_keeps_env shows that with reading, Inv and Pol of 3-SAT are unchanged.
- So the Galois identity does not exclude it. It does not contain it either, because Pol speaks only about combining
  solutions.
- The read writer completes at every white-box n (readRetention = 0 at each instance).
So the identity does not decide whether reading's steps count toward completing the task in the environment.

## Audit of sat_side_chain_identity
(R) 9, (T) 10 (adds the environment identity: env_identity_cnf / env_galois_threeSAT / leaving_env), (S) 1.
(S), now narrowed to this sentence: "the steps of the rule 1.1 read interface (reading instance cells) do not by
themselves complete the task in the environment; completion is counted over the environment's construction". Precise
reason: reading is neither a Pol operation nor a change of Inv, so the Galois identity says nothing about it. 1.1 permits
it. Per white-box n it does complete (theorem). Two ways to make the reading route fail to close at free n:
(a) the stipulation above; or
(b) a statement that no reading process brings its count within n^k+k as n grows ("∀ reading process ¬fits", the
    machine lower-bound shape), which is banned.
Without one of the two, (S) = 0 is not reached. Everything else in the chain is rule encoding or a theorem.
