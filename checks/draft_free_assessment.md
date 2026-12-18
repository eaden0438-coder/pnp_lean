# draft: the free-n restriction as a theorem (answer to audit of routeStep)

File: `checks/draft_free.lean`, which is draft_gs.lean plus section `Free`.
No sorry. Axioms: propext / Classical.choice / Quot.sound (some theorems use fewer).
Committed files, φ_Clay, acceptsWithin, the build and 34c1dc8 are untouched.
`CertifiedFree` does not appear anywhere in section Free.

## (a) Raw transition
- `rawStep g T` / `rawSet`: g's outputs are added with no validity condition.
- `raw_not_trivial`: in SAT's language, majority adds 000 to {100, 010, 001} on the raw step, and majority is
  not a polymorphism. So the raw step does change sets.

## (b) Free-n delivery and the theorem
- `InstC Γ`: a concrete instance (size n', one constraint of Γ, and its placement).
- `inst : (ℕ → ℕ) → InstC Γ`: the instance at assignment f.
- `exists_free_inst`, `freeInst`, `freeInst_surj`: a surjective `inst` exists, so free n reaches every concrete instance.
- `FreeClaim g inst f`: the step's contribution claim at f (g keeps the solutions of the instance at f).
- `DeliveredW`: (∀ f, FreeClaim) ∧ the raw rounds reach a last round. The ∀ f is the same quantifier over the
  step's assignment that `meets` and `SecondCompressionTask` already use.
- **`freeStep_requires_certified`**: surjective inst ⊢ (∀ f, FreeClaim g inst f) ↔ UniformlySound Γ g.
  The restriction is now a theorem, not a transition definition.
- The LK side (`example` at the end of the section): a derivation at free variables yields a derivation under every
  substitution, by `LK.Derivation.rewrite` from Foundation. This is the syntactic counterpart of the ∀ f reading.

## (c) Chain re-derived on the raw step
- `rawStep_cnf`, `rawSet_cnf`, `meetRoundW_cnf_iff`.
- `route_invariance_raw`: DeliveredW g ↔ UniformlySound g ∧ GoalCond, for every g.
- `no_route_raw`.
- `ClayStepsW` / `ClayDerivesW`.
- `sat_side_chain_raw` (hG premise version).
- **`sat_side_chain_raw_wired hCon n hn`**: G := solutions of x₀∨x₁∨x₂, S := ∅, inst := freeInst.
  Gives ¬ClayDerivesW σ_SAT and ¬ClayDerivesW ∼σ_SAT, with no hG and no certification in any transition.

## (d) Non-triviality
- `twoSAT_route_raw`: majority's claim holds at every f (by the theorem), and it delivers.
- `ones_route_raw`: all-ones (1-valid, the constant-1 rule `opOne`, `sound_opOne`) is delivered in one round from
  the EMPTY start. So the empty start does not block all-ones (2-SAT from ∅ remains blocked; see routeSet_two_empty).
- `nonempty_route_raw` (a projection route delivers a white-box n), `clayDerivesW_verum`.

## Remaining encoding gap (exact location)
The restriction has moved out of the transition. It now sits in one place: **the conjunct (∀ f, FreeClaim) in
`DeliveredW`**. That conjunct reads "the step's per-instance claim holds at every assignment of the step".
Two things support it:
1. The ∀ f is the same quantifier over the step's assignment that meets and SecondCompressionTask already use.
2. Foundation's `LK.Derivation.rewrite` gives the syntactic form: a derivation at a free variable gives one under
   every substitution.

What is NOT a theorem: that the Boolean claim "g keeps the solutions of the instance at f" is itself a formula
appearing in the PA derivation. The round model is not extracted from the PA formula, so the link from
"the derivation contains this step" to "it carries the claim at f" is still an encoding.
 could say the restriction moved into delivery. The honest answer: what moved in is "holds at every
substitution" (the eigenvariable property), not "sound on every instance". The equivalence of the two is proved
by `freeStep_requires_certified`.
Making it a full theorem needs the arithmetization of the round claim as a PA formula with free n, plus soundness
(all assignments). That is not done.

## Ban check
No ¬InP SAT or ∀machine shapes, no lower bound. Not definitionally empty: ones/2-SAT/verum/nonempty all deliver.
