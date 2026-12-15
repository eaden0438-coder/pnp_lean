# draft: making the "for every substitution" claim come from the derivation

File: `checks/draft_claim.lean`, which is draft_free.lean plus section `Claim`.
No sorry. Axioms: propext / Classical.choice / Quot.sound.
Committed files, φ_Clay, acceptsWithin, the build and 34c1dc8 are untouched.

## Ban check first
Using soundness over ℕ conflicts with the standing ban:
- forbid models;
- `checks/taint_v1.lean` flags `models_of_provable` / `models_zfc` / `consistent_of_model`;
- `PCNPStep2/Forcing.lean` (models_of_provable) is excluded from the Clay chain.

The other candidate truth link is Σ₁-completeness plus hCon (if the claim were false, PA would prove its negation).
It is also not model-free in Foundation. `sigma_one_completeness_iff` / `R0.model_complete` are proved by
quantifying over all models M of R0 (`bold_sigma_one_completeness (M := M)`), i.e. through completeness.
So that route is closed too, and the syntactic route was taken.

## Proved (syntactic only)
1. `claimFormula χ` / `claimFormula_spec`: an arithmetization template. Any Nat.Partrec' 0/1 check χ of the round
   claim on an instance code y becomes a formula with one free slot. Its spec is `Evalb ![y] ↔ χ = 1`
   (same construction as onesFormula / sat2Formula). This is a formula spec, not a provability-to-truth link.
2. `delivery_step_every_substitution hCon p hp`: for every PA proof of σ_SAT with cut-free form, its delivery
   step d (at the free &m) is a sub-derivation, and for EVERY substitution e of its free variables the rewritten
   sequent is derivable (`LK.Derivation.rewrite`). "Every substitution" now comes from the derivation.
3. `claim_every_instance`: 𝗣𝗔 ⊢ ∀¹ φ gives 𝗣𝗔 ⊢ φ(t) for every closed term t (Foundation's
   `Theory.Proof.specialize`, LK only).

## Exact remaining encoding gap
The item in DeliveredW (a83b053) is the BOOLEAN statement `∀ f, FreeClaim g inst f` ("g keeps the instance's
solutions at f"). The derivation gives `∀ n', 𝗣𝗔 ⊢ C(n̄')`, or the derivability of the substituted sequent.
Going from "PA proves C at n'" to "C holds at n'" (the Boolean fact that `freeStep_requires_certified` needs to
reach UniformlySound / projection) requires a truth link:
- soundness (models_of_provable): banned;
- Σ₁-completeness + hCon: proved in Foundation via models / completeness, so banned too.

The only model-free closer would be a syntactic Δ₀-completeness built from scratch: for each false Δ₀ instance,
an explicit PA refutation, by structural recursion on the formula and numerals. Foundation does not have this
in a model-free form. It is a large build (estimated at weeks) and was not done.

There is a second, smaller gap: a concrete χ_g for the SAT round claim (decoding the clause sign list, plus a
finite check over m-tuples) with a Nat.Partrec' proof. It is feasible in the onesChar style but heavy, and it was
not done, because it does not help close the truth link.

## Consequence for the chain
`sat_side_chain_raw_wired` cannot be re-proved with the item derived. What the derivation yields is
"provable at every substitution", and turning that into the Boolean claim is exactly the banned link.
Putting it in as a premise (∀ f, PA ⊢ C(f) → FreeClaim f) would be soundness disguised as a premise, so it was
not done. The a83b053 version is kept as is.
The non-triviality checks are kept unchanged and still compile: ones_route_raw, twoSAT_route_raw,
nonempty_route_raw, clayDerivesW_verum.

## Ban check
No soundness, models or completeness used. No ¬InP SAT, no lower bound, no emptiness.
