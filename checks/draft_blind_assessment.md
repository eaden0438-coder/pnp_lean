# draft: can instance-blindness be derived from "x is free at the delivery step"?

File: `checks/draft_blind.lean`, which is draft_admissible.lean plus section Blind.
No sorry. Axioms: propext / Classical.choice / Quot.sound. No models, soundness or completeness, and no machine
quantification. Committed files, φ_Clay, acceptsWithin, the build and 34c1dc8 are untouched.
The non-triviality checks are carried over and still compile: twoSAT_admissible_delivers, ones_admissible_delivers,
nonempty_admissible, clayDerivesD_verum, admissible_nontrivial.

## Short answer
**No.** The clause cannot be derived. The trap is hit, and the clause is still a definitional ban.

## Syntactic facts proved
- `access_terms_only`: rewriting the free variables of the delivery step's formula only changes its term slots.
  The three components (polyBoundGraph, acceptsWithinFormula, satFormula) are untouched.
- `step_formula_varies`: Rew.rewrite e ▹ accessForm P A S w τ = accessForm P A S (rewrite e ∘ w) (rewrite e τ).
  After a substitution, the x slot is the substituted term.
- `access_step_every_substitution`: the delivery step stays derivable under every substitution.

## Why "the step is the same for every substitution, so the delivery cannot vary with x" is invalid
1. The step's sequent is NOT the same under substitution (step_formula_varies). What stays the same is the
   SCHEMA, i.e. a uniform derivation in x. Being uniform in x is not the same as being independent of x.
2. In the formula, x appears in acceptsWithinFormula(e, x, t) and satFormula(x). Its value is therefore exactly
   the instance. A uniform schema in x is precisely the form "one procedure for all instances", i.e. D(x).
   Concluding instance-blindness from uniformity would put the conclusion into the premise.
3. The Boolean round model is not extracted from the derivation (the gap). Nothing in the derivation's
   syntax refers to the Boolean candidate set, so no syntactic fact can bound what D does with x.

## The trap witness (proved)
- `solD I`: an operator that also reads the instance I and adds I's solutions.
- `solD_correct_on_instance`: it is correct on its own instance.
- `solD_delivers`: it delivers SAT's free-n data in one round (the round model does not count the operator's
  inner steps).
- `ppDefS_false`, `solD_not_correct`: it is not admissible (correct only on its own instance).
- `trap_witness` bundles the three facts.

So once D is allowed to read x / the instance, the SAT-side conclusion no longer holds. Any upper bound covering
every instance-aware D would be a statement about all uniform procedures of x, i.e. the judgment_barrier /
SAT∉P shape, which is forbidden and also unprovable. I did not attempt it.

## The remaining clause: a definitional ban, not a theorem (verbatim)
> "交付算子不以实例（x 的值，即约束列表）为输入：DOp 的输入只有环境语言 Γ 和当前候选 T。"

In Lean this is the type `DOp := (Γ : LangS) → (n : ℕ) → Set (Fin n → Bool) → Set (Fin n → Bool)`
(no instance argument). DCorrect's quantification over every instance over ⟨Γ,=⟩ follows from it.
`trap_witness` shows the clause is exactly what separates admissible from instance-aware operators. It cannot be
derived from Clay rules 1.1–1.3, from the target's correctness requirement, or from the syntax of the
derivation (x being free).
