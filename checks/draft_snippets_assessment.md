# drafts for gaps 2/3/4 and the "gate as theorem" assessment

Status: DRAFT. Nothing here changes 34c1dc8, the build, φ_Clay, acceptsWithin, or the committed gateP file.
Compiled experiments are in `checks/draft_snippets.lean.txt` (Parts 1–3 compiled, standard axioms, no sorry;
Part 4 is statements only). Wording: shortcuts keep working; no "fail"; no halting/timeout language.

## Gap 4 — target-parametric ∼ end (compiled, Part 1)

```lean
noncomputable def negTargetBodyL (ρ0) (w : Fin 2 → SyntacticTerm ℒₒᵣ) : Semiproposition ℒₒᵣ 1 :=
  Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ (∼(∃¹ matL ρ0) : ArithmeticSemisentence 3)
theorem negTargetBodyL_sat w : negTargetBodyL (ρ0 of σ_SAT) w = negTargetBody w := rfl          -- compiled
theorem descent_ne_targetL (ρ0) (hCon) (p : 𝗣𝗔.Proof (∼σL ρ0)) (hp : IsCutFree p.derivation) : ∃ Γ w x d, StepOf (exs d) p.derivation
theorem clay_ne_endTP' (ρ0) (Γ) (hΓ : OnlyProjectionsS Γ) (hCon) :
    ¬ ∃ p : 𝗣𝗔.Proof (∼σL ρ0), ∃ q : CutFreeForm p, ClayStepsP' Γ ρ0 q.val                    -- compiled
```
Revised `ClayDerivesTPneg T := ∃ p : 𝗣𝗔.Proof (∼T.sentence), ∃ q : CutFreeForm p, ClayStepsP' T.lang T.sentence-matrix q.val`,
where the third clause reads `negTargetBodyL ρ0`. Because `negTargetBodyL_sat` is `rfl`, the satTarget case is
literally the old clause: `clay_ne_endTP` / `clay_coreTP` for satTarget go through unchanged (hCon only).
Feasibility: DONE. Effort to merge into the main file: ~1 hour (replace negTargetBody in ClayStepsP, re-run).
Caveat: for 2-SAT the ∼ end is a statement about ∼σ2; it is not derivable (σ2 true) so it carries no information.

## Gap 2 — option 甲 (delivery clause pinned to the target's matrix) (compiled, Part 2)

```lean
def StopEqLP (ρ0) (ψ) : Prop := ∃ (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ), w 0 = &m ∧ m ∉ (w 1).freeVariables ∧
    ψ = Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ matL ρ0
theorem descent_eq_dataLP ... : ∃ Δ w m τ, w 0 = &m ∧ m ∉ (w 1).freeVariables ∧
    ∃ d : ⊢ᴸᴷ¹ Δ + ⦃(Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ matL ρ0)/[τ]⦄, StepOf (exs d) p.derivation   -- compiled
def DeliverySteps (Γ) (ρ0) (p) : Prop := ∀ Δ w m τ, w 0 = &m → m ∉ (w 1).freeVariables → ∀ d, StepOf (exs d) p.derivation →
    tCellDoneExsP Γ &m (Rew.bShift (w 1)) τ
theorem clay_eq_end_D (ρ0) (Γ) (hΓ : OnlyProjectionsS Γ) (hCon) :
    ¬ ∃ p : 𝗣𝗔.Proof (σL ρ0), ∃ q : CutFreeForm p, DeliverySteps Γ ρ0 q.val                         -- compiled
theorem deliverySteps_iff_of_not_only (hΓ : ¬ OnlyProjectionsS Γ) ... : DeliverySteps Γ ρ0 p ↔ (∀ same steps, meets ...)  -- compiled
```
(1) clay_coreTP' still goes through: the descent lands on the pinned shape directly (the AncEqL line already carries
`embSubsts … ▹ matL ρ0`, so no `matrix_on_lineL` is even needed); the gate is on at every (m, k0, τ) with `m ∉ k0.fv`.
(2) Emptiness / iff-with-provability: with the gate off, `ClayStepsP' ⇔ one-step count on pinned delivery instances`
(not plain provability); with the gate on (SatNat's language) it is blocked by descent + loop, not by shape
(be5ab56_check unchanged: bounded range holds). Loophole for 3-SAT: none; descent is unconditional for every
cut-free form of every proof, and hauptsatzForm covers every PA proof. NOT adopted: an ∃-reading ("some pinned step
meets") — that blocks σ_SAT without using descent at all (shape-driven, the be5ab56 trap).
(3) twoSAT_not_blocked' does NOT drop the premise for an arbitrary PA proof. 甲 removes unrelated steps (other ρ,
closed x slot, k containing x), but a cut-free derivation may contain several instances `ψ(τ_i)` of the pinned
delivery formula (contraction, instances from induction axioms); the sequents there are valid in ℕ whatever τ_i is
(they contain the ∃-formula itself or false negated axioms), so nothing forces τ_i(f) ≤ polyBound. The residue is
exactly: `DeliverySteps` for the chosen cut-free form, i.e. rule 1.3's count on every pinned instance the proof
writes. For an explicit 2-SAT proof it is a checkable property of that derivation; for an arbitrary p it cannot
be proved. This is not a P ≠ NP issue; it is a property of the (hauptsatz) normal form. A possible repair needs a
normal form with at most one pinned instance (Herbrand-style pruning of unused instances); not available here.

## Gap 3 — Horn and XOR targets (Part 4, statements only; statements type-check)

```lean
def hornLangS : LangS := {R | ∃ w s, posCount s ≤ 1 ∧ R = ⟨w, clauseRel s⟩}          -- all widths
def HornNat x := ∃ w, decode x = some w ∧ ∃ φ, encCNF φ = w ∧ (∀ c ∈ φ, IsHornClause c) ∧ φ.Satisfiable
theorem HornNat_iff_SATΓ : HornNat x ↔ SATΓ hornLangS x
noncomputable def hornFormula : ArithmeticSemisentence 1       -- via codeOfPartrec' (primitive recursive check)
theorem hornFormula_spec x : hornFormula.Evalb ![x] ↔ SATΓ hornLangS x
noncomputable def hornTarget : ClayTarget := ⟨hornFormula, hornLangS, hornFormula_spec⟩
theorem not_onlyProjections_hornS : ¬ OnlyProjectionsS hornLangS           -- AND, general width
theorem horn_not_blocked_full (p : 𝗣𝗔.Proof hornTarget.sentence) (h : DeliverySteps hornLangS ρ0_horn (hauptsatzForm p).val) :
    ClayDerivesTP hornTarget
-- XOR: instances are parity systems, not clauses, so SATΓ (CNF-based) does not apply; separate predicate:
def xorLangS : LangS := {R | ∃ w b, R = ⟨w, parityRel w b⟩};  def XorNat x := ∃ F : List (List ℕ × Bool), encode F = x ∧ Satisfiable F
theorem xorFormula_spec x : xorFormula.Evalb ![x] ↔ XorNat x;  theorem not_onlyProjections_xorS (minority, general width)
```
Feasibility: yes, all primitive recursive (brute-force satisfiability is enough; the target formula need not be efficient).
Effort: Horn ≈ 1 day (sign-injectivity lemma for `clauseRelOf`, general-width AND closure, primrec check copying
sat2Formula; reuse of cslib HornSAT is blocked: its module is not built in this lake environment). XOR ≈ 2 days
(own decoder + primrec, general-width parity/minority closure, and a faithfulness statement since SATΓ is CNF-only;
cslib XORSAT also unbuilt). Dual Horn is symmetric to Horn (+0.3 day). The `ClayTarget.spec` field is the only
faithfulness link; for XOR it would be a per-target lemma, not the SATΓ field.

## — can the gate move from the definition into a theorem?

(A) Rule-level definition without gate: plain PA proof, cut-free from hauptsatzForm, each t-cell's count ≤ polyBound.
What the rules can supply for the count: `lastMeetAt` with `again` driven only by rule-level facts. Everything the
rules (1.1 one step per cell, 1.2 the fitting is computation, 1.3 count within n^k+k, plus 命题 A (iii)) say about the
cell is language-blind: the cell's data is (xa, kb, handed t) and never reads ρ0 / e / the language.
PROVED (not a draft): `clay_eq_end_any : ∀ ρ0, ¬ ClayDerivesT (σL ρ0)` — the gate-free reading blocks EVERY target:
2-SAT, L = True, L = False. So the pure rule-level count cannot separate 3-SAT from 2-SAT; it is language-blind.
Any discriminating content must come from a link between the count and the language. That link is what the gate hand-installs.

(B) Rule by rule (official statement, Cook): does it give a link from counting to OnlyProjections?

| Rule | what it supplies | link to OnlyProjections? |
|---|---|---|
| TM model, configuration, step semantics (1.1) | acceptsWithin via universal; one step per cell | No: semantics of machines; no notion of constraint language or closure operation. A link would be a statement about all machines' processes on Γ — a machine-level bound, forbidden |
| T_M(n) as a count over inputs of length n | white-box n; bounded-range fit (`boundedRange_fits`) | No: gives the bounded side only; language-blind |
| P: ∃k ∀n T_M(n) ≤ n^k+k, k fixed per machine (1.3) | the window; ∃k before ∀n; 命题 A (iii) ⇒ `SecondCompressionTask` | Gives the TASK (language-independent, proved). Does not give the language dependence |
| NP: verifier / certificate characterisation (1.4) | SAT(Γ) ∈ NP for every Γ (assignment = certificate, check bounded-arity constraints) | Supplies the bounded-arity local constraint format, the same for 2-SAT and 3-SAT; no distinction |
| Poly-time reducibility | preorder between languages; pp-definability gives reductions (easy direction: simpler into richer) | Reductions go from tractable into 3-SAT; the needed reverse direction would be P = NP. No link to the loop |
| NP-completeness of SAT (Cook–Levin) | every verifier's local constraints embed into 3-clauses with O(1) gadgets: `every_relation_pp_threeSAT` is the Boolean-constraint form | Characterises the ENVIRONMENT (universality), see below; not the delivery step's count |
| the question P = NP | the target itself | circular if used as a link |

Bridge candidate (R4+R5+R6 vocabulary, non-forbidden, compiled, Part 3): the Galois connection.
`onlyProjections_of_pp_all (Γ) (h : ∀ R : Bool^3 → Bool, PPDefS Γ R) : OnlyProjectionsS Γ` (standard axioms).
With `every_relation_pp_threeSAT` this recovers `onlyProjections_cnf` from "Γ's pp-closure is everything", and
"pp-closure is everything" is exactly the rule-level notion that every NP verifier's constraints reduce into Γ.
(The converse, OnlyProjections ⇒ pp-closure everything, is the Inv–Pol theorem; est. 1 day in Lean.)
So the trigger can be stated, without reference to polymorphisms, as: Γ is UNIVERSAL for Boolean constraints
(every relation pp-defines into it). It is a property of the environment, derived from the language; it does not
mention machines, P ≠ NP, or any bound.

The exact missing link (what no rule supplies): from universality of Γ to a statement about the
shortcut's own process. The paper's step reads: "if the environment has no closure operation, the shortcut's own
process is not supplied by the environment, hence it is computation counted by 1.2/1.3 (a second compression)".
In Lean the second half is a statement of the form
  `Universal Γ → ∀ (shortcut) , process(shortcut) is not discharged by structure`,
which requires a formal definition of "the process is discharged by structure". The only formalisations I can
find are (a) shortcut = polymorphism-driven (algebraic algorithm): then Universal ⇒ projections ⇒ the
algorithm class is trivial (provable, family level); but writing "shortcuts are polymorphism-driven" into the
definition is again an installed gate; (b) shortcut = arbitrary machine e with bound: then "not discharged" means
no e meets the window = SAT ∉ P type (forbidden, ⇔ P ≠ NP / ETH-strength).
On the other side (non-projection Γ ⇒ one step) the true statement is an UPPER bound: Schaefer's algorithms give
e with `acceptsWithin` within n^k+k, i.e. SAT(Γ) ∈ P. That is not forbidden and is provable in principle (cslib has
TwoSAT/HornSAT/XORSAT mem_P, unbuilt here; needs bridging to acceptsWithin), but it yields TRUTH in ℕ of σ2, not a
PA proof, and it does not feed into a derivation's step count without choosing the proof.

(i) (B) without forbidden shapes: not provable. Making the loop in 3-SAT a theorem needs the missing link above;
every formalisation of it is either a class restriction (hand-installed) or a machine-level statement (forbidden).
(ii) Emptiness: avoided only because the gate is explicit; a gate-free language-blind reading is not empty but blocks
everything (`clay_eq_end_any`). A gate-free reading that reads the delivered machine's run (acceptsWithin e x τ)
makes ClayDerives σ_SAT amount to "the delivered e meets the window on all x", whose negation is SAT ∉ P-in-PA shape.
(iii) Collapse: a gate-free definition whose clauses are only `meets` on delivery instances collapses toward plain PA
provability (cf. `layerSteps_always`, `clayDerivesLayer_iff`); then `clay_coreR` would be an independence claim that
hCon alone cannot give.

Recommendation. Do not claim the gate is a theorem. State the system honestly as two layers:
1. DERIVED from the rules (proved): the task `SecondCompressionTask` (命题 A (iii) at fixed k, rule 1.3), the loop
   (1.2: no last round while the task stands), language-blindness (`clay_eq_end_any`), and bounded-range fit.
2. ONE explicit interpretive rule, named and isolated: "1.2*: where the environment supplies no closure operation
   (Γ universal), the shortcut's own process is not supplied by the environment and is itself a t-cell." Its
   formal content is the single conjunct `OnlyProjectionsS Γ` (equivalently Universal Γ via the Galois bridge),
   computed from the target's language (`satNat_iff_SATΓ`), not assumed about σ_SAT or P ≠ NP.
Then `clay_coreTP` is a theorem about PA under the Clay rules plus 1.2*, with 1.2* identified as the one place
where the 2-SAT/3-SAT distinction enters. "MyDerives" objection is answered by naming 1.2* openly, proving
the rule-level part separately, and showing that without 1.2* the system is language-blind. Pursuing a proof of
1.2* from 1.1–1.4 would be a proof of a machine-level statement; not recommended.
