# rule-only first-step judgment: candidate statements (NO proofs)

Requirement. A first-step judgment J that:
- comes only from the Clay rules (Cook: TM model, step count T_M(n), T_M(n) ≤ n^k+k with k fixed per machine,
  P/NP 1.4, poly-time reducibility);
- uses no classification by the form of the definition;
- does not block all-ones, 2-SAT, reachability, matching, palindromes, sorted-check;
- keeps σ_SAT blocked with no SAT∉P shape, no machine lower bound, no independence claim, no emptiness.

hScan / clay_core1 is stopped . Nothing partial was committed; scratch only in /tmp.

Shared notation (existing repo objects):
```lean
-- Cook/Clay 1.3–1.4 for a decision formula ρ (acceptsWithin, polyBound unchanged)
def FitBy (ρ : ArithmeticSemisentence 1) (e k : ℕ) : Prop :=
  ∀ x, acceptsWithin e x (polyBound x k) ↔ ρ.Evalb ![x]
def InP (ρ : ArithmeticSemisentence 1) : Prop := ∃ e k, FitBy ρ e k
-- its arithmetic sentence (as in σ_SAT's matrix): fitSentence ρ e k : Sentence ℒₒᵣ
```

## Structural fact behind all candidates (statement; one-line proof, not written)
```lean
theorem judgment_barrier (J : ArithmeticSemisentence 1 → Prop)
    (hcover : ∀ ρ, InP ρ → J ρ)        -- no P problem is blocked
    (hsat   : ¬ J satFormula) :         -- σ_SAT is blocked by a theorem
    ¬ InP satFormula                    -- = SAT ∉ P
```
In words: if the judgment lets through EVERY problem that really fits n^k+k, and it provably refuses SAT, then
that refusal is already a proof that SAT does not fit. So "no overblocking at all" and "σ_SAT refused by a theorem
without the SAT∉P shape" cannot both hold for a judgment whose coverage is "really fits".
The only way out is a judgment whose coverage is NOT "really fits" but "fit is supplied by something". Each
candidate below picks a supplier. The question for each is whether the supplier is rule-only and what refusing
SAT then means.

## Candidate J1: true fit (Cook's definition read directly)
```lean
def J1 (ρ) : Prop := InP ρ
```
Rule-only: yes (it IS 1.3–1.4). No form classification.
Coverage: all P problems, including reachability, matching, palindromes, sorted-check.
SAT side: ¬J1 satFormula is SAT ∉ P. Stuck: SAT∉P collapse.

## Candidate J2: supplied by the environment through Cook's reducibility (generalizes DischargedEnv)
```lean
def J2 (ρ) : Prop := ∃ Γ, EnvSupplies Γ ∧ PolyReduces ρ (SATΓ Γ)   -- PolyReduces: Cook's ≤ₚ, k fixed
```
Rule-only: uses 1.4 reducibility plus the environment's closure ops. No form classification of ρ itself.
Coverage: all P problems. Horn-SAT is P-complete (already under log-space reductions), and under ≤ₚ any L ∈ P
reduces to any non-trivial set. So J2 ρ ↔ InP ρ, given Schaefer's upper bound for the six closure ops.
SAT side: ¬J2 satFormula ↔ SAT ∉ P. Stuck: SAT∉P collapse (J2 is J1 in disguise).
Note: `not_dischargedEnv_sat` stays true and proved, but it only rules out SAT being presented AS SAT(Γ); it does
not rule out SAT reducing to SAT(Γ).

## Candidate J3: supplied by a PA proof of a fit (witness plus certified bound)
```lean
def J3 (ρ) : Prop := ∃ e k, Nonempty (𝗣𝗔.Proof (fitSentence ρ e k))
```
Rule-only: the fit is Cook's; the supplier is a proof. No form classification.
Coverage: every P problem with a PA-certified algorithm. That includes all six named targets (their standard
algorithms and bounds are PA-provable), so no overblocking in practice.
SAT side: ¬J3 satFormula means PA proves no fit for SAT. That is an unprovability claim about PA (independence
type), not obtainable from hCon. Used as a gate it gives ClayDerives ≈ PA provability (b2cb7d8 collapse).
It also falls under: a proof is not a compressed computation.
Stuck: independence claim / collapse to provability.

## Candidate J4: supplied by a weak base theory (Buss S¹₂: "polynomial-time reasoning")
```lean
def J4 (ρ) : Prop := ∃ e k, ⊢ fitSentence ρ e k -- or: ρ provably Δᵇ₁ in S¹₂
```
Rule-only: S¹₂ is exactly the arithmetic of the 1.3 bound n^k+k (Buss: S¹₂-provably total Σᵇ₁ functions = FP;
Δᵇ₁ predicates = P). No form classification.
Coverage: every P predicate has an S¹₂-provable Δᵇ₁ definition for SOME formula, so all six targets.
SAT side: ¬J4 satFormula means S¹₂ does not prove SAT ∈ P. This is open (Krajíček–Pudlák-type unprovability), so
it is again an independence-type claim, now for a weak theory. It is also formula-dependent: J4 for a GIVEN ρ
vs. for some equivalent ρ'. Making it formula-invariant reintroduces ∃ρ', i.e. J1.
Stuck: independence claim (weak-theory version).

## Candidate J5: per white-box n, k fixed (paper 1.7, bounded range)
```lean
def J5 (ρ) : Prop := ∀ N, ∃ e k, ∀ x, inputLen x ≤ N → (acceptsWithin e x (polyBound x k) ↔ ρ.Evalb ![x])
```
Rule-only: yes (`boundedRange_fits`). Coverage: everything, SAT included, because finite tables fit.
SAT side: J5 satFormula is TRUE, so σ_SAT is not blocked. Stuck: under-blocking (no distinction).

## Candidate J6: the language-blind task (status quo, SecondCompressionTask at free n)
Rule-only: yes (命题 A (iii)). Coverage: none: `clay_eq_end_any` blocks every target, all-ones included.
Stuck: total overblocking (`bridge_not_theorem`).

## Summary
| J | rule-only | overblocks P? | SAT side is |
|---|---|---|---|
| J1 InP | yes | no | SAT∉P |
| J2 env + ≤ₚ | yes | no | SAT∉P (J2 ↔ J1) |
| J3 PA-certified fit | yes | no (in practice) | PA-unprovability / collapse |
| J4 S¹₂-certified fit | yes | no | open weak-theory unprovability |
| J5 per white-box n | yes | no | SAT not blocked |
| J6 blind task | yes | everything | blocks all |
| (05db96a OneStep) | form-based | yes (reachability, …) | provable (hScan) |

No candidate avoids both. Encoding gap, stated exactly: rules 1.1–1.3 measure a GIVEN machine (T_M(n) for M)
and supply no machine. A judgment built from those rules alone has only four ways to get its first-step fit:
(a) quantify over all machines (J1/J2): refusing SAT is SAT∉P;
(b) take the machine from a proof (J3/J4): refusing SAT is an unprovability claim, or collapse to provability;
(c) take it from the form of the definition (OneStep): overblocks P problems;
(d) use no machine (J5/J6): under- or overblocks uniformly.
`judgment_barrier` shows (a) is forced whenever coverage is "really fits". What the encoding lacks is a fourth
supplier that is neither a machine quantifier, nor a proof, nor a form, and that supplies the first step for
every P problem but provably not for SAT. By `judgment_barrier`, any such supplier whose coverage matches P
would carry a SAT∉P proof inside it. So the gap cannot be closed without one of the banned shapes; it can only
be relocated.
# J7: "the target has specialness (特殊性)". Statements only, no proofs.

## J7 main variant : classify, do not refuse
```lean
-- OwnStruct ρ : the target's own structure supplies the first step (candidates below)
-- classification: a fit for a target without own structure is a second-step fit
def ClayStepsC (ρ) p : Prop := ∀ delivery step, OwnStruct ρ ∨ OwnProcessDelivers (step data)   -- = ClayStepsG
theorem clay_coreC (hSAT : ¬ OwnStruct satFormula) (hCon) :
    ¬ ClayDerivesC satFormula σ_SAT ∧ ¬ ClayDerivesC satFormula (∼σ_SAT)
theorem derivesC_of_own (h : OwnStruct ρ) (p : 𝗣𝗔.Proof φ) : ClayDerivesC ρ φ
```
This is exactly the already-proved pattern (`clay_coreF`, `clay_core1`, `blocked1_of_not`, `derives1_of_oneStep`),
with OwnStruct in place of DischargedEnv / OneStep. Once ¬OwnStruct satFormula is a theorem, clay_coreC goes
through with hCon only.

Does it escape `judgment_barrier`? Formally YES. The barrier needs `hcover : ∀ ρ, InP ρ → J ρ`. The classification
reading does not claim it: a target that fits but has no own structure is routed to step two, not counted as
"first step supplied". So ¬OwnStruct SAT says nothing about InP SAT, and the shortcut is not denied
(`ownProcess_bounded`: per white-box n the second-step process delivers).
- = end: ClayDerivesC σ_SAT runs into the no-last-round loop at the free-n delivery step (命题 A (iii)). This
  holds for every PA proof, including a hypothetical one for a magic shortcut. That is the classification.
- ≠ end: ∼σ_SAT is blocked by the same loop at the negation step (`secondCompressionTask_target`). It is not
  derivable because the classification never turns into "no fit exists".
What it costs (the MyDerives objection, stated plainly): ClayDerivesC σ_SAT stays false even in a world where
SAT ∈ P with a PA proof. That is the intended hybrid-environment reading, not a refusal of the fit.

Remaining link: OwnStruct must (i) hold for all-ones, 2-SAT, reachability, matching, (ii) provably not hold for
satFormula, (iii) depend on the predicate only, (iv) not be "fits n^k+k" in disguise.
New constraint found here, (v) reduction consistency: the Clay rules include Cook's ≤ₚ and SAT's NP-completeness.
- If OwnStruct is closed downward under ≤ₚ and contains one nontrivial P set (reachability), it contains all of
  P (every L ∈ P ≤ₚ any nontrivial set). Then hcover holds and ¬OwnStruct SAT ⇒ SAT ∉ P: the barrier bites again.
- Under weaker reductions (first-order projections) the same argument gives NL ⊆ OwnStruct, so ¬OwnStruct SAT
  ⇒ NP ⊄ NL (open, a lower bound).
- If OwnStruct is NOT reduction-closed, NP-complete targets can be classified differently from SAT (see J7b):
  the = end leaks through another NP-complete target.

## OwnStruct candidates
### J7a: nontrivial polymorphism on a witness space
```lean
def WitnessSpecial (ρ) : Prop := ∃ (R : ℕ → List Bool → Prop) (k m : ℕ) (f : (Fin m → Bool) → Bool),
  NonProj f ∧ PolyCheck R k ∧ (∀ x, ρ.Evalb ![x] ↔ ∃ y, y.length ≤ polyBound x k ∧ R x y) ∧
  ∀ x n, Closed (fun y : Fin n → Bool => R x (List.ofFn y)) f
```
- Stability: predicate-level (∃R). Tests: every L ∈ P is special via the trivial witness R x y := L x ∧ y = [].
  The solution set is ∅ or one point, closed under every idempotent f.
- So all-ones, 2-SAT, reachability, matching pass. But ¬WitnessSpecial SAT ⇒ SAT ∉ P (hcover holds): SAT∉P shape.
- Fixing R to the "natural" witness (assignment, path, matching) makes it depend on the presentation (form).
  It also overblocks: path sets and perfect-matching sets are not closed under coordinatewise majority/AND/OR.

### J7b: nontrivial polymorphism of the predicate's own length slices
```lean
def SliceSpecial (ρ) : Prop := ∃ (m : ℕ) (f : (Fin m → Bool) → Bool), NonProj f ∧
  ∀ n, Closed (fun b : Fin n → Bool => ρ.Evalb ![ofBits b]) f
```
- Stability: predicate-level. Tests:
  - all-ones passes (closed under every idempotent f).
  - reachability (0→1 path, adjacency bits) and matching (adjacency bits) are monotone, so closed under OR: pass.
  - palindromes and sorted-check pass too.
  - 2-SAT under the CNF encoding has no reason to pass. Its closure ops act on assignments, not encoded
    instances, so it needs `∨ DischargedEnv`.
- SAT side: "SatNat slices are projection-only" is plausible pure combinatorics of encCNF. No SAT∉P is needed.
  Unproven.
- Stuck: not reduction-consistent (v). CLIQUE, Ham-path (monotone, OR-closed) and 3-COL (AND-closed) are
  NP-complete yet special. A PA proof that CLIQUE ∈ P would make the CLIQUE target derivable while σ_SAT stays
  blocked. So the "= end unreachable" claim survives only for the SAT encoding, not for P = NP as Clay states it
  (any NP-complete set).

### J7c: not universal ("3-SAT is the generic object")
```lean
def NotUniversal (ρ) : Prop := ¬ Reduces satFormula ρ        -- Reduces: pp-construction / gadget / fop / ≤ₚ
```
- SAT side: ¬NotUniversal SAT is trivial (identity reduction). No SAT∉P, no lower bound. Clean.
- CSP targets: with pp-constructions, "not pp-constructing 3-SAT" ⇔ Taylor polymorphism ⇔ tractable
  (Barto–Opršal–Pinsker + Bulatov/Zhuk). 2-SAT, Horn and XOR pass by proved theorems (upper bounds).
- Stuck: non-CSP targets. pp-constructions need a finite template, and reachability / matching have none.
  With a general reduction class, unblocking a P target L means proving SAT does not reduce to L:
  - for ≤ₚ, ¬(SAT ≤ₚ REACH) ⇔ SAT ∉ P;
  - for fop, ⇔ NP ⊄ NL.
  The barrier is reversed: the SAT side is free, and every P target costs a lower bound to be let through
  (overblocking unless an open separation is proved).

### J7d: needs auxiliary (∃) variables (correspondences (2)/(3))
```lean
-- qfpp: definable as a conjunction of Γ-atoms with variable identification, NO ∃ (auxiliary) variables
def QFPPDef (Γ : LangS) (R : (Fin w → Bool) → Bool) : Prop := ∃ atoms : List (Atom w), (∀ A ∈ atoms, ⟨A.w, A.rel⟩ ∈ Γ) ∧ ∀ t, R t ↔ ppRel atoms t
def AuxFree (Γ) : Prop := ∀ w (R : (Fin w → Bool) → Bool), PPDefS Γ R → QFPPDef Γ R   -- own structure: no aux needed
theorem threeSAT_needs_aux : ¬ QFPPDef (ofLang threeSATLang) (clauseRel (fun _ : Fin 4 => true))   -- provable
```
- `threeSAT_needs_aux` is provable combinatorics (no SAT∉P): a 3-clause on ≤4 variables excludes ≥2 of the 16
  assignments, but the 4-clause excludes exactly 1. Together with `every_relation_pp_threeSAT` this is
  correspondence (3) as a real theorem: 3-SAT expresses everything, but wide relations only through auxiliary
  variables. (The qfpp Galois connection is with PARTIAL polymorphisms (Romov; Jonsson–Lagerkvist–Nordh–
  Zanuttini), so AuxFree is a partial-polymorphism notion, not the gate in disguise.)
- Stuck 1, σ_SAT is general CNF: SatNat's language is cnfLangS (all widths). Every Boolean relation is qfpp from
  cnfLangS directly (its CNF), so AuxFree cnfLangS-style holds and σ_SAT would NOT be blocked. The criterion
  separates width-3 3-SAT from 2-SAT, not general SAT. Changing the target to width-3 3-SAT changes σ_SAT
  (not allowed).
- Stuck 2, overblocking: bounded-width Horn (wide Horn clauses need a chain, like 3-SAT) needs aux; reachability
  (∃ path; Datalog fixpoint "reached(v)" per vertex) and matching (∃ edge set) are presented only with aux
  variables. So "needs aux" holds for them too.
- Stuck 3, stability: depends on the chosen language/presentation (width-3 vs all widths), not on the predicate.
- On the aux-variables-vs-time link: in Cook–Levin the auxiliary variables ARE the time steps (tableau cells),
  and the same holds for P problems (BFS layers for reachability, augmenting paths for matching). So aux
  variables correspond to step-2 computation for every problem, not specifically for 3-SAT. The shape
  match (2) is real, but it does not single out 3-SAT.

### J7e: small polyhedral description (extended formulation)
- SAT-type polytopes have exponential extension complexity (Fiorini–Massar–Pokutta–Tiwary–de Wolf 2012,
  unconditional). But so does the perfect-matching polytope (Rothvoss 2014). Overblocks matching, and is itself a
  model lower bound.

## J7 summary
| OwnStruct | predicate-only | all-ones | 2-SAT | reach | matching | σ_SAT side | stuck at |
|---|---|---|---|---|---|---|---|
| J7a witness pol | yes | ✓ | ✓ | ✓ | ✓ | SAT∉P | barrier (hcover) |
| J7b slice pol (∨ Env) | yes | ✓ | ✓ | ✓ | ✓ | combinatorics (unproven) | ≤ₚ inconsistency (CLIQUE) |
| J7c not universal | yes | (≤ₚ: SAT∉P) | ✓ (pp) | lower bound | lower bound | trivial | P side costs separations |
| J7d aux-free | no | ? | ✓ | ✗ | ✗ | NOT blocked (cnfLangS) | width-3 only, overblocks |
| J7e small EF | yes | ✓ | ✓ | ? | ✗ (Rothvoss) | proved LB | overblocks, lower bound |

Encoding gap, stated exactly. The classification reading (J7 main) does escape `judgment_barrier`. What it needs
is OwnStruct with (i)–(v). (v), consistency with Cook's ≤ₚ (a Clay rule), is where every candidate stops:
- reduction-closed + covers one nontrivial P set ⇒ covers all of P ⇒ the SAT side is SAT∉P (J7a, J7c under ≤ₚ);
- not reduction-closed ⇒ another NP-complete target (CLIQUE, 3-COL) is "special", and the = end for P = NP leaks
  through it (J7b);
- presentation-level structure (aux variables, natural witness) ⇒ not predicate-stable and overblocks
  reachability/matching (J7a-natural, J7d).
The one route left open is to fix the classification to the SAT target alone. That is J7b with the explicit
convention that σ_SAT (not P = NP in general) is the target judged; σ_SAT is φ_Clay's own sentence. It needs one
combinatorial theorem (SatNat slices projection-only, no SAT∉P) and would then give clay_coreC with hCon only. But
it cannot be stated reduction-invariantly. Whether "σ_SAT as the official sentence" is acceptable as that
convention is call.
# J7 core: projection is the key; is step two a projection? Statements only.

## (A) The projection line, made precise
Facts (standard Boolean clone theory, Post lattice / Geiger / Bodnarchuk–Kaluzhnin–Kotov–Romov):
- A1. Pol(Γ) = projections ⇔ ⟨Γ⟩ = all Boolean relations ⇔ Γ pp-interdefinable with 3-SAT. In the repo:
  `onlyProjections_cnf`, `every_relation_pp_threeSAT`, `onlyProjections_of_pp_all` (easy direction).
  1-in-3-SAT belongs here (standard; not checked in Lean).
- A2. Every Schaefer-tractable Γ has a non-projection polymorphism (`not_only_of_envSupplies`, proved).
- A3. The converse of A2 is false: NAE-3SAT has the non-projection polymorphism ¬ (`not_onlyProjections_nae`,
  `not_envSupplies_nae`, proved) and is NP-complete. The only Boolean clone above Proj that is NP-hard is the one
  generated by negation (self-complementary languages).
So the line "a non-projection op is available" lets NAE through. The precise line is "a non-projection
IDEMPOTENT op is available, or Γ is 0-/1-valid". For Boolean languages this is exactly Schaefer = `EnvSupplies`
(majority, minority, AND, OR are idempotent; op0/op1 are the valid cases).
```lean
def IdemOnlyProj (Γ : LangS) : Prop :=
  ∀ m (f : (Fin m → Bool) → Bool), ClosedS Γ f → (∀ b, f (fun _ => b) = b) → ∃ i, f = fun t => t i
theorem idemOnlyProj_cnf : IdemOnlyProj cnfLangS                         -- from onlyProjections_cnf, 1 line
theorem idemOnlyProj_nae : IdemOnlyProj naeLangS                         -- NAE blocked again (needs a proof)
theorem envSupplies_iff (Γ) (hfin : Γ.Finite) :
  EnvSupplies Γ ↔ ¬ IdemOnlyProj Γ ∨ ClosedS Γ op0 ∨ ClosedS Γ op1        -- Post lattice; long, statement only
```
For σ_SAT nothing changes: cnfLangS has Pol = projections outright. The refinement matters only for which other
targets pass.

## (B) Is step two a projection? The bridge, link by link
```lean
/-- a step-2 round map: an m-ary operation on assignments that must preserve the target's relations
  (a sound way to combine m solution candidates into one). -/
def RoundMap (Γ : LangS) (m : ℕ) : Type := {f : (Fin m → Bool) → Bool // ClosedS Γ f}

/-- B1 (theorem, 1 line from onlyProjections_cnf): in SAT's environment every round map is a projection. -/
theorem roundMap_proj_cnf {m} (f : RoundMap cnfLangS m) : ∃ i : Fin m, f.1 = fun t => t i

/-- B2 (theorem, easy): a projection generates nothing new. Closing any candidate set S ⊆ solutions
  under the round maps returns S itself ("hands back one input unchanged, merges nothing"). -/
def roundClosure (Γ : LangS) (S : Set (Fin n → Bool)) : Set (Fin n → Bool)   -- least superset closed under all RoundMaps
theorem roundClosure_cnf (S) : roundClosure cnfLangS S = S

/-- B3 (theorem, easy): 2-SAT/Horn/XOR do generate something new; some S grows (majority/AND/minority). -/
theorem roundClosure_grows_two : ∃ n (S : Set (Fin n → Bool)), roundClosure twoLangS S ≠ S

/-- B4 (clause, NOT a theorem): "the round goal is unchanged" is read as the delivery data (xa, kb) carried to
  the next round unchanged, i.e. MeetRound.again with the same SecondCompressionTask xa kb. -/
-- MeetRound already carries the same (xa, kb) every round; B2 explains WHY the goal does not shrink in SAT's
-- environment, and B3 why it can in 2-SAT's. With B4 the existing lemmas apply unchanged:
--   no_lastMeetAtE ⟨…, secondCompressionTask_exs …⟩ / secondCompressionTask_target → no last round.
```
Status of each link:
- B1, B2, B3: real theorems about the environment, and provable. B1 is literally `onlyProjections_cnf`. B2 is an
  induction on the closure. B3 is a 3-element example via `twoClause_maj`. No machine is mentioned.
- "Every step-2 operation IS a RoundMap" (an operation on assignments preserving SATΓ's relations): this must be
  a DEFINITIONAL clause (classification). As a theorem about all algorithms it is false in general: DPLL,
  resolution and PPSZ act on formulas and partial assignments, not by coordinatewise combination of solutions.
  And if it were provable for every polynomial algorithm, then with B1 it would give SAT ∉ P: "every poly
  algorithm comes from a non-projection polymorphism" + Pol(cnf) = Proj ⇒ SAT ∉ P. So it can only be the
  classification "a fit for a target whose environment has only projections is, by definition, a step-2 fit".
- B4: "goal unchanged ⇒ same SecondCompressionTask ⇒ MeetRound.again" is also a clause. It identifies the
  solution-space statement (closure = S) with the time-side statement (same (xa, kb), the window still open at
  free n). No Lean theorem turns the first into the second; this is the same shape-only link flagged at.

Checks:
- judgment_barrier: escaped (classification). Nothing says SAT has no fit. A fit is routed to step two, and on
  any single white-box n step two delivers (`ownProcess_bounded`).
- No lower bound and no SAT∉P: B1–B3 talk about Γ only. The SAT∉P shape appears only if the RoundMap clause is
  claimed as a theorem about all algorithms (above).
- No emptiness: verum, `be5ab56_checkF`, bounded n.
- 2-SAT/Horn/XOR escape: B3 (non-projection idempotent ops). The gate is off and they are derivable from any PA
  proof (`twoSAT_derivesF`; Horn/XOR once their target formulas exist).
- = end: ClayDerives σ_SAT → delivery step at free n → (B1, B2, B4) same goal → no last round.
- ≠ end: ∼σ_SAT → negation step → same loop → not derivable, because the shortcut is never denied.

## Reachability, matching, all-ones
- Reachability: natural template. "t is NOT reachable from s" = SAT(Γ_R) with Γ_R = {≤, {0}, {1}} (x_s = 1,
  x_u ≤ x_v per edge, x_t = 0). ≤ is closed under majority, AND and OR, so Γ_R has non-projection idempotent ops.
  Reachability = complement of SAT(Γ_R). To pass, two things must be allowed:
  (i) complement (P is closed under complement; Clay's P is too);
  (ii) the fixed edge-by-edge translation graph ↦ Γ_R-instance (a pp-interpretation).
  Caution: allowing arbitrary translations brings back ≤ₚ, and then Horn-SAT's P-completeness makes the SAT
  side SAT∉P (J7c/(v)). Only pp-interpretations into a FIXED finite template keep it clean.
- Matching: no finite-template CSP (perfect matching needs exact counting; it is not pp-interpretable in a finite
  Boolean template). It is not covered by the projection line. Honest restriction: J7 is a criterion for
  constraint-type targets (finite-template CSPs, their complements, and fixed pp-interpretations of them).
  Matching stays outside: it is blocked under J7 unless a separate clause is added, and every candidate clause
  found so far (J7a trivial witness, J7c reductions) brings back the barrier.
- All-ones: a check with no witness (nothing to combine). Under the CSP reading it is the trivially valid
  template (all ops are polymorphisms), so it passes if encoded as a template instance. As the raw predicate on
  words it needs the FiniteScan clause (05db96a), which is form-based but harmless for it.

## J7 core: bottom line
- What is now a theorem-level chain (provable, no banned shape): SAT's environment has only projections (B1) ⇒
  rounds generate nothing new (B2), while 2-SAT/Horn/XOR rounds do (B3). The precise line is idempotent
  non-projection (NAE fix) = EnvSupplies.
- What stays definitional (encoding gap, exactly two clauses):
  (1) a step-2 fit IS a RoundMap on the solution space (classification; as a theorem about all algorithms it
      would be SAT∉P);
  (2) "closure = S" (solution space) IS "same SecondCompressionTask (xa, kb)" (time window).
  (1) is the projection classification describes. (2) is the auxiliary-variable / time shape match with no
  Lean bridge yet.
- Class: CSP-type targets (plus complements and fixed pp-interpretations): reachability ✓, 2-SAT/Horn/XOR ✓,
  all-ones ✓ (trivial template), NAE blocked ✓ (idempotent version). Matching is outside the class; covering it
  is still open.
