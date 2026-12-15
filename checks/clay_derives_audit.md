# Audit：: ClayDerives / descent / endpoints — code-level audit

Audited files (unchanged during audit):
- `checks/clay_ancestry.lean` (commit 176d4d0) — the file that proves the endpoints. Line ranges:
  - family_or_drop (+ helpers filter_shifts_le L15–20, unshiftDeriv L22–31): L36–167
  - ClayReading L173–181, lastReading L185–186, clayReading_le L189–192, no_lastReading L196–198,
    clayReading_exists L201–204, clayReading_start_compressed L208–211, tCellCompleted L214,
    tCellCompleted_false L216
  - ClayDerives L219–236
  - HasTCellExs L264–268, HasTCellAll L271–276
  - app_embSubsts … matrix_on_line L284–342; AncEq L344–351, AncNe L353–360, StopEq L362–364, StopNe L366–368
  - ancEq_moves L373–410, ancNe_moves L413–452, not_drop_family L455–469
  - descent_eq L472–480, descent_ne L483–491, clay_ne_end L493–496, clay_eq_end L498–501, clay_core L503–504
- `checks/clay_derives_v2.lean` — same definitions L13–77 (byte-identical ClayReading…ClayDerives);
  its own endpoints L106–136 still carry `sorry` (superseded).

## 2. Fresh rebuild and greps
`lake env lean` on a copy of clay_ancestry.lean with extra `#print axioms` lines, 2026-12-02 21:44 Asia/Shanghai:
```
'PCNPStep2.descent_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PCNPStep2.descent_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'PCNPStep2.clay_eq_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'PCNPStep2.clay_ne_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'PCNPStep2.clay_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'PCNPStep2.clayDerives_verum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PCNPStep2.tCellCompleted_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'PCNPStep2.no_lastReading' depends on axioms: [propext, Classical.choice, Quot.sound]
'PCNPStep2.clayReading_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```
grep `sorry|axiom|admit|native_decide|implemented_by` in clay_ancestry.lean: only hits are the word
`axioms` in comments, `p.axioms` (field of Theory.Proof) and `#print axioms` lines. No sorry/admit/axiom
declaration/native_decide/implemented_by. In clay_derives_v2.lean: two `sorry` at L116/L131 (old endpoints).

## 3. Audit point A — the completion clause IS definitionally empty
`tCellCompleted_false : ¬ tCellCompleted := fun ⟨x, k, h⟩ => no_lastReading x k h`, and
`no_lastReading` is `rintro ⟨i, w, h, hlast⟩; exact hlast _ (ClayReading.compress h (clayReading_le h))`.
- `lastReading` asks for a round i with no round i+1. `ClayReading` has a successor constructor `compress`
  whose only side condition is `w ≤ polyBound x k`, and `clayReading_le` shows every round satisfies it
  (`Nat.size w ≤ w`, plus induction on the inductive). So every round has a successor by construction;
  "a last element of something defined to have none". The falsity uses only the shape of the inductive plus
  `Nat.size_le`/`Nat.lt_two_pow_self`.
- It does NOT go through `m3_reading_compressed` / `m3_no_last_delivery` / `step_t_not_written_out`.
  `clayReading_start_compressed` uses `step_t_not_written_out` but nothing downstream uses it.
- It does not depend on U: replacing `polyBound x k` by any number gives the same proof.
- `tCellCompleted` is a closed Prop: it takes nothing from the step (no τ, a, b, ρ, no instance x).
  So the two clauses of ClayDerives are literally `StepOf (exs d) p.derivation → False` and
  `StepOf (all s) p.derivation → False`.
Verdict A: definitional emptiness. ClayDerives φ is exactly "a cut-free 𝗣𝗔 proof of φ with no exs step whose
∃-body has the literal shape `(emb polyBoundGraph ⇜ ![#0,a,b]) ⋏ ρ` and no all step on `∼(that)`". The 1-bit /
compression loop is decorative: it only names the reason the step is banned; the ban itself is unconditional.

## 4. Audit point B — family_or_drop / descent
Rule cases in family_or_drop (induction on `IsCutFree`; the `cut` rule has no IsCutFree constructor, which is
legitimate because ClayDerives requires a cut-free proof):
- identity / verum: members of the family are quantifier-headed (`hq`), so not `rel/nrel/⊤`; filter leaves
  the leaf sequent unchanged. Honest.
- or / and: members are not `⋎/⋏` (`hq`); filtered premise is weakened back up to `Γ.filter + ⦃φ,ψ⦄` and the
  rule reapplied. Honest.
- all / exs, principal a member: if it is the stop level the step is returned (`StepOf.refl`); otherwise the
  premise's new formula is a member (`hexs`/`hall`, proved by `app_embSubsts` — real substitution algebra)
  and is dropped, giving `Γ.filter` directly (all case uses `unshiftDeriv`, which uses a cut; allowed, since
  the drop branch only has to give *some* derivation for inconsistency).
- all / exs, principal not a member: the premise formula (e.g. ψ/[t]) may or may not be a member; the proof
  never needs to know — it weakens the filtered derivation by `filter_le` to put ψ/[t] back and reapplies the
  rule. So the "non-member becomes member after substitution" case is handled, not dismissed. Only forward
  closure under shift is used (`filter_shifts_le`).
- contraction: member → both copies dropped; non-member → contraction reapplied. Honest.
- weakening: filtered premise ≤ filtered conclusion. Honest.
- 𝗣𝗔 axioms are not leaves: they sit in the end-sequent as `∼ax`. They are kept unless literally equal to a
  family member; `not_drop_family` only needs `filter ≤ ∼axioms`, true either way. Induction axioms that
  contain the clock pattern are fine for the proof.
- No vacuous branch: StopA := False (= end) / StopE := False (≠ end) branches close by `hF.elim` because
  `hall`/`hexs` never produce them; the other branches are real.
Ancestry vs shape:
- In descent, membership is by syntactic equality with `Rew.embSubsts w ▹ Bᵢ` (levels of ±σ_SAT). A
  multiset LK sequent cannot tell two equal formulas apart, so the step found is "an exs/all step whose
  principal formula literally equals a level-3 instance of ±σ_SAT's line". It may originate from an identical
  formula elsewhere (e.g. an axiom subformula); the theorem does not claim true occurrence tracking.
- In ClayDerives itself the t-cell test is by SHAPE anywhere in the tree (any `(emb pbg ⇜ ![#0,a,b]) ⋏ ρ`,
  any a, b, ρ), not by ancestry. Combined with A, ClayDerives bans every such step, including steps on
  induction-axiom subformulas unrelated to σ_SAT.
No back door in the descent proof itself; it is a correct cut-free LK fact under `hCon`.

## 5. Verdict
Literally, `clay_core hCon : ¬ ClayDerives σ_SAT ∧ ¬ ClayDerives (∼σ_SAT)` says: assuming 𝗣𝗔 consistent, no
cut-free 𝗣𝗔 proof of σ_SAT avoids an ∃-introduction on a clock-shaped formula, and none of ∼σ_SAT avoids
a ∀-introduction on its negation; and ClayDerives forbids those steps outright. The descent half is a real
(if standard) structural fact about cut-free proofs. The 1-bit/compression loop carries no weight: the
completion clause is False by the shape of `ClayReading`, independent of U, of SAT, of acceptsWithin and of
the step. The same argument proves `¬ ClayDerives θ` for ANY sentence with the prefix ∃e∃k∀x∃t(U ⋏ ρ) or
its negation, for any ρ — e.g. ρ := ⊤ — including sentences that are true and, by standard Σ₁-completeness
(not formalized here), 𝗣𝗔-provable. So the endpoints do not distinguish P = NP from anything. Relation to
the old endpoints: `ClayDerives φ → 𝗣𝗔 ⊢ φ` only, so ¬(𝗣𝗔 ⊢ φ) → ¬ClayDerives φ; nothing here gives
¬(𝗣𝗔 ⊢ ±σ_SAT).

What a non-empty completion clause carrying 命题 I would need (not implemented):
- It must take the step's data as input (the witness term τ at ∃t, the instance terms a = x, b = k, or the
  eigenvariable at ∀t), not be a closed Prop.
- It must be satisfiable for some clock steps — e.g. a closed instance (x, k numerals, finite U) should be
  completable, so ClayDerives can still derive true clock facts like ∃t U(t,0,0).
- It must fail only where 命题 F/I bite: the t cell under a ∀x with fixed k (instances unbounded, no T covers
  every n — m3_no_last_delivery), so the falsity comes from the clock's unboundedness in x, not from an
  inductive with no last element.
- Hard point to settle with first: in 𝗣𝗔 the = end can supply τ as a term in the eigenvariable x
  (e.g. the polyBound term itself), a finite syntactic object. A clause that rejects it must say, as a Clay
  rule, why a term in x is not a completed value; that is a substantive claim, not bookkeeping.
## Appendix: verbatim source of checks/clay_ancestry.lean (commit 176d4d0)
```lean
/- draft (not in build): descent by ancestry, not shape.
   Copies the definitions (ClayDerives unchanged) and HasTCellExs/HasTCellAll.
   family_or_drop generalises principal_or_drop (DeliveryProof.lean) from one closed formula to the
   ancestral line of the end-formula (bookkeeping on Foundation's LK trees, not a Clay notion). -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section Gen
variable {L : Language.{u}} [DecidableEq (Proposition L)]

/-- bookkeeping (not a Clay notion): dropping a shift-closed family from a shifted sequent. -/
lemma filter_shifts_le (M : Proposition L → Prop) [DecidablePred M]
    (hshift : ∀ θ, M θ → M (Rewriting.shift θ)) (Γ : LK.Sequent L) :
    (Γ⁺).filter (fun φ => ¬ M φ) ≤ (Γ.filter (fun φ => ¬ M φ))⁺ := by
  simp only [Rewriting.shifts, Multiset.filter_map]
  exact Multiset.map_le_map (Multiset.monotone_filter_right _ (fun x hx hM => hx (hshift x hM)))

/-- from ⊢ Δ⁺ get ⊢ Δ (all-introduce ∀⊥, then cut against ∃⊤). Bookkeeping. -/
def unshiftDeriv {Δ : LK.Sequent L} (e : ⊢ᴸᴷ¹ Δ⁺) : ⊢ᴸᴷ¹ Δ := by
  have e1 : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free (⊥ : Semiproposition L 1)⦄ := LK.Derivation.weakening e
  have e2 : ⊢ᴸᴷ¹ Δ + ⦃∀¹ (⊥ : Semiproposition L 1)⦄ := LK.Derivation.all e1
  have v : ⊢ᴸᴷ¹ (0 : LK.Sequent L) + ⦃((⊤ : Semiproposition L 1))/[(&0 : SyntacticTerm L)]⦄ :=
    LK.Derivation.cast LK.Derivation.verum (by simp)
  have e3 : ⊢ᴸᴷ¹ (0 : LK.Sequent L) + ⦃∼(∀¹ (⊥ : Semiproposition L 1))⦄ :=
    LK.Derivation.cast (LK.Derivation.exs v) (by simp)
  exact LK.Derivation.cast (LK.Derivation.cut e2 e3) (by simp)

/-- Ancestry form of principal_or_drop (bookkeeping on Foundation's LK trees, not a Clay notion).
  `M` is the set of ancestral instances of one end-formula: it is closed under the moves an LK rule makes on
  an occurrence (side copy under shift; exs instance ψ/[t]; all eigen-instance free ψ), until a stop level.
  In a cut-free derivation, either some exs/all step introduces a stop-level ancestor, or every ancestor can be
  dropped from the conclusion. -/
theorem family_or_drop (M : Proposition L → Prop) [DecidablePred M]
    (StopE StopA : Semiproposition L 1 → Prop)
    (hq : ∀ θ, M θ → (∃ ψ : Semiproposition L 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition L 1, θ = ∀¹ ψ))
    (hshift : ∀ θ, M θ → M (Rewriting.shift θ))
    (hexs : ∀ ψ : Semiproposition L 1, M (∃¹ ψ) → StopE ψ ∨ ∀ t : SyntacticTerm L, M (ψ/[t]))
    (hall : ∀ ψ : Semiproposition L 1, M (∀¹ ψ) → StopA ψ ∨ M (Rewriting.free ψ))
    {Γ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ) (hd : LK.Derivation.IsCutFree d) :
    (∃ (Δ : LK.Sequent L) (ψ : Semiproposition L 1) (t : SyntacticTerm L)
        (s : ⊢ᴸᴷ¹ Δ + ⦃ψ/[t]⦄), StopE ψ ∧ StepOf (LK.Derivation.exs s) d) ∨
    (∃ (Δ : LK.Sequent L) (ψ : Semiproposition L 1)
        (s : ⊢ᴸᴷ¹ Δ⁺ + ⦃Rewriting.free ψ⦄), StopA ψ ∧ StepOf (LK.Derivation.all s) d) ∨
    Nonempty (⊢ᴸᴷ¹ Γ.filter (fun φ => ¬ M φ)) := by
  have hne_rel : ∀ {k} (r : L.Rel k) v, ¬ M (Semiformula.rel r v : Proposition L) := by
    intro k r v h; rcases hq _ h with ⟨ψ, h'⟩ | ⟨ψ, h'⟩ <;> simp at h'
  have hne_nrel : ∀ {k} (r : L.Rel k) v, ¬ M (Semiformula.nrel r v : Proposition L) := by
    intro k r v h; rcases hq _ h with ⟨ψ, h'⟩ | ⟨ψ, h'⟩ <;> simp at h'
  have hne_top : ¬ M (⊤ : Proposition L) := by
    intro h; rcases hq _ h with ⟨ψ, h'⟩ | ⟨ψ, h'⟩ <;> simp at h'
  have hne_or : ∀ φ ψ : Proposition L, ¬ M (φ ⋎ ψ) := by
    intro φ ψ h; rcases hq _ h with ⟨χ, h'⟩ | ⟨χ, h'⟩ <;> simp at h'
  have hne_and : ∀ φ ψ : Proposition L, ¬ M (φ ⋏ ψ) := by
    intro φ ψ h; rcases hq _ h with ⟨χ, h'⟩ | ⟨χ, h'⟩ <;> simp at h'
  induction hd with
  | identity r v =>
    right; right
    refine ⟨(LK.Derivation.identity r v).cast (Multiset.filter_eq_self.mpr ?_).symm⟩
    intro a ha
    rw [seq_two, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hne_rel r v
    · exact hne_nrel r v
  | verum =>
    right; right
    refine ⟨LK.Derivation.verum.cast (Multiset.filter_eq_self.mpr ?_).symm⟩
    intro a ha
    rw [seq_one, Multiset.mem_singleton] at ha
    exact ha ▸ hne_top
  | @or Γ φ ψ d _ ih =>
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.or d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.or d hs⟩)
    · right; right
      have hle : (Γ + ⦃φ, ψ⦄).filter (fun φ => ¬ M φ) ≤ Γ.filter (fun φ => ¬ M φ) + ⦃φ, ψ⦄ := by
        rw [Multiset.filter_add]; exact add_le_add le_rfl (Multiset.filter_le _ _)
      obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
      refine ⟨(LK.Derivation.or e').cast ?_⟩
      simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hne_or φ ψ]
  | @and Γ φ ψ dφ dψ _ _ ihφ ihψ =>
    rcases ihφ with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨eφ⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.andL dφ dψ hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.andL dφ dψ hs⟩)
    rcases ihψ with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨eψ⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.andR dφ dψ hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.andR dφ dψ hs⟩)
    right; right
    have hle : ∀ χ, (Γ + ⦃χ⦄).filter (fun φ => ¬ M φ) ≤ Γ.filter (fun φ => ¬ M φ) + ⦃χ⦄ := by
      intro χ; rw [Multiset.filter_add]; exact add_le_add le_rfl (Multiset.filter_le _ _)
    obtain ⟨eφ'⟩ := nonempty_derivation_of_le (hle φ) eφ
    obtain ⟨eψ'⟩ := nonempty_derivation_of_le (hle ψ) eψ
    refine ⟨(LK.Derivation.and eφ' eψ').cast ?_⟩
    simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hne_and φ ψ]
  | @all Γ φ d _ ih =>
    by_cases hM : M (∀¹ φ)
    · rcases hall φ hM with hS | hM'
      · exact Or.inr (Or.inl ⟨Γ, φ, d, hS, StepOf.refl⟩)
      rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
      · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.all d hs⟩
      · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.all d hs⟩)
      · right; right
        have hle : (Γ⁺ + ⦃Rewriting.free φ⦄).filter (fun φ => ¬ M φ) ≤
            (Γ.filter (fun φ => ¬ M φ))⁺ := by
          rw [Multiset.filter_add]
          have h0 : (⦃Rewriting.free φ⦄ : LK.Sequent L).filter (fun φ => ¬ M φ) = 0 := by
            simp [seq_one, Multiset.filter_singleton, hM']
          rw [h0]; simpa using filter_shifts_le M hshift Γ
        obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
        refine ⟨(unshiftDeriv e').cast ?_⟩
        simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hM]
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.all d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.all d hs⟩)
    · right; right
      have hle : (Γ⁺ + ⦃Rewriting.free φ⦄).filter (fun φ => ¬ M φ) ≤
          (Γ.filter (fun φ => ¬ M φ))⁺ + ⦃Rewriting.free φ⦄ := by
        rw [Multiset.filter_add]
        exact add_le_add (filter_shifts_le M hshift Γ) (Multiset.filter_le _ _)
      obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
      refine ⟨(LK.Derivation.all e').cast ?_⟩
      simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hM]
  | @exs Γ φ t d _ ih =>
    by_cases hM : M (∃¹ φ)
    · rcases hexs φ hM with hS | hM'
      · exact Or.inl ⟨Γ, φ, t, d, hS, StepOf.refl⟩
      rcases ih with ⟨Δ, χ, t', s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
      · exact Or.inl ⟨Δ, χ, t', s, h, StepOf.exs d hs⟩
      · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.exs d hs⟩)
      · right; right
        obtain ⟨e⟩ := e
        refine ⟨e.cast ?_⟩
        simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hM, hM' t]
    rcases ih with ⟨Δ, χ, t', s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t', s, h, StepOf.exs d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.exs d hs⟩)
    · right; right
      have hle : (Γ + ⦃φ/[t]⦄).filter (fun φ => ¬ M φ) ≤ Γ.filter (fun φ => ¬ M φ) + ⦃φ/[t]⦄ := by
        rw [Multiset.filter_add]; exact add_le_add le_rfl (Multiset.filter_le _ _)
      obtain ⟨e'⟩ := nonempty_derivation_of_le hle e
      refine ⟨(LK.Derivation.exs e').cast ?_⟩
      simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hM]
  | @contraction Γ φ d _ ih =>
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.contraction d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.contraction d hs⟩)
    · right; right
      by_cases hφ : M φ
      · obtain ⟨e⟩ := e
        refine ⟨e.cast ?_⟩
        simp [Multiset.filter_add, seq_one, seq_two, Multiset.filter_singleton, Multiset.filter_cons, hφ]
      · obtain ⟨e⟩ := e
        refine ⟨(LK.Derivation.contraction (Γ := Γ.filter (fun φ => ¬ M φ)) (φ := φ) (e.cast ?_)).cast ?_⟩
        · simp [Multiset.filter_add, seq_one, seq_two, Multiset.filter_cons, Multiset.filter_singleton, hφ]
        · simp [Multiset.filter_add, seq_one, Multiset.filter_singleton, hφ]
  | @weakening Γ φ d _ ih =>
    rcases ih with ⟨Δ, χ, t, s, h, hs⟩ | ⟨Δ, χ, s, h, hs⟩ | ⟨e⟩
    · exact Or.inl ⟨Δ, χ, t, s, h, StepOf.weakening d hs⟩
    · exact Or.inr (Or.inl ⟨Δ, χ, s, h, StepOf.weakening d hs⟩)
    · right; right
      refine nonempty_derivation_of_le ?_ e
      rw [Multiset.filter_add]
      exact le_add_right le_rfl

end Gen
/-! ### The Clay reading of one t cell (instance x, fixed k), generated by the rules. -/

/-- `ClayReading x k i w`: round `i` of reading the t cell of instance `x` under fixed `k` is required, and reads
    amount `w`.  Generated only by Clay 1.1 / 1.2 and the clock 1.3 (paper L851, 命题 I: R₁ ⇒ 𝓡(R₁) ⇒ R₁;
    命题 F L51: C(Wᵢ) ≤ U, Wᵢ₊₁ = |C(Wᵢ)|). -/
inductive ClayReading (x k : ℕ) : ℕ → ℕ → Prop
  /-- 1.3 + formula_step_t_is_target / m3_no_forced_exceed: the cell's t is U = |x|^k + k, which must be read;
      1.1: it is read 1 bit at a time (R₁, L851 “由 1.1，1 bit 要逐步读，即 R₁”). -/
  | start : ClayReading x k 0 (polyBound x k)
  /-- 1.2 + clock (L851 “公式又要求把这套读取本身的时间压到不超过 U，即 𝓡(R₁)。由 1.2，执行仍是一次计算，
      过程不省去。由 1.1，执行仍是一步一格，故还得 1 bit 1 bit 地读，又是 R₁”; 命题 F L51 C(Wᵢ) ≤ U,
      Wᵢ₊₁ = |C(Wᵢ)|): a round whose amount stays within U makes its own reading time a new computation,
      read again 1 bit at a time; its amount is the bit length of the previous one. -/
  | compress {i w : ℕ} : ClayReading x k i w → w ≤ polyBound x k → ClayReading x k (i + 1) (Nat.size w)

/-- “算完” of the t cell (paper 8.2 “交出最后的 T_M” / 8.3 “最后判定”): some required round is a last
    1-bit reading, i.e. it is required and no further round is required after it. -/
def lastReading (x k : ℕ) : Prop :=
  ∃ i w, ClayReading x k i w ∧ ∀ w', ¬ ClayReading x k (i + 1) w'

/-- every required round stays within U (命题 F: C(Wᵢ) ≤ U). -/
theorem clayReading_le {x k i w : ℕ} (h : ClayReading x k i w) : w ≤ polyBound x k := by
  induction h with
  | start => exact le_rfl
  | compress _ hw _ => exact le_trans (Nat.size_le.mpr (Nat.lt_two_pow_self)) hw

/-- 命题 I / 命题 F (L51 “计算环节没有最后一次”): no required round is a last reading. Proof uses the
    compression rule (the loop) and C(Wᵢ) ≤ U, not a closed ℕ equation. -/
theorem no_lastReading (x k : ℕ) : ¬ lastReading x k := by
  rintro ⟨i, w, h, hlast⟩
  exact hlast _ (ClayReading.compress h (clayReading_le h))

/-- the reading is really under way (not empty): round 0 and every later round exist. -/
theorem clayReading_exists (x k : ℕ) : ∀ i, ∃ w, ClayReading x k i w := by
  intro i; induction i with
  | zero => exact ⟨_, .start⟩
  | succ i ih => obtain ⟨w, h⟩ := ih; exact ⟨_, .compress h (clayReading_le h)⟩

/-- reuse of m3_reading_compressed: at round 0 the amount is U, and at every amount j short of U the
    remaining reading is nonzero and again within the same U. -/
theorem clayReading_start_compressed (k e x : ℕ) :
    ClayReading x k 0 (polyBound x k) ∧
    (∀ j, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k) :=
  ⟨.start, fun j hj => ⟨((step_t_not_written_out k e).2.1 x j hj).1, ((step_t_not_written_out k e).2.1 x j hj).2.1⟩⟩

/-- “t 那一格算完”: some instance's t cell has a last reading. -/
def tCellCompleted : Prop := ∃ x k : ℕ, lastReading x k

theorem tCellCompleted_false : ¬ tCellCompleted := fun ⟨x, k, h⟩ => no_lastReading x k h

/-- Clay-rule derivability. -/
def ClayDerives (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ,
    -- math base rules: a derivation from 𝗣𝗔's axioms (p.axioms ⊆ 𝗣𝗔); cut-free (Hauptsatz normal form, L817–819)
    LK.Derivation.IsCutFree p.derivation ∧
    -- Clay 1.3 + 1.1/1.2 (paper 8.2 L821–823 “交出最后的 T_M”; 命题 I L51/L851): an exs step filling a t cell
    -- (∃t (U(t,a,b) ⋏ ρ)) is completed only with the cell computed to completion
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation → tCellCompleted) ∧
    -- Clay 1.3 + 1.1/1.2 (paper 8.3 L825–827 “最后判定”; 命题 I): an all step judging a t cell
    -- (∀t ∼(U(t,a,b) ⋏ ρ)) is completed only with the cell computed to completion
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation → tCellCompleted)

/-! ### Sanity checks -/

/-- tag for the one-step ⊤ derivation -/
def isVerumStep {Γ : LK.Sequent ℒₒᵣ} : ⊢ᴸᴷ¹ Γ → Bool
  | .verum => true
  | _ => false

theorem isVerumStep_of_stepOf {Θ Γ : LK.Sequent ℒₒᵣ} {s : ⊢ᴸᴷ¹ Θ} {D : ⊢ᴸᴷ¹ Γ}
    (h : StepOf s D) (hD : isVerumStep D = true) : isVerumStep s = true := by
  induction h with
  | refl => exact hD
  | _ => simp [isVerumStep] at hD

/-- the derivation of ⊤ from no axioms -/
def verumProof : 𝗣𝗔.Proof ⊤ := ⟨0, by simp, (LK.Derivation.verum : ⊢ᴸᴷ¹ ⦃(⊤ : Proposition ℒₒᵣ)⦄)⟩

/-- (a) not empty: ⊤ is Clay-derivable (no axioms, the one-step verum derivation, no t cell). -/
theorem clayDerives_verum : ClayDerives ⊤ := by
  refine ⟨verumProof, LK.Derivation.IsCutFree.verum, ?_, ?_⟩
  · intro Γ a b ρ τ d h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this
  · intro Γ a b ρ s h
    have := isVerumStep_of_stepOf h rfl
    simp [isVerumStep] at this

/-- t-cell exs step (body starts with the clock U, Clay 1.3), as in ClayDerives. -/
def HasTCellExs {Θ : LK.Sequent ℒₒᵣ} (D : ⊢ᴸᴷ¹ Θ) : Prop :=
  ∃ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ)
    (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
          ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
    StepOf (LK.Derivation.exs d) D

/-- t-cell all step (body ∼(U ⋏ ρ)), as in ClayDerives. -/
def HasTCellAll {Θ : LK.Sequent ℒₒᵣ} (D : ⊢ᴸᴷ¹ Θ) : Prop :=
  ∃ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
    (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
          Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
    StepOf (LK.Derivation.all s) D


/-! ### Ancestral line of the end-formula ±σ_SAT (bookkeeping on LK occurrences, not a Clay notion).
  Level i = the occurrence after i quantifier rules on the same formula, with the terms the rules put in
  (`Rew.embSubsts w` fills the i outer bound variables). The family is generated from the end-formula by the
  rule moves only (exs instance, all eigen-instance, side copy under shift); it is not a shape test on
  arbitrary formulas. Level 3 is the t quantifier (∃t / ∀t), the stop. -/

lemma app_embSubsts {n m k : ℕ} (ω : Rew ℒₒᵣ ℕ n ℕ m) (w : Fin k → SyntacticSemiterm ℒₒᵣ n)
    (B : ArithmeticSemisentence k) :
    (ω ▹ ((Rew.embSubsts w ▹ B : Semiproposition ℒₒᵣ n)) : Semiproposition ℒₒᵣ m) =
      (Rew.embSubsts (ω ∘ w) ▹ B : Semiproposition ℒₒᵣ m) := by
  rw [← TransitiveRewriting.comp_app]
  have h : ω.comp (Rew.embSubsts w) = Rew.embSubsts (ω ∘ w) := by
    ext x
    · simp [Rew.comp_app]
    · exact x.elim
  rw [h]

lemma embSubsts_exs {n k : ℕ} (w : Fin k → SyntacticSemiterm ℒₒᵣ n) (C : ArithmeticSemisentence (k + 1)) :
    (Rew.embSubsts w ▹ (∃¹ C : ArithmeticSemisentence k) : Semiproposition ℒₒᵣ n) =
      ∃¹ (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ C : Semiproposition ℒₒᵣ (n + 1)) := by
  rw [Rewriting.app_exs, Rew.q_embSubsts]

lemma embSubsts_all {n k : ℕ} (w : Fin k → SyntacticSemiterm ℒₒᵣ n) (C : ArithmeticSemisentence (k + 1)) :
    (Rew.embSubsts w ▹ (∀¹ C : ArithmeticSemisentence k) : Semiproposition ℒₒᵣ n) =
      ∀¹ (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ C : Semiproposition ℒₒᵣ (n + 1)) := by
  rw [Rewriting.app_all, Rew.q_embSubsts]

lemma embSubsts_neg_exs {n k : ℕ} (w : Fin k → SyntacticSemiterm ℒₒᵣ n) (C : ArithmeticSemisentence (k + 1)) :
    (Rew.embSubsts w ▹ (∼(∃¹ C) : ArithmeticSemisentence k) : Semiproposition ℒₒᵣ n) =
      ∀¹ (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ (∼C) : Semiproposition ℒₒᵣ (n + 1)) := by
  rw [show (∼(∃¹ C) : ArithmeticSemisentence k) = ∀¹ (∼C) by simp, embSubsts_all]

lemma embSubsts_neg_all {n k : ℕ} (w : Fin k → SyntacticSemiterm ℒₒᵣ n) (C : ArithmeticSemisentence (k + 1)) :
    (Rew.embSubsts w ▹ (∼(∀¹ C) : ArithmeticSemisentence k) : Semiproposition ℒₒᵣ n) =
      ∃¹ (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ (∼C) : Semiproposition ℒₒᵣ (n + 1)) := by
  rw [show (∼(∀¹ C) : ArithmeticSemisentence k) = ∃¹ (∼C) by simp, embSubsts_exs]

/-- the t-quantifier body on the ancestral line starts with the clock U (Clay 1.3). -/
lemma matrix_on_line (w : Fin 3 → SyntacticTerm ℒₒᵣ) :
    ∃ (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1),
      (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹ σ_SAT_matrix : Semiproposition ℒₒᵣ 1) =
        ((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ := by
  refine ⟨Rew.bShift (w 0), Rew.bShift (w 1),
    (Rew.embSubsts (#0 :> Rew.bShift ∘ w) ▹
      (((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1]) : ArithmeticSemisentence 4)) :
        Semiproposition ℒₒᵣ 1), ?_⟩
  unfold σ_SAT_matrix
  rw [LogicalConnective.HomClass.map_and]
  congr 1
  rw [← TransitiveRewriting.comp_app]
  change _ = Rewriting.app (Rew.subst ![#0, Rew.bShift (w 0), Rew.bShift (w 1)])
    (Rewriting.app (Rew.emb (ξ := ℕ)) polyBoundGraph)
  rw [← TransitiveRewriting.comp_app]
  have hω : (Rew.embSubsts (#0 :> Rew.bShift ∘ w)).comp (Rew.subst ![#0, #1, #2]) =
      (Rew.subst ![#0, Rew.bShift (w 0), Rew.bShift (w 1)]).comp (Rew.emb (ξ := ℕ)) := by
    ext x
    · cases x using Fin.cases with
      | zero => simp [Rew.comp_app]
      | succ x => cases x using Fin.cases with
        | zero => simp [Rew.comp_app]
        | succ x => cases x using Fin.cases with
          | zero => simp [Rew.comp_app]
          | succ x => exact x.elim0
    · exact x.elim
  rw [hω]

def AncEq (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 3 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∃¹ σ_SAT_matrix : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))

def AncNe (φ : Proposition ℒₒᵣ) : Prop :=
  (∃ w : Fin 0 → SyntacticTerm ℒₒᵣ, φ = (Rew.embSubsts w ▹ (∼σ_SAT : ArithmeticSemisentence 0) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 1 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∃¹ ∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 1) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 2 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∀¹ ∃¹ σ_SAT_matrix) : ArithmeticSemisentence 2) : Proposition ℒₒᵣ)) ∨
  (∃ w : Fin 3 → SyntacticTerm ℒₒᵣ,
    φ = (Rew.embSubsts w ▹ (∼(∃¹ σ_SAT_matrix) : ArithmeticSemisentence 3) : Proposition ℒₒᵣ))

def StopEq (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1),
    ψ = ((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ

def StopNe (ψ : Semiproposition ℒₒᵣ 1) : Prop :=
  ∃ (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1),
    ψ = ∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ)

lemma σ_SAT_unfold : (σ_SAT : ArithmeticSemisentence 0) = ∃¹ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1) := rfl

/-- Ancestry, = end: along the line of σ_SAT every rule move stays on the line until the ∃t stop. -/
theorem ancEq_moves :
    (∀ θ, AncEq θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncEq θ → AncEq (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEq (∃¹ ψ) → StopEq ψ ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncEq (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncEq (∀¹ ψ) → False ∨ AncEq (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · left; rw [σ_SAT_unfold, embSubsts_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_all]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_exs]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, app_embSubsts Rew.shift w _⟩))
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_exs] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inl ⟨_, app_embSubsts (Rew.subst ![t]) _ _⟩)
    · rw [embSubsts_exs] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts (Rew.subst ![t]) _ _⟩))
    · rw [embSubsts_all] at h; simp at h
    · rw [embSubsts_exs] at h
      injection h with h0 h'
      left; subst h'
      exact matrix_on_line w
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_exs] at h; simp at h
    · rw [embSubsts_exs] at h; simp at h
    · rw [embSubsts_all] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inr (Or.inr ⟨_, app_embSubsts Rew.free _ _⟩))
    · rw [embSubsts_exs] at h; simp at h

/-- Ancestry, ≠ end: along the line of ∼σ_SAT every rule move stays on the line until the ∀t stop. -/
theorem ancNe_moves :
    (∀ θ, AncNe θ → (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∃¹ ψ) ∨ (∃ ψ : Semiproposition ℒₒᵣ 1, θ = ∀¹ ψ)) ∧
    (∀ θ, AncNe θ → AncNe (Rewriting.shift θ)) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNe (∃¹ ψ) → False ∨ ∀ t : SyntacticTerm ℒₒᵣ, AncNe (ψ/[t])) ∧
    (∀ ψ : Semiproposition ℒₒᵣ 1, AncNe (∀¹ ψ) → StopNe ψ ∨ AncNe (Rewriting.free ψ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · right; rw [σ_SAT_unfold, embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
    · left; rw [embSubsts_neg_all]; exact ⟨_, rfl⟩
    · right; rw [embSubsts_neg_exs]; exact ⟨_, rfl⟩
  · rintro θ (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact Or.inl ⟨_, app_embSubsts Rew.shift w _⟩
    · exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.shift w _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, app_embSubsts Rew.shift w _⟩))
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_exs] at h; simp at h
    · rw [embSubsts_neg_all] at h
      injection h with h0 h'
      right; intro t; subst h'
      exact Or.inr (Or.inr (Or.inr ⟨_, app_embSubsts (Rew.subst ![t]) _ _⟩))
    · rw [embSubsts_neg_exs] at h; simp at h
  · rintro ψ (⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · rw [σ_SAT_unfold, embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inl ⟨_, app_embSubsts Rew.free _ _⟩)
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      right; subst h'
      exact Or.inr (Or.inr (Or.inl ⟨_, app_embSubsts Rew.free _ _⟩))
    · rw [embSubsts_neg_all] at h; simp at h
    · rw [embSubsts_neg_exs] at h
      injection h with h0 h'
      left; subst h'
      obtain ⟨a, b, ρ, hm⟩ := matrix_on_line w
      refine ⟨a, b, ρ, ?_⟩
      rw [← hm]; simp

/-- the old "not dropped" fact, now for the whole ancestral family of the end-formula. -/
lemma not_drop_family (hCon : Entailment.Consistent 𝗣𝗔) {σ : ArithmeticSentence} (p : 𝗣𝗔.Proof σ)
    (M : Proposition ℒₒᵣ → Prop) [DecidablePred M] (hσ : M (Rewriting.emb σ))
    (e : ⊢ᴸᴷ¹ ((⦃σ⦄ + ∼p.axioms).map Rewriting.emb).filter (fun φ => ¬ M φ)) : False := by
  have hle : ((⦃σ⦄ + ∼p.axioms).map Rewriting.emb).filter (fun φ => ¬ M φ) ≤
      ∼LK.Sequent.embed p.axioms := by
    rw [Multiset.map_add, Multiset.filter_add]
    have h0 : (((⦃σ⦄ : Multiset ArithmeticSentence).map Rewriting.emb : LK.Sequent ℒₒᵣ)).filter
        (fun φ => ¬ M φ) = 0 := by
      rw [Multiset.filter_eq_nil]; intro x hx; simp [seq_one] at hx; subst hx; simpa using hσ
    rw [h0, zero_add, LK.Sequent.embed, Multiset.map_tilde_comm]
    exact Multiset.filter_le _ _
  obtain ⟨e'⟩ := nonempty_derivation_of_le hle ⟨e⟩
  have hinc : Entailment.Inconsistent 𝗣𝗔 :=
    Theory.Proof.inconsistent_iff.mpr ⟨p.axioms, p.axioms_mem, ⟨e'⟩⟩
  exact hCon.not_inc hinc

open Classical in
theorem descent_eq (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT)
    (hp : LK.Derivation.IsCutFree p.derivation) : HasTCellExs p.derivation := by
  obtain ⟨hq, hsh, hex, hal⟩ := ancEq_moves
  rcases family_or_drop AncEq StopEq (fun _ => False) hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, ⟨a, b, ρ, rfl⟩, hs⟩ | ⟨Δ, ψ, s, hF, hs⟩ | ⟨e⟩
  · exact ⟨Δ, a, b, ρ, t, s, hs⟩
  · exact hF.elim
  · exact (not_drop_family hCon p AncEq (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim

open Classical in
theorem descent_ne (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof (∼σ_SAT))
    (hp : LK.Derivation.IsCutFree p.derivation) : HasTCellAll p.derivation := by
  obtain ⟨hq, hsh, hex, hal⟩ := ancNe_moves
  rcases family_or_drop AncNe (fun _ => False) StopNe hq hsh hex hal
      (p.derivation : ⊢ᴸᴷ¹ (⦃∼σ_SAT⦄ + ∼p.axioms).map Rewriting.emb) hp with
    ⟨Δ, ψ, t, s, hF, hs⟩ | ⟨Δ, ψ, s, ⟨a, b, ρ, rfl⟩, hs⟩ | ⟨e⟩
  · exact hF.elim
  · exact ⟨Δ, a, b, ρ, s, hs⟩
  · exact (not_drop_family hCon p AncNe (Or.inl ⟨![], by simp⟩) (Classical.choice e)).elim

theorem clay_ne_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerives (∼σ_SAT) := by
  rintro ⟨p, hp, _, hAll⟩
  obtain ⟨Γ, a, b, ρ, s, hs⟩ := descent_ne hCon p hp
  exact tCellCompleted_false (hAll Γ a b ρ s hs)

theorem clay_eq_end (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerives σ_SAT := by
  rintro ⟨p, hp, hExs, _⟩
  obtain ⟨Γ, a, b, ρ, τ, d, hd⟩ := descent_eq hCon p hp
  exact tCellCompleted_false (hExs Γ a b ρ τ d hd)

theorem clay_core (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerives σ_SAT ∧ ¬ ClayDerives (∼σ_SAT) :=
  ⟨clay_eq_end hCon, clay_ne_end hCon⟩
end PCNPStep2

#print axioms PCNPStep2.family_or_drop
#print axioms PCNPStep2.descent_eq
#print axioms PCNPStep2.descent_ne
#print axioms PCNPStep2.clay_eq_end
#print axioms PCNPStep2.clay_ne_end
#print axioms PCNPStep2.clay_core
#print axioms PCNPStep2.clayDerives_verum
```
