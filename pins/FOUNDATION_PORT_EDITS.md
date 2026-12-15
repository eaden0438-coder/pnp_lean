# Port edits: FormalizedFormalLogic/Foundation `1e94c7e7` → this workspace's pins

This file lists every difference between the vendored Foundation tree at
`pins/Foundation/` and FormalizedFormalLogic/Foundation commit

`1e94c7e77b7a89c9001852a2e0ce1798c0f7cc68`

together with the reason for each edit. Reproduce the textual diff with:

```
diff -ruN -x .lake pins/Foundation-pristine pins/Foundation
```

(or apply `pins/Foundation-1e94c7e7-to-v4.37.0-rc1.patch`). A pristine
extract of the six files that define the protected declarations is kept
at `pins/Foundation-decls-1e94c7e7/`. The upstream `lake-manifest.json`
from `1e94c7e7` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) is
saved at `pins/lake-manifest.Foundation-1e94c7e7.json` and is **not**
present in the working copy, so this workspace stays on Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The vendor is a path `[[require]]` of `pnp_lean` named `Foundation`.
A Lake target `PCNPStep2` (not a default target) imports both Foundation
and the Step-1 correspondence. Default `PCNP` does not import
`PCNPStep2` or Foundation.

Preferred route (bump Foundation to our pins) succeeded. No fallback
to Foundation's v4.36.0 pins was used.

## 0. What was not changed

The following declarations are byte-identical to `1e94c7e7`. Their
types and meanings are unchanged. The files that contain them
(`ZF/Basic.lean`, `Logic/Entailment.lean`, `SetTheory/Universe.lean`,
`Incompleteness/StandardProvability.lean`) were not edited.

```
abbrev ZermeloFraenkelChoice : SetTheory := 𝗭𝗙 ∪ 𝗔𝗖
notation "𝗭𝗙𝗖" => ZermeloFraenkelChoice

class Entailment (S : Type*) (F : outParam Type*) where
  Entails : S → F → Prop
infix:45 " ⊢ " => Entailment.Entails

def Independent (φ : F) : Prop := 𝓢 ⊬ φ ∧ 𝓢 ⊬ ∼φ

instance models_zfc : Universe.{u}↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := inferInstance
instance zfc_consistent : Entailment.Consistent 𝗭𝗙𝗖 := consistent_of_model 𝗭𝗙𝗖 Universe.{0}

lemma models_standardProvability_iff {σ} :
    ℕ↓[ℒₒᵣ] ⊧ T.standardProvability σ ↔ T ⊢ σ :=
  ⟨T.standardProvability.sound_on,
    fun h ↦ models_of_provable inferInstance (T.standardProvability.D1 h)⟩
```

`cmp` of `pins/Foundation-decls-1e94c7e7/{ZF-Basic,Entailment,Universe,StandardProvability}.lean`
against the corresponding files in `pins/Foundation/` is identical.

## 1. Toolchain pin (mechanical)

`pins/Foundation/lean-toolchain`:

```
-leanprover/lean4:v4.36.0
+leanprover/lean4:v4.37.0-rc1
```

Required so Foundation shares this workspace's single Lake toolchain
(`0b77e12952ad39077d80d8bd6b66d601f225c321`).

## 2. `lakefile.toml` Mathlib pin and dropped `doc-gen4`

`pins/Foundation/lakefile.toml`:

- Mathlib `rev`: `v4.36.0` → `v4.37.0-rc1` (this resolves to SHA
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, the same Mathlib already
  used by `pnp_lean`).
- The `doc-gen4` `[[require]]` at `v4.36.0` was dropped. This copy is
  built as a path dependency and does not generate docs; keeping
  `doc-gen4` would have pulled a second toolchain-adjacent package
  for a feature this workspace does not use.

A comment at the top of the vendored lakefile points here.

## 3. Upstream `lake-manifest.json` removed from the working copy

Foundation's own manifest pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It is stored only at
`pins/lake-manifest.Foundation-1e94c7e7.json`. The parent workspace
manifest records Foundation as `"type": "path", "dir": "pins/Foundation"`
and keeps Mathlib at `31ce06ea`.

## 4. `List.toFinset_map` removed (`Vorspiel/List/Basic.lean`)

Mathlib v4.37 already declares

```
theorem List.toFinset_map {α β} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f
```

in `Mathlib.Data.Finset.Image`, with the same statement as Foundation's
local lemma. Keeping the local copy failed with
`List.toFinset_map has already been declared`. The local lemma and its
proof were replaced by a comment pointing at Mathlib. No other lemma
in that file was changed.

## 5. Tightened `IsUTerm.BV.construction` proofs (`Term/Basic.lean`)

On Lean v4.37.0-rc1, the three field proofs

```
bvar_defined / fvar_defined / func_defined := .mk fun v ↦ by simp [blueprint]
```

in `namespace IsUTerm.BV` exceed a 15 GiB box (Lean RSS climbs past
11 GiB and is killed with exit 137). The obligations are the same
`DefinedFunction` iffs; they are now closed with `simp only`,
`rw [Semiformula.eval_substs]`, `listMax_defined.iff`, and explicit
`Tarski.Structure.{Add,One,Zero}` lemmas. Unrestricted `simp` and
`simp only [Semiformula.eval_substs]` (the latter rewrites nested
substitutions through large formulas) are both unsafe here.
`Matrix.fun_eq_vec_two` is not used as a simp lemma: together with
`add_eq_of_lang` / `eq_lang` it loops.

The value fields `bvar`, `fvar`, and `func`, and the type of
`construction`, are unchanged.

## 6. Tightened `TermSubst` / `TermShift` / `TermBShift` proofs
   (`Term/Functions.lean`)

The same `by simp [blueprint]` pattern in those three constructions
also OOM-kills Lean once `Term.Basic`'s `@[simp]` set is in scope.
Each of the nine `*_defined` fields is now:

```
simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
rw [Semiformula.eval_substs]
rw [<qqBvar|qqFvar|qqFunc|nth>_defined.iff]
dsimp only
simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
  Semiterm.val_bvar]
rfl
```

The value fields and construction types are unchanged. Later proofs
in the same file that still use `simp [blueprint, numeral_eq_natCast]`
(e.g. `Numeral`) compiled on this box without change and were left
as upstream wrote them.

## 7. Parent workspace wiring (not a Foundation source edit)

Recorded here so the workspace change is complete:

- `lakefile.toml`: path require of `Foundation`; new lib target
  `PCNPStep2` kept off `defaultTargets = ["PCNP"]`; package-level
  `allowNonModules = true`. Mathlib v4.37 sets
  `requiresModuleSystem`, and without this opt-out Lake writes a
  "consider adding `module`" warning for every non-module import of
  Mathlib into `.trace` files. `PCNPStep2/Smoke.trace` grew to ~1 GiB
  and `lake build PCNPStep2` then aborted with a stack overflow
  after the `.olean`s had already been produced. With the flag, the
  Smoke trace is a few kilobytes and the build exits 0.
- `.gitignore`: `pins/Foundation/.lake`.
- `PCNPStep2.lean` / `PCNPStep2/Smoke.lean`: `#check` only, for the
  declarations in §0 plus `Env.CslibPeqNP_iff_ClayPVersusNP` and
  `Cslib.Complexity.SAT_mem_P_iff`. No Step-2 theorem, no `φ_SAT`.

## Edit count

Six files in the vendored Foundation tree differ from `1e94c7e7`
(the patch `pins/Foundation-1e94c7e7-to-v4.37.0-rc1.patch`):

1. `lean-toolchain`
2. `lakefile.toml`
3. `lake-manifest.json` (removed from the working copy)
4. `Foundation/Vorspiel/List/Basic.lean`
5. `Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Term/Basic.lean`
6. `Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Term/Functions.lean`

No protected declaration in §0 changed meaning.
