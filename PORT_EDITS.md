# Port edits: LeanMillennium `603053dc` → `pnp_lean` `Millennium/`

This file lists every difference between the ported sources and the
LeanMillenniumPrizeProblems commit

`603053dc267cf3efe422f438eb78098c0ececd6f`

(`Problems/PVersusNP/Millennium.lean`), together with the reason for
each edit. It also records the Mathlib declaration-level comparison
between the Millennium pin `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`
(v4.31.0) and this workspace pin
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (v4.37.0-rc1), for every
declaration the port uses.

Reproduce the textual diffs with:

```
python3 checks/port_diff.py
python3 checks/mathlib_port_diff.py
```

The 603053dc source used by `checks/port_diff.py` is vendored at
`pins/LeanMillennium-603053dc/Problems/PVersusNP/Millennium.lean`
(SHA-256 `ec9849582f5246b45e16e62542cc88ce72c70674d75bff0817ea1935bb86a826`,
byte-identical to the clone at that commit). The fabf563 Mathlib
files used by `checks/mathlib_port_diff.py` are vendored under
`pins/mathlib-fabf563/`. The current Mathlib files are read from
`.lake/packages/mathlib` at `31ce06ea`.

The port lives under the original namespace `Millennium`, in
`Millennium/PVersusNP/Millennium.lean`. A Lake target `Millennium`
is declared in `lakefile.toml` and is kept off the default `PCNP`
target. `PCNP` and `PCNPBridge` do not import it.

## 1. What was kept

The definition cone used by `ClayPVersusNP`, with the signatures
adapted as in §2:

- `Language`
- `InPolynomialTime`
- `pair_symbol`, `parse_pair_right`, `parse_pair`,
  `parse_pair_right_encode`, `parse_pair_encode`
- `pair_encoding`, `pair_encoding.encode_eq`, `pair_encoding.length_eq`
- `fin_encoding_string`, `fin_encoding_string_encode`
- `PolynomialTimeCheckingRelation`
- `InNondeterministicPolynomialTime`
- `ClayPVersusNP.Formulations.ClassEquality`
- `ClayPVersusNP`
- `ClayPVersusNP.Formulations.PositiveBranch`
- `ClayPVersusNP.Formulations.NegativeBranch`

The module header, imports, and module docstring of the original file
are kept byte-for-byte through the end of `Language` (original lines
1–88 are identical to the port).

The bodies of `InNondeterministicPolynomialTime`,
`ClayPVersusNP.Formulations.ClassEquality`, and `ClayPVersusNP` are
the original bodies. In particular,

```
ClayPVersusNP := ClayPVersusNP.Formulations.ClassEquality

ClassEquality :=
  ∀ (alphabet : Type) [Fintype alphabet] [Nontrivial alphabet]
    (L : Language (List alphabet)),
    InPolynomialTime (fin_encoding_string alphabet) L
      ↔ InNondeterministicPolynomialTime (fin_encoding_string alphabet) L
```

and `InNondeterministicPolynomialTime` still uses Cook's certificate
bound `y.length ≤ (ea.encode a).length ^ k`.

## 2. Encoding / Γ unbundling (mechanical, required for Mathlib v4.37)

In Mathlib v4.31, `Encoding α` has a field `Γ`, and `FinEncoding α`
extends it with `ΓFin : Fintype Γ`. In Mathlib v4.37 (this workspace),
`Encoding` takes the alphabet as a parameter (`Encoding α Γ`), and
`FinEncoding` is a deprecated type synonym `Encoding α Γ` with
`[Fintype Γ]` (see §6). The port compiles only after this unbundling.

Every occurrence of `FinEncoding α` in a kept signature is rewritten
to `{Γ : Type} [Fintype Γ] (ea : Encoding α Γ)`, and projections
`ea.Γ` / `eb.Γ` are replaced by the explicit parameters `Γ` / `Γα` /
`Γβ`. Structure instances drop the fields `Γ := …` and `ΓFin := …`,
which no longer exist. Identifier `finEncodingBoolBool` is kept: it
is a deprecated alias of `encodingBoolBool` in v4.37.

These are the only edits inside kept declarations. They appear in
`checks/port_diff.py` as the hunks at original lines 89, 110, 124,
155, 173, 185, 214, 266, and the signature line of
`InNondeterministicPolynomialTime` (original 286).

| Original (603053dc / FinEncoding) | Port (v4.37 / Encoding α Γ) | Reason |
| --- | --- | --- |
| `def InPolynomialTime {α : Type} (ea : FinEncoding α) …` | `def InPolynomialTime {α Γ : Type} [Fintype Γ] (ea : Encoding α Γ) …` | Γ unbundling |
| `pair_symbol {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β) : Type := Sum ea.Γ (Option eb.Γ)` | `pair_symbol {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ] (ea : Encoding α Γα) (eb : Encoding β Γβ) : Type := Sum Γα (Option Γβ)` | Γ unbundling; `ea.Γ` is no longer a structure field |
| `parse_pair_right` / `parse_pair` / `parse_pair_right_encode` / `parse_pair_encode`: `{ea : FinEncoding α}` and `List ea.Γ` / `List eb.Γ` | the same functions with `{ea : Encoding α Γα}`, `List Γα`, `List Γβ`, and `[Fintype Γα] [Fintype Γβ]` | Γ unbundling |
| `def pair_encoding … : FinEncoding (α × β) := { Γ := pair_symbol ea eb, encode := …, decode_encode := …, ΓFin := inferInstance }` | `def pair_encoding … : Encoding (α × β) (pair_symbol ea eb) := { encode := …, decode_encode := … }` | Γ unbundling; `Γ` and `ΓFin` are not fields of `Encoding` |
| `theorem pair_encoding.encode_eq` / `length_eq`: binders `(ea : FinEncoding α) (eb : FinEncoding β)`; `length_eq` uses `(Sum.inl : ea.Γ → pair_symbol ea eb)` | binders `(ea : Encoding α Γα) (eb : Encoding β Γβ)` with `[Fintype Γα] [Fintype Γβ]`; `Sum.inl : Γα → pair_symbol ea eb` | Γ unbundling |
| `def fin_encoding_string … : FinEncoding (List alphabet) := { Γ := alphabet, encode := id, decode := …, decode_encode := …, ΓFin := inferInstance }` | `def fin_encoding_string … : Encoding (List alphabet) alphabet := { encode := id, decode := …, decode_encode := … }` | Γ unbundling |
| `def PolynomialTimeCheckingRelation {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β) …` | `def PolynomialTimeCheckingRelation {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ] (ea : Encoding α Γα) (eb : Encoding β Γβ) …` | Γ unbundling |
| `def InNondeterministicPolynomialTime {α : Type} (ea : FinEncoding α) …` | `def InNondeterministicPolynomialTime {α Γ : Type} [Fintype Γ] (ea : Encoding α Γ) …` | Γ unbundling; the body is unchanged |

No other identifier in a kept declaration was renamed.

## 3. Omitted material (not in the `ClayPVersusNP` cone)

The mandate is to port only the part needed for `ClayPVersusNP` and
its dependencies. The following original declarations are therefore
absent from the port. They are not used by the statement of
`ClassEquality` / `ClayPVersusNP`. Several of them depend on the
unproved support hypothesis
`ClayPVersusNP.Support.PolynomialTimeComputableComposition`.

### 3.1 Computability notions used only later in the original file

- `ManyOneReducible` (original line 204)
- `ComputableCheckingRelation` (232)
- `ComputablyEnumerable` (247)
- `ComputablyEnumerableComplete` (256)
- `PolynomialTimeReducible` (297)
- `NondeterministicPolynomialTimeComplete` (331)
- `PolynomialTimeReducible.source_in_p` (339)
- `PolynomialTimeReducible.trans` (358)
- `NondeterministicPolynomialTimeComplete.transfer` (375)
- `NondeterministicPolynomialTimeComplete.in_nondeterministic_polynomial_time` (1840)
- `NondeterministicPolynomialTimeComplete.reduces` (1849)

### 3.2 Alternative wordings, support hypotheses, and easy-direction lemmas

- `ClayPVersusNP.Support.PolynomialTimeComputableComposition` (308)
- `structure ClayPolynomialTimeVerification` (395)
- `ClayVerifiableLanguage` (417)
- `ClayVerifiableLanguage.iff_in_nondeterministic_polynomial_time` (422)
- `structure ClayFiniteAlphabet` and its namespace (445–483, 1800–1837):
  `Strings`, `Language`, `VerifiableLanguage`,
  `VerifiableLanguage.iff_in_nondeterministic_polynomial_time`,
  `PolynomialTimeEqualsNondeterministicPolynomialTime`,
  `NondeterministicPolynomialTimeContainedInPolynomialTime`,
  `NondeterministicPolynomialTimeCompleteInPolynomialTime`,
  and the theorems `of_global`, `of_turing_machine_composition`,
  `PolynomialTimeEqualsNondeterministicPolynomialTime.nondeterministic_polynomial_time_complete_in_polynomial_time`
- `ClayPVersusNP.Formulations.HardDirection` (1379)
- `ClayPVersusNP.Formulations.DeterministicSimulation` (1387) and
  `.for_alphabet` (1391), `.iff_checkable` (1422),
  `.polynomial_time_equals_nondeterministic_polynomial_time` (1688)
- `ClayPVersusNP.Formulations.CheckableImpliesSolvable` (1400) and
  `.iff_hard_direction` (1405),
  `.polynomial_time_equals_nondeterministic_polynomial_time` (1709)
- `ClayPVersusNP.Support.DeciderAsVerifier` (1433) and
  `.of_projection` (1471), `.of_left_projection_machine` (1491)
- `PolynomialTimeContainedInNondeterministicPolynomialTime.certificate_verifier` (1503)
- `PolynomialTimeContainedInNondeterministicPolynomialTime.of_turing_machine_composition` (1522)
- `ClayPVersusNP.for_alphabet` (1551)
- `ClayPVersusNP.Formulations.ClassEquality.nondeterministic_polynomial_time_contained_in_polynomial_time` (1559)
- `ClayPVersusNP.Formulations.ClassEquality.polynomial_time_contained_in_nondeterministic_polynomial_time` (1566)
- `ClayPVersusNP.Formulations.ClassEquality.iff_subsets` (1576)
- `ClayPVersusNP.nondeterministic_polynomial_time_contained_in_polynomial_time` (1592)
- `ClayPVersusNP.nondeterministic_polynomial_time_simulation` (1598)
- `ClayPVersusNP.checkable_solvable` (1607)
- `ClayPVersusNP.polynomial_time_contained_in_nondeterministic_polynomial_time` (1616)
- `ClayPVersusNP.Formulations.ClassEquality.hard_direction` (1626)
- `ClayPVersusNP.Formulations.ClassEquality.of_hard_direction_and_projection` (1635)
- `ClayPVersusNP.Formulations.ClassEquality.of_hard_direction_and_turing_machine_composition` (1646)
- `ClayPVersusNP.Formulations.ClassEquality.iff_hard_direction` (1655)
- `ClayPVersusNP.iff_hard_direction` (1663)
- `ClayPVersusNP.Formulations.HardDirection.polynomial_time_equals_nondeterministic_polynomial_time` (1672)
- `ClayPVersusNP.iff_nondeterministic_polynomial_time_simulation` (1678)
- `ClayPVersusNP.iff_checkable` (1699)
- `CookNondeterministicPolynomialTimeCompleteInPolynomialTime.nondeterministic_polynomial_time_contained_in_polynomial_time` (1720)
- `CookNondeterministicPolynomialTimeCompleteInPolynomialTime.polynomial_time_equals_nondeterministic_polynomial_time` (1734)
- `CookNondeterministicPolynomialTimeCompleteInPolynomialTime.of_projection` (1746)
- `CookNondeterministicPolynomialTimeCompleteInPolynomialTime.of_turing_machine_composition` (1760)
- `ClayPVersusNP.Consequences.NondeterministicPolynomialTimeCompleteInPolynomialTime` (1773) and `.of_turing_machine_composition` (1783)
- `ClayPVersusNP.nondeterministic_polynomial_time_complete_in_polynomial_time` (1790)

### 3.3 Left-projection TM2 machine (used only by the omitted easy-direction lemmas)

Original lines 486–1376, including:

- `string_pair_encoding.length_eq` (486)
- `StringProjectionStack` (495), `StringProjectionLabel` (500)
- `string_projection_alphabet` (505), `StringProjectionState` (513)
- `default_string_symbol` (517), `string_projection_state_symbol` (522)
- `string_projection_input_label` (529), `string_projection_discard_label` (537),
  `string_projection_work_label` (544)
- `string_projection_set_input_state` (551), `string_projection_set_work_state` (558)
- `left_projection_table` (565), `left_projection_machine` (595)
- `string_projection_cfg` (616)
- step lemmas `string_projection_step_copy_left` (628),
  `_copy_separator` (647), `_emit_work` (665), `_discard_cons` (684),
  `_discard_empty` (705), `_drain_cons` (720), `_drain_empty` (738),
  `_emit_output` (754), `_done` (773)
- eval helpers `string_projection_evals_one_step` (787),
  `_copy_left` (798), `_emit_output` (831), `_separator` (862),
  `_discard_cons` (878), `_discard_empty` (895), `_drain_empty` (908),
  `_done` (922)
- `string_projection_copied_state` (936), `_discarded_state` (944),
  `_left_symbols` (952), `_right_symbols` (960)
- `string_projection_evals_copy_left_block` (969),
  `_discard_right_block` (1038), `_drain_work_block` (1083),
  `_canonical` (1127)
- `string_projection_init_list_eq_cfg` (1234),
  `string_projection_halt_list_eq_cfg` (1245),
  `string_projection_outputs_canonical` (1257)
- `string_pair_projection_input_equiv` (1278),
  `string_pair_projection_output_equiv` (1286)
- `List.map_equiv_refl_symm` (1294)
- `string_pair_projection_input_encode_eq` (1303),
  `string_pair_projection_output_encode_eq` (1315)
- `left_projection_time` (1323)
- `LeftProjection.linear_time_correctness_data` (1333)
- `LeftProjection.linear_time_correctness` (1349)
- `LeftProjection.polynomial_time_computable` (1446)
- `LeftProjection.polynomial_time_computable.of_linear_time` (1455)

## 4. Added declarations

```
theorem ClayPVersusNP_eq_ClassEquality :
    ClayPVersusNP = ClayPVersusNP.Formulations.ClassEquality := rfl
```

Reason: B1 requires a theorem asserting that `Millennium.ClayPVersusNP`
unfolds by `rfl` to `ClassEquality` as quoted in STEP1_REPORT §20.6
and as in the original `def ClayPVersusNP`. This is definitional; the
proof is `rfl`. `#print axioms Millennium.ClayPVersusNP_eq_ClassEquality`
is in `Millennium/Axioms.lean`.

`PositiveBranch` and `NegativeBranch` are ported verbatim from
original lines 1856–1862. They depend only on `ClayPVersusNP`
(already in the cone). `PositiveBranch` is the official positive-side
name (`abbrev := ClayPVersusNP`); it is included because it is the
sibling of `NegativeBranch` and has no further dependencies.
`NegativeBranch` is `¬ ClayPVersusNP`, needed for the Step 2
negation side.

```
theorem ClayPVersusNP.Formulations.NegativeBranch_eq :
    ClayPVersusNP.Formulations.NegativeBranch = ¬ ClayPVersusNP := rfl
```

Reason: the same style of unfold theorem as
`ClayPVersusNP_eq_ClassEquality`, so the negation side is
definitionally `¬ ClayPVersusNP`. `#print axioms` is in
`Millennium/Axioms.lean`.

The original module doc “How to claim a solution” (lines 1864–1882)
is omitted: it is not a dependency of `NegativeBranch`, and a
verbatim copy would contain a token this repository forbids in
comments.

## 5. New repository files (not in LeanMillennium)

These files have no 603053dc counterpart; they are not reported as
byte-differences of a ported file.

- `Millennium.lean` — Lake root for the `Millennium` target
- `Millennium/Axioms.lean` — `#print axioms` for the unfold theorem
- `lakefile.toml` — added `[[lean_lib]] name = "Millennium"` (off the
  default `PCNP` target), plus a comment that LeanMillennium cannot be
  a `[[require]]`
- `checks/port_diff.py`, `checks/mathlib_port_diff.py`
- `checks/port_diff.out`, `checks/mathlib_port_diff.out`,
  `checks/millennium-axioms.out`
- `pins/LeanMillennium-603053dc/Problems/PVersusNP/Millennium.lean` —
  vendored 603053dc source for the byte-compare
- `pins/mathlib-fabf563/Mathlib/Computability/Encoding.lean`,
  `…/TuringMachine/Computable.lean`,
  `…/TuringMachine/StackTuringMachine.lean` — vendored fabf563 sources
  for the Mathlib declaration diff
- this file, `PORT_EDITS.md`

## 6. Mathlib declaration diff: `fabf563` versus `31ce06ea`

Script: `checks/mathlib_port_diff.py`. Output:
`checks/mathlib_port_diff.out`.

The port uses (directly or as a type of a used field):

- `Encoding`, `encode`, `decode`, `decode_encode`
- identifier `finEncodingBoolBool` (v4.37 alias of `encodingBoolBool`)
- `TM2ComputableInPolyTime`, and therefore `TM2ComputableInTime`,
  `TM2Computable`, `TM2ComputableAux`, `TM2OutputsInTime`,
  `TM2Outputs`, `FinTM2`
- `Turing.TM2.Stmt`, `Cfg`, `stepAux`, `step`, `Reaches`, `init`,
  `eval` (the machine model underlying `FinTM2`)

### 6.1 Semantic changes

**`Encoding`.** This is the Γ unbundling. At `fabf563`:

```
structure Encoding (α : Type u) where
  Γ : Type v
  encode : α → List Γ
  decode : List Γ → Option α
  decode_encode : ∀ x, decode (encode x) = some x
```

At `31ce06ea`:

```
structure Encoding (α : Type u) (Γ : Type v) where
  encode : α → List Γ
  decode : List Γ → Option α
  decode_encode : ∀ x, decode (encode x) = some x
```

The fields `encode`, `decode`, and `decode_encode` are unchanged.
`Γ` is a parameter instead of a field. This is a real API change; it
is exactly why the port signatures in §2 were rewritten. It does not
change what an encoding *is* (a decode-inverse-to-encode map into
lists over a finite alphabet, once `[Fintype Γ]` is supplied).

**`FinEncoding`.** At `fabf563` this is a structure extending
`Encoding α` with `ΓFin : Fintype Γ`. At `31ce06ea` it is a
deprecated type synonym

```
def FinEncoding (α : Type u) {Γ : Type v} [Fintype Γ] := Encoding α Γ
```

together with deprecated compatibility projections `Encoding.Γ`,
`FinEncoding.ΓFin`, and `FinEncoding.toEncoding`. Semantic content:
a finite-alphabet encoding is now `Encoding α Γ` with `[Fintype Γ]`,
which is what the port writes explicitly. The port does not use the
deprecated synonym in kept signatures.

**`finEncodingBoolBool` / `encodingBoolBool`.** At `fabf563`,
`finEncodingBoolBool` is a `FinEncoding Bool` with `Γ := Bool` and
`encode := encodeBool`, `decode x := some (decodeBool x)`,
`decode_encode` via `decode_encodeBool`. At `31ce06ea`,
`encodingBoolBool : Encoding Bool Bool` has the same three fields,
and `abbrev finEncodingBoolBool := encodingBoolBool` (deprecated
since 2026-05-07). The identifier used by the port still names the
same encode/decode pair; only the type is the unbundled
`Encoding Bool Bool`.

**`Encoding.encode_injective`.** Proof body identical; binder changed
from `(e : Encoding α)` to `(e : Encoding α Γ)`. The port does not
mention this theorem.

### 6.2 No semantic change

The following declarations are byte-identical in the two pins,
including their docstrings, as reported by
`checks/mathlib_port_diff.py`:

- `FinTM2`
- `TM2Outputs`
- `TM2OutputsInTime`
- `TM2ComputableAux`
- `TM2Computable`
- `TM2ComputableInTime`
- `TM2ComputableInPolyTime`
- `Turing.TM2.Stmt`
- `Turing.TM2.Cfg`
- `Turing.TM2.stepAux`
- `Turing.TM2.step`
- `Turing.TM2.Reaches`
- `Turing.TM2.init`
- `Turing.TM2.eval`

So the TM2 machine model and the polynomial-time TM2 computability
structure used in `InPolynomialTime` are the same at both pins.

### 6.3 File-level differences not used by the port

These are present in the same three Mathlib files but are not
declarations the port uses. They are recorded so the file comparison
is complete.

`Computable.lean`:

- Removed deprecated aliases `EvalsTo` / `EvalsToInTime`
  (deprecated since 2026-03-06). The used declarations already
  refer to `StateTransition.EvalsTo` / `EvalsToInTime` directly.
- Removed `proof_wanted TM2ComputableInPolyTime.comp` (a
  composition lemma that was never proved at `fabf563` either).
  The port does not mention composition. This is the Mathlib-side
  counterpart of LeanMillennium's unported support hypothesis
  `PolynomialTimeComputableComposition`.

`StackTuringMachine.lean`:

- Import list reordered (`PostTuringMachine` earlier; `PFun`
  dropped as a direct import).
- Leading space removed in a TM2-to-TM1 emulator ASCII diagram
  (doc only, after `end TM2`).
- Proof-tactic updates only inside `TM2to1` (`convert!` to
  `convert`, `cond` to `Bool.cond_false`, a few
  `set_option backward.isDefEq.respectTransparency false`
  annotations). None of these change `Turing.TM2` itself.

`Encoding.lean`: other encodings (`encodingNatBool`, `encodingList`,
Γ', etc.) also follow the unbundling; the port does not use them.
