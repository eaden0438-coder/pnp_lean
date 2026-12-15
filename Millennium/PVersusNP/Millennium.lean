import Mathlib.Tactic.Basic
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Encoding
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.Basic
import Init.Data.List.Lemmas

/-!
# The P vs NP Problem

This file formalizes the P vs NP problem, one of the seven Millennium Prize Problems
established by the Clay Mathematics Institute. It follows Cook's Clay problem description:
`Problems/PVersusNP/references/clay/pvsnp.pdf`.

The reference PDF is included in this repo under `Problems/PVersusNP/references/clay/`.

Note: the Clay PDF also mentions standard results and examples (e.g. AKS: `PRIME ∈ P`,
Cook–Levin: `SAT` is NP-complete). Those results belong to a larger complexity-theory library;
this file focuses on the definitions and the Clay statement itself.

## Overview

The P vs NP problem asks whether every language accepted by some nondeterministic algorithm
in polynomial time is also accepted by some deterministic algorithm in polynomial time.

- P refers to polynomial time: problems solvable in polynomial time
- NP refers to nondeterministic polynomial time: equivalently, problems verifiable in polynomial time

## Examples

These are examples from the Clay PDF, listed here as mathematical context.

Examples of problems in P:
- Determining if a number is prime (AKS algorithm)
- Reachability in a directed graph (PATH)

Examples of problems in NP:
- Boolean satisfiability problem (SAT)
- Traveling salesman problem (TSP)
- Integer factorization
- Graph coloring

Examples of NP-Complete problems:
- Boolean satisfiability problem (SAT)
- Traveling salesman decision problem
- Vertex cover problem
- Subset sum problem

## Importance

If P = NP, many currently intractable computational problems would become efficiently solvable,
with profound implications for cryptography, optimization, and artificial intelligence.
Most computer scientists believe that P ≠ NP.
-/

namespace Millennium

open _root_.Turing
open Computability

/--
  A language (decision problem) is a predicate on strings.
  We treat this as a predicate on some input type `α`, together with a choice
  of finite encoding `ea : FinEncoding α` that plays the role of the input alphabet.

  In computational complexity theory, decision problems are typically
  formulated as languages - sets of strings that satisfy a certain property.

  Examples:
  - SAT: The set of all satisfiable Boolean formulas
  - PRIME: The set of all prime numbers (encoded as strings)
  - HAMPATH: The set of all graphs containing a Hamiltonian path
-/
def Language (α : Type) := α → Prop

/--
  The class P consists of languages decidable in polynomial time
  by a deterministic Turing machine.

  A language is in P if there exists a polynomial-time algorithm
  that can determine whether a given input belongs to the language.

  Examples in P:
  - Checking if a number is prime (AKS algorithm)
  - Finding shortest paths in a graph (Dijkstra's algorithm)
  - Linear programming
  - 2-SAT (2-variable per clause satisfiability)
-/
def InPolynomialTime {α Γ : Type} [Fintype Γ] (ea : Encoding α Γ) (L : Language α) : Prop :=
  ∃ (f : α → Bool) (_comp : TM2ComputableInPolyTime ea.encode finEncodingBoolBool.encode f),
    ∀ a, L a ↔ f a = true

/-! ## Pair encodings with an explicit separator -/

/-- Alphabet for Cook-style pair strings: left symbols, one separator, and right symbols. -/
@[reducible] private def pair_symbol {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ]
    (ea : Encoding α Γα) (eb : Encoding β Γβ) : Type :=
  Sum Γα (Option Γβ)

/-- Parse the right side of a `w#y` encoding, accepting only right-tagged symbols. -/
private def parse_pair_right {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ]
    {ea : Encoding α Γα} {eb : Encoding β Γβ} :
    List (pair_symbol ea eb) → Option (List Γβ)
  | [] => some []
  | Sum.inr (some b) :: rest =>
      match parse_pair_right rest with
      | some bs => some (b :: bs)
      | none => none
  | _ => none

/-- Parse a full canonical pair string into its left and right symbol blocks. -/
private def parse_pair {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ]
    {ea : Encoding α Γα} {eb : Encoding β Γβ} :
    List (pair_symbol ea eb) → Option (List Γα × List Γβ)
  | [] => none
  | Sum.inl a :: rest =>
      match parse_pair rest with
      | some (as, bs) => some (a :: as, bs)
      | none => none
  | Sum.inr none :: rest =>
      match parse_pair_right rest with
      | some bs => some ([], bs)
      | none => none
  | Sum.inr (some _) :: _ => none

/-- Parsing an encoded right block returns the original right-symbol list. -/
private theorem parse_pair_right_encode {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ]
    {ea : Encoding α Γα} {eb : Encoding β Γβ}
    (l : List Γβ) :
    parse_pair_right (ea := ea) (eb := eb) (l.map (fun b => Sum.inr (some b))) = some l := by
  induction l with
  | nil => simp [parse_pair_right]
  | cons b t ih => simp [parse_pair_right, ih]

/-- Parsing a canonical `left#right` symbol list returns both component symbol lists. -/
private theorem parse_pair_encode {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ]
    {ea : Encoding α Γα} {eb : Encoding β Γβ}
    (l : List Γα) (r : List Γβ) :
    parse_pair (ea := ea) (eb := eb)
      (l.map Sum.inl ++ Sum.inr none :: r.map (fun b => Sum.inr (some b))) = some (l, r) := by
  induction l with
  | nil => simp [parse_pair, parse_pair_right_encode]
  | cons a t ih => simp [parse_pair, ih]

/--
  Create an encoding for pairs based on individual encodings.

  This allows us to encode pairs of objects (α × β) using
  the encodings for individual types α and β.

  The approach:
  1. Combine alphabets using a left alphabet, a distinguished separator, and a right alphabet
  2. Encode pairs in Cook's `w#y` form: left-coded input, separator, right-coded certificate
  3. Decode by parsing exactly a left block, one separator, and a right block, then using the
     original decoders

  This encoding is crucial for defining verification in NP problems
  where we need to handle both the input and its certificate.
-/
def pair_encoding {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ]
    (ea : Encoding α Γα) (eb : Encoding β Γβ) : Encoding (α × β) (pair_symbol ea eb) :=
  { encode := λ p =>
      (ea.encode p.1).map Sum.inl ++
        Sum.inr none :: (eb.encode p.2).map (fun b => Sum.inr (some b)),

    decode := λ l =>
      match parse_pair l with
      | some (a_list, b_list) =>
        match ea.decode a_list, eb.decode b_list with
        | some a, some b => some (a, b)
        | _, _ => none
      | none => none

    decode_encode := by
      rintro ⟨a, b⟩
      simp [parse_pair_encode, ea.decode_encode, eb.decode_encode]
  }

/-- Canonical pair encodings have the Cook form `w#y`. -/
theorem pair_encoding.encode_eq {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ]
    (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (p : α × β) :
    (pair_encoding ea eb).encode p =
      (ea.encode p.1).map Sum.inl ++
        Sum.inr none :: (eb.encode p.2).map (fun b => Sum.inr (some b)) :=
  rfl

/-- Length of the canonical `w#y` encoding. -/
theorem pair_encoding.length_eq {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ]
    (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (p : α × β) :
    ((pair_encoding ea eb).encode p).length =
      (ea.encode p.1).length + 1 + (eb.encode p.2).length := by
  change (((ea.encode p.1).map (Sum.inl : Γα → pair_symbol ea eb)) ++
      (Sum.inr none :: (eb.encode p.2).map (fun b => Sum.inr (some b)))).length =
    (ea.encode p.1).length + 1 + (eb.encode p.2).length
  simp only [List.length_append, List.length_map, List.length_cons]
  omega

/--
Trivial “string” encoding for `List alphabet` when `alphabet` is finite.

This is the identity encoding (`encode = id`, `decode = some`).  It is used both for the input
strings `Σ*` of the Clay statement and for the certificate strings `Γ₁*` in the definitions of
`NP` and of computably enumerable languages: certificates are *all* finite strings over a finite
alphabet, exactly as in Cook's write-up, and not elements of an arbitrary encoded type.
-/
def fin_encoding_string (alphabet : Type) [Fintype alphabet] :
    Encoding (List alphabet) alphabet :=
  { encode := id
    decode := fun l => some l
    decode_encode := by intro l; rfl }

@[simp] theorem fin_encoding_string_encode (alphabet : Type) [Fintype alphabet]
    (w : List alphabet) : (fin_encoding_string alphabet).encode w = w :=
  rfl

/--
A checking relation `R` is *polynomial-time* if the associated language
`L_R = { w#y | R(w, y) }` is in `P` (Cook's Clay problem description).

We model the separator `#` using `pair_encoding`: canonical strings are represented by the
left-tagged encoding of `w`, followed by a distinguished separator symbol, followed by the
right-tagged encoding of `y`.
-/
def PolynomialTimeCheckingRelation {α β Γα Γβ : Type} [Fintype Γα] [Fintype Γβ]
    (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (R : α → β → Prop) : Prop :=
  InPolynomialTime (pair_encoding ea eb) (fun p => R p.1 p.2)

/--
`NP` (Cook): A language `L` is in `NP` if there exist a finite certificate alphabet `Γ₁`, an
exponent `k ∈ ℕ`, and a polynomial-time checking relation `R ⊆ α × Γ₁*` such that for all inputs
`w`,

`w ∈ L ↔ ∃ y ∈ Γ₁* (|y| ≤ |w|^k ∧ R(w, y))`.

Here `|w|` is the length of `ea.encode w` and `|y|` is the length of the certificate string `y`.
Certificates are all finite strings over `Γ₁` with the identity encoding `fin_encoding_string Γ₁`,
so `L_R = { w#y | R(w, y) } ∈ P` is required over *all* certificate strings, as in Cook's
definition.  (An earlier version quantified over an arbitrary encoded certificate type `β`; that
let the type `β` itself encode membership in `L` and put every language into `NP`.)
-/
def InNondeterministicPolynomialTime {α Γ : Type} [Fintype Γ] (ea : Encoding α Γ)
    (L : Language α) : Prop :=
  ∃ (Γ₁ : Type) (_ : Fintype Γ₁) (R : α → List Γ₁ → Prop) (k : ℕ),
    PolynomialTimeCheckingRelation ea (fin_encoding_string Γ₁) R ∧
      ∀ a, L a ↔ ∃ y : List Γ₁, y.length ≤ (ea.encode a).length ^ k ∧ R a y

/--
The literal class-equality formulation of `P = NP` for languages over finite alphabets with at
least two symbols.

This formulation includes both directions; theorem `PolynomialTimeContainedInNondeterministicPolynomialTime.certificate_verifier` proves the
easy direction `P ⊆ NP` from the certificate-ignoring verifier lift.
-/
def ClayPVersusNP.Formulations.ClassEquality : Prop :=
  ∀ (alphabet : Type) [Fintype alphabet] [Nontrivial alphabet] (L : Language (List alphabet)),
    InPolynomialTime (fin_encoding_string alphabet) L ↔ InNondeterministicPolynomialTime (fin_encoding_string alphabet) L

/--
Stable public name for the checked positive branch of P versus NP.

We intentionally do not define the prize statement as
`ClayPVersusNP.Formulations.ClassEquality ∨ ¬ ClayPVersusNP.Formulations.ClassEquality`: in classical Lean
that proposition is already provable by excluded middle and would not encode the mathematical
challenge.
-/
def ClayPVersusNP : Prop :=
  ClayPVersusNP.Formulations.ClassEquality

/-- `Millennium.ClayPVersusNP` is definitionally the quoted class-equality formulation. -/
theorem ClayPVersusNP_eq_ClassEquality :
    ClayPVersusNP = ClayPVersusNP.Formulations.ClassEquality := rfl

/-- Positive outcome of Cook's decision problem: the finite-alphabet classes `P` and `NP` agree. -/
abbrev ClayPVersusNP.Formulations.PositiveBranch : Prop :=
  ClayPVersusNP

/-- Negative outcome of Cook's decision problem: the finite-alphabet classes `P` and `NP` differ. -/
def ClayPVersusNP.Formulations.NegativeBranch : Prop :=
  ¬ ClayPVersusNP

/-- `Millennium.ClayPVersusNP.Formulations.NegativeBranch` is definitionally `¬ ClayPVersusNP`. -/
theorem ClayPVersusNP.Formulations.NegativeBranch_eq :
    ClayPVersusNP.Formulations.NegativeBranch = ¬ ClayPVersusNP := rfl

end Millennium
