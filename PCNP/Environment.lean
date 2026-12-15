/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Image
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
# Cook's official environment for the Clay P versus NP problem

This file formalizes only the problem statement from Stephen Cook,
*The P versus NP Problem*, Clay Mathematics Institute
(https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf),
as restated in the paper as items 1.1–1.5. Items 1.6–1.7 of the paper
are the paper's own reasoning and are deliberately not formalized here.

Each definition is annotated with the Cook sentence it encodes.
Ambiguities in Cook's text are flagged in comments and in `STEP1_REPORT.md`.
-/

namespace Env

open ENat

/-- Head movement in one step: Cook's set `{-1, 1}`. -/
inductive Dir where
  /-- Left, Cook's `-1`. -/
  | left
  /-- Right, Cook's `1`. -/
  | right
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Dir :=
  ⟨⟨{Dir.left, Dir.right}, by decide⟩, fun d => by cases d <;> decide⟩

/-! ### 1.1 The machine (Cook, Appendix) -/

/--
A single-tape deterministic Turing machine in Cook's official model.

Cook, Appendix: “Formally, a Turing machine `M` is a tuple `⟨Σ, Γ, Q, δ⟩`,
where `Σ`, `Γ`, `Q` are finite nonempty sets with `Σ ⊆ Γ` and `b ∈ Γ − Σ`.
The state set `Q` contains three special states `q₀`, `q_accept`, `q_reject`.
The transition function `δ` satisfies
`δ : (Q − {q_accept, q_reject}) × Γ → Q × Γ × {-1, 1}`.
If `δ(q, s) = (q', s', h)`, the interpretation is that, if `M` is in state
`q` scanning the symbol `s`, then `q'` is the new state, `s'` is the symbol
printed, and the tape head moves left or right one square depending on
whether `h` is `-1` or `1`.”

Cook, Appendix: “At each step `M` is in some state `q` and the head is
scanning a tape square containing some tape symbol `s`, and the action
performed depends on the pair `(q, s)` … The action consists of printing
a symbol on the scanned square, moving the head left or right one square,
and assuming a new state.”

The input alphabet `Σ` is a parameter of the structure, so that a language
over `Σ` can be the language of a machine with that same input alphabet
(Cook, §1: “Each Turing machine `M` has an associated input alphabet `Σ`.”).
The inclusion `Σ ⊆ Γ` is represented by an embedding `embed`.

**Ambiguity, resolved and flagged.** Cook writes that `Q` “contains three
special states” `q₀`, `q_accept`, `q_reject`, but does not literally say they
are pairwise distinct. We require `q_accept ≠ q_reject`, because otherwise
acceptance and rejection coincide. We do *not* require `q₀` to be distinct
from the two halting states: Cook's rules already give a meaning if the
start configuration is itself halting (the computation has length 1 and
zero steps).

**Ambiguity, resolved and flagged.** Cook's `δ` is defined only on
non-halting states. We store a total function `δ : Q → Γ → Q × Γ × Dir`
and ignore its values on `{q_accept, q_reject}`. This does not change
any computation, accepted language, or running time.

**Ambiguity, resolved and flagged.** Cook requires `Σ`, `Γ`, `Q` to be
nonempty. We require this of `Γ` and `Q` by the presence of `blank`,
`q0`, `qaccept` and `qreject`. We do not require `Nonempty Σ` in the
structure itself (the empty input alphabet still has the empty string);
the problem statement `PeqNP` does require `|Σ| ≥ 2`, following Cook's
explicit assumption in §1.
-/
structure TuringMachine (σ : Type) [DecidableEq σ] [Fintype σ] where
  /-- Tape alphabet `Γ`. -/
  Γ : Type
  /-- State set `Q`. -/
  Q : Type
  [fintypeΓ : Fintype Γ]
  [fintypeQ : Fintype Q]
  [decEqΓ : DecidableEq Γ]
  [decEqQ : DecidableEq Q]
  /-- The inclusion `Σ ⊆ Γ`. -/
  embed : σ ↪ Γ
  /-- The blank symbol `b ∈ Γ − Σ`. -/
  blank : Γ
  /-- `b` is not an input symbol. -/
  blank_not_input : ∀ s : σ, embed s ≠ blank
  /-- Start state `q₀`. -/
  q0 : Q
  /-- Accepting state `q_accept`. -/
  qaccept : Q
  /-- Rejecting state `q_reject`. -/
  qreject : Q
  /-- See the ambiguity note: accepting and rejecting states are distinct. -/
  accept_ne_reject : qaccept ≠ qreject
  /-- Transition function. Used only on non-halting states; see the note above. -/
  δ : Q → Γ → Q × Γ × Dir

attribute [instance] TuringMachine.fintypeΓ TuringMachine.fintypeQ
  TuringMachine.decEqΓ TuringMachine.decEqQ

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- Halting states are exactly `q_accept` and `q_reject`.

Cook, Appendix: “A configuration `xqy` is halting if
`q ∈ {q_accept, q_reject}`.” -/
def TuringMachine.IsHaltingState (M : TuringMachine σ) (q : M.Q) : Prop :=
  q = M.qaccept ∨ q = M.qreject

instance (M : TuringMachine σ) (q : M.Q) : Decidable (M.IsHaltingState q) := by
  unfold TuringMachine.IsHaltingState
  infer_instance

/-! ### 1.2 Computation and number of steps (Cook, Appendix) -/

/--
A configuration of `M`.

Cook, Appendix: “A configuration of `M` is a string `xqy` with
`x, y ∈ Γ*`, `y` not the empty string, and `q ∈ Q`. The interpretation
of the configuration `xqy` is that `M` is in state `q` with `xy` on its
tape, with its head scanning the left-most symbol of `y`.”

We store Cook's `x` reversed as `leftRev`, so the head of `leftRev` is
the square immediately to the left of the head. The field `right` is
Cook's `y` and is never empty: this is maintained by `step` and `init`.
-/
structure Config (M : TuringMachine σ) where
  leftRev : List M.Γ
  state : M.Q
  right : List M.Γ
  right_ne : right ≠ []

namespace Config

variable {M : TuringMachine σ}

/-- The scanned symbol: the left-most symbol of Cook's `y`. -/
def scanned (c : Config M) : M.Γ :=
  c.right.head (fun h => c.right_ne h)

/-- Cook: a configuration is halting if its state is `q_accept` or `q_reject`. -/
def IsHalting (c : Config M) : Prop :=
  M.IsHaltingState c.state

instance (c : Config M) : Decidable c.IsHalting :=
  inferInstanceAs (Decidable (M.IsHaltingState c.state))

end Config

/-- The unique successor determined by a concrete transition `(q', s', dir)`,
the four official cases of Cook's appendix. Extracted from `step` so later
simulations can rewrite a known `δ`-value without unfolding `step` under
a dependent `let`. -/
def applyDelta (M : TuringMachine σ) (c : Config M) (q' : M.Q) (s' : M.Γ)
    (dir : Dir) : Config M :=
  let y := c.right.tail
  match dir with
  | .right =>
      if hy : y = [] then
        { leftRev := s' :: c.leftRev
          state := q'
          right := [M.blank]
          right_ne := by simp }
      else
        { leftRev := s' :: c.leftRev
          state := q'
          right := y
          right_ne := hy }
  | .left =>
      match c.leftRev with
      | [] =>
          { leftRev := []
            state := q'
            right := M.blank :: s' :: y
            right_ne := by simp }
      | a :: x' =>
          { leftRev := x'
            state := q'
            right := a :: s' :: y
            right_ne := by simp }

/--
The unique successor configuration, when the current one is not halting.

Cook, Appendix: “If `C` and `C'` are configurations, then `C → C'` if
`C = xqsy` and `δ(q, s) = (q', s', h)` and one of the following holds:
- `C' = xs' q' y` and `h = 1` and `y` is nonempty;
- `C' = xs' q' b` and `h = 1` and `y` is empty;
- `C' = x' q' a s' y` and `h = -1` and `x = x' a` for some `a ∈ Γ`;
- `C' = q' b s' y` and `h = -1` and `x` is empty.
Note that for each non-halting configuration `C` there is a unique
configuration `C'` such that `C → C'`.”
-/
def step (M : TuringMachine σ) (c : Config M) (_h : ¬c.IsHalting) : Config M :=
  let q' := (M.δ c.state c.scanned).1
  let s' := (M.δ c.state c.scanned).2.1
  let dir := (M.δ c.state c.scanned).2.2
  applyDelta M c q' s' dir

/--
The start configuration on input `w`.

Cook, Appendix: “The computation of `M` on input `w ∈ Σ*` is the unique
sequence `C₀, C₁, …` of configurations such that `C₀ = q₀ w`
(or `C₀ = q₀ b` if `w` is empty) …”
-/
def init (M : TuringMachine σ) (w : List σ) : Config M :=
  if hw : w = [] then
    { leftRev := []
      state := M.q0
      right := [M.blank]
      right_ne := by simp }
  else
    { leftRev := []
      state := M.q0
      right := w.map M.embed
      right_ne := by
        simp only [ne_eq, List.map_eq_nil_iff]
        exact hw }

/--
The unique configuration after `n` steps, staying put once the machine halts.

Cook, Appendix: the computation is “the unique sequence `C₀, C₁, …` …
and either the sequence is infinite or it ends in a halting configuration.”
-/
def run (M : TuringMachine σ) (w : List σ) : ℕ → Config M
  | 0 => init M w
  | n + 1 =>
      let c := run M w n
      if h : c.IsHalting then c else step M c (fun hh => h hh)

/--
The number of steps `t_M(w)`.

Cook, §1: “We denote by `t_M(w)` the number of steps in the computation of
`M` on input `w` (see the appendix). If this computation never halts, then
`t_M(w) = ∞`.”

Cook, Appendix: “If the computation is finite, then the number of steps is
one less than the number of configurations; otherwise the number of steps
is infinite.”

Because `run` is indexed from `C₀` as `run 0`, the least `n` such that
`run n` is halting is exactly the number of steps (one less than the
number of configurations in a finite computation). If no such `n`
exists, we take the `sInf` of the empty set in `ℕ∞`, which is `∞`.
-/
noncomputable def tM (M : TuringMachine σ) (w : List σ) : ENat :=
  sInf ((fun n : ℕ => (n : ENat)) '' {n : ℕ | (run M w n).IsHalting})

/--
`M` accepts `w`.

Cook, Appendix: “We say that `M` accepts `w` iff the computation is finite
and the final configuration contains the state `q_accept`.”

Cook, §1: “We say that `M` accepts `w` if this computation terminates in
the accepting state. Note that `M` fails to accept `w` either if this
computation ends in the rejecting state, or if the computation fails to
terminate.”
-/
def Accepts (M : TuringMachine σ) (w : List σ) : Prop :=
  ∃ n : ℕ, (run M w n).state = M.qaccept

/--
The language accepted by `M`.

Cook, §1: “The language accepted by `M`, denoted `L(M)`, has associated
alphabet `Σ` and is defined by `L(M) = { w ∈ Σ* | M accepts w }`.”
-/
def acceptedLanguage (M : TuringMachine σ) : Set (List σ) :=
  {w | Accepts M w}

/-! ### 1.3 Worst-case running time and polynomial time (Cook, §1) -/

/--
Worst-case running time `T_M(n)`.

Cook, §1: “For `n ∈ ℕ` we denote by `T_M(n)` the worst case run time of
`M`; that is, `T_M(n) = max { t_M(w) | w ∈ Σ^n }`, where `Σ^n` is the set
of all strings over `Σ` of length `n`.”

We use the supremum in `ℕ∞`, which agrees with the maximum on a nonempty
finite set, and is `∞` as soon as any input of length `n` fails to halt.
If `Σ^n` is empty (only possible for `n > 0` with empty `Σ`, which Cook
excludes), the supremum of the empty set in `ℕ∞` is `0`. This edge case
is flagged; `PeqNP` assumes `|Σ| ≥ 2`.
-/
noncomputable def TM (M : TuringMachine σ) (n : ℕ) : ENat :=
  sSup (tM M '' {w : List σ | w.length = n})

/--
`M` runs in polynomial time, with Cook's literal bound `n^k + k`.

Cook, §1: “We say that `M` runs in polynomial time if there exists `k`
such that for all `n`, `T_M(n) ≤ n^k + k`.”

**Ambiguity, resolved and flagged.** Cook does not specify the domain of
`k`. We take `k ∈ ℕ` including `0`. In Lean (and in Mathlib) one has
`0 ^ 0 = 1`, so the bound at `n = 0`, `k = 0` is `1`.
-/
def RunsInPolynomialTime (M : TuringMachine σ) : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)

/-! ### Classes of languages (Cook, §1; paper item 1.4) -/

/-- A language over `Σ` is a subset of `Σ*`.

Cook, §1: “Let `Σ` be a finite alphabet (that is, a finite nonempty set)
with at least two elements, and let `Σ*` be the set of finite strings
over `Σ`. Then a language over `Σ` is a subset `L` of `Σ*`.”

The “at least two elements” hypothesis is used in the problem statement
`PeqNP`, not in the definition of a language. -/
abbrev Language (σ : Type) := Set (List σ)

/--
The class `P` of languages over a fixed alphabet `Σ`.

Cook, §1: “Now we define the class `P` of languages by
`P = { L | L = L(M) for some Turing machine M that runs in polynomial time }`.”
-/
def P (σ : Type) [DecidableEq σ] [Fintype σ] : Set (Language σ) :=
  {L | ∃ M : TuringMachine σ, RunsInPolynomialTime M ∧ acceptedLanguage M = L}

/-- Membership of a language in `P`. -/
def InP {σ : Type} [DecidableEq σ] [Fintype σ] (L : Language σ) : Prop :=
  L ∈ P σ

/-- Combined alphabet `Σ ∪ Σ₁ ∪ {#}` of a checking-relation language `L_R`.

Cook, §1: “We associate with each such relation `R` a language `L_R` over
`Σ ∪ Σ₁ ∪ {#}` defined by `L_R = { w#y | R(w, y) }` where the symbol `#`
is not in `Σ`.”

**Ambiguity, resolved and flagged.** Cook requires `# ∉ Σ`, but does not
say whether `#` may lie in `Σ₁`. To keep the decomposition of a string
`w#y` unique, we take `#` to be a fresh official constructor, hence not
in `Σ` and not in `Σ₁`.
-/
inductive CheckAlpha (σ σ₁ : Type) where
  | inl : σ → CheckAlpha σ σ₁
  | inr : σ₁ → CheckAlpha σ σ₁
  | sep
  deriving DecidableEq

instance {σ σ₁ : Type} [Fintype σ] [Fintype σ₁] : Fintype (CheckAlpha σ σ₁) :=
  Fintype.ofEquiv _ {
    toFun := fun x : σ ⊕ σ₁ ⊕ Unit =>
      match x with
      | .inl s => .inl s
      | .inr (.inl t) => .inr t
      | .inr (.inr _) => .sep
    invFun := fun
      | .inl s => .inl s
      | .inr t => .inr (.inl t)
      | .sep => .inr (.inr ())
    left_inv := by
      intro x
      cases x with
      | inl _ => rfl
      | inr y =>
          cases y with
          | inl _ => rfl
          | inr u => cases u; rfl
    right_inv := by
      intro x
      cases x <;> rfl
  }

/-- The string `w#y` over `Σ ∪ Σ₁ ∪ {#}`. -/
def checkWord {σ σ₁ : Type} (w : List σ) (y : List σ₁) : List (CheckAlpha σ σ₁) :=
  w.map CheckAlpha.inl ++ [CheckAlpha.sep] ++ y.map CheckAlpha.inr

/--
The language `L_R` of a checking relation.

Cook, §1: “`L_R = { w#y | R(w, y) }`.”
-/
def checkingLanguage {σ σ₁ : Type} (R : List σ → List σ₁ → Prop) :
    Language (CheckAlpha σ σ₁) :=
  {z | ∃ w y, z = checkWord w y ∧ R w y}

/--
A polynomial-time checking relation.

Cook, §1: “a checking relation, which is simply a binary relation
`R ⊆ Σ* × Σ₁*` for some finite alphabets `Σ` and `Σ₁`.”
“We say that `R` is polynomial-time iff `L_R ∈ P`.”
-/
def IsPolynomialTimeCheckingRelation {σ : Type} [DecidableEq σ] [Fintype σ]
    {σ₁ : Type} [DecidableEq σ₁] [Fintype σ₁]
    (R : List σ → List σ₁ → Prop) : Prop :=
  InP (checkingLanguage R)

/--
The class `NP` of languages over a fixed alphabet `Σ`.

Cook, §1: “Now we define the class `NP` of languages by the condition that
a language `L` over `Σ` is in `NP` iff there is `k ∈ ℕ` and a polynomial-time
checking relation `R` such that for all `w ∈ Σ*`,
`w ∈ L ⇔ ∃ y (|y| ≤ |w|^k and R(w, y))`,
where `|w|` and `|y|` denote the lengths of `w` and `y`, respectively.”
-/
def NP (σ : Type) [DecidableEq σ] [Fintype σ] : Set (Language σ) :=
  {L | ∃ (k : ℕ) (σ₁ : Type) (_ : DecidableEq σ₁) (_ : Fintype σ₁)
      (R : List σ → List σ₁ → Prop),
    IsPolynomialTimeCheckingRelation R ∧
      ∀ w : List σ, w ∈ L ↔ ∃ y : List σ₁, y.length ≤ w.length ^ k ∧ R w y}

/-- Membership of a language in `NP`. -/
def InNP {σ : Type} [DecidableEq σ] [Fintype σ] (L : Language σ) : Prop :=
  L ∈ NP σ

/-! ### The problem (Cook, §1; paper item 1.5) -/

/--
The official Clay problem statement, for every finite alphabet of size at
least 2: does `P = NP`?

Cook, §1: “Problem Statement. Does `P = NP`?
It is easy to see that the answer is independent of the size of the
alphabet `Σ` (we assume `|Σ| ≥ 2`), since strings over an alphabet of any
fixed size can be efficiently coded by strings over a binary alphabet.
(For `|Σ| = 1` the problem is still open, although it is possible that
`P = NP` in this case but not in the general case.)”

We therefore state `PeqNP` as equality of the two classes on every finite
alphabet with at least two symbols, and not on unary alphabets.

**Ambiguity, resolved and flagged.** Cook defines `P` and `NP` as classes
of languages, each language carrying its own alphabet. A single untyped
set-equality `P = NP` is therefore not a well-typed Lean proposition
without a parameter. The statement below is the natural dependent form,
and is the same form as `Millennium.ClayPVersusNP.Formulations.ClassEquality`.
-/
def PeqNP : Prop :=
  ∀ (σ : Type) [DecidableEq σ] [Fintype σ],
    1 < Fintype.card σ → P σ = NP σ

end Env
