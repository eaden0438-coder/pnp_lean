/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Equiv.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Problems.SAT

/-!
# Machine codes and the Lean predicates behind σ_SAT

This file fixes the encoding of cslib multi-tape descriptions (`Desc`) and of
binary inputs as natural numbers, and the Lean-level predicates

* `acceptsWithin e x t`: the machine with code `e` accepts the decoded
  bit-string of `x` within `t` steps, in the sense of
  `Turing.MultiTapeTM.Universal.universal` (already bridged to official TM2);
* `SatNat x`: the decoded bit-string of `x` is `encCNF φ` for a satisfiable
  `φ` (malformed codes and non-`encCNF` words are rejected);
* `inputLen x`: the length of the decoded bit-string, or `0` if `x` is not
  a code of a `List Bool`.

The first-order formulas and the sentence `σ_SAT` are built from these in
`PCNPStep2/SigmaSAT.lean`, once the predicates are shown computable.
-/

open Encodable
open Turing.MultiTapeTM
open Turing.MultiTapeTM.Universal
open Cslib.Complexity
open Cslib.Logic.PL

namespace PCNPStep2

/-! ### Primcodable instances for descriptions -/

/-- Standard bijection `SignType ≃ Fin 3`. -/
def signTypeEquivFin : SignType ≃ Fin 3 where
  toFun
    | .zero => 0
    | .neg => 1
    | .pos => 2
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .neg
    | ⟨2, _⟩ => .pos
  left_inv s := by cases s <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

instance : Primcodable SignType := Primcodable.ofEquiv (Fin 3) signTypeEquivFin

instance : Primcodable ℤ := Primcodable.ofEquiv ℕ Equiv.intEquivNat

/-- Components of a transition key. -/
def keyEquiv : Key ≃ ℕ × Option ℕ × List (Option ℕ) where
  toFun k := (k.state, k.input, k.work)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

instance : Primcodable Key := Primcodable.ofEquiv _ keyEquiv

/-- Components of a transition action. -/
def actEquiv : Act ≃ SignType × List (Option (Option ℕ) × SignType) × Option ℕ × Option ℕ where
  toFun a := (a.inputTape, a.workTapes, a.output, a.state)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

instance : Primcodable Act := Primcodable.ofEquiv _ actEquiv

/-- Components of a machine description. -/
def descEquiv : Desc ≃ ℕ × ℕ × List (Key × Act) where
  toFun d := (d.tapes, d.q₀, d.table)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

instance : Primcodable Desc := Primcodable.ofEquiv _ descEquiv

/-- Components of a simulated work tape. -/
def tapeEquiv : Tape ≃ ℤ × List (Option ℕ) × List (Option ℕ) where
  toFun t := (t.head, t.left, t.right)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

instance : Primcodable Tape := Primcodable.ofEquiv _ tapeEquiv

/-- Components of a simulated configuration. -/
def scfgEquiv : SCfg ≃ Option ℕ × ℕ × List Tape where
  toFun c := (c.state, c.inputPos, c.workTapes)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

instance : Primcodable SCfg := Primcodable.ofEquiv _ scfgEquiv

/-! ### Decoders for SAT instances -/

/-- Total decoder for `encCNF`. On a well-formed encoding it recovers the CNF;
on a malformed word it still returns some formula, whose encoding need not be
the original word. -/
def decCNF : Decoder encCNF :=
  Decoder.list (Decoder.list (Decoder.pair Decoder.nat Decoder.bool))

/-- A word is a genuine `encCNF`-code just when encoding the total decode
recovers it. -/
def isEncCNF (w : List Bool) : Prop := encCNF (decCNF.decode w) = w

@[simp] theorem isEncCNF_encCNF (φ : CNF ℕ) : isEncCNF (encCNF φ) := by
  simp [isEncCNF, decCNF.decode_enc]

theorem isEncCNF_iff {w : List Bool} : isEncCNF w ↔ ∃ φ : CNF ℕ, encCNF φ = w := by
  constructor
  · intro h
    exact ⟨decCNF.decode w, h⟩
  · rintro ⟨φ, rfl⟩
    exact isEncCNF_encCNF φ

/-- Satisfiability of a binary word, as `encCNF`/`SAT` treat it: the word is
the encoding of a satisfiable CNF. Malformed words and words outside the
image of `encCNF` are not satisfiable. -/
def satBits (w : List Bool) : Prop :=
  isEncCNF w ∧ (decCNF.decode w).Satisfiable

theorem satBits_iff {w : List Bool} :
    satBits w ↔ ∃ φ : CNF ℕ, encCNF φ = w ∧ φ.Satisfiable := by
  constructor
  · intro ⟨hw, hsat⟩
    exact ⟨decCNF.decode w, hw, hsat⟩
  · rintro ⟨φ, rfl, hsat⟩
    exact ⟨isEncCNF_encCNF φ, by simpa [decCNF.decode_enc] using hsat⟩

theorem satBits_encCNF {φ : CNF ℕ} : satBits (encCNF φ) ↔ φ.Satisfiable := by
  constructor
  · intro h
    rcases (satBits_iff.mp h) with ⟨ψ, henc, hsat⟩
    exact (encCNF.injective henc ▸ hsat)
  · intro hsat
    exact satBits_iff.mpr ⟨φ, rfl, hsat⟩

/-! ### Gödel numbers of bit-strings and machines -/

/-- Length of the decoded bit-string, or `0` if `x` is not a `List Bool` code.
On a code of `encCNF φ` this is `(encCNF φ).length`, the length used by
cslib `P`/`DTIME`. -/
def inputLen (x : ℕ) : ℕ :=
  match decode (α := List Bool) x with
  | some w => w.length
  | none => 0

theorem inputLen_encode (w : List Bool) : inputLen (encode w) = w.length := by
  simp [inputLen, Encodable.encodek]

theorem inputLen_encCNF (φ : CNF ℕ) : inputLen (encode (encCNF φ)) = (encCNF φ).length :=
  inputLen_encode _

/-- The machine with Gödel number `e` accepts the decoded bit-string of `x`
within `t` steps of `universal`. Malformed machine codes or input codes are
not accepted. Acceptance means the simulation has halted and the output is
the single symbol `eBit true`. -/
def acceptsWithin (e x t : ℕ) : Prop :=
  match decode (α := Desc) e, decode (α := List Bool) x with
  | some d, some w =>
    universal (d, w.map Turing.MultiTapeTM.Universal.eBit, t) =
      ([Turing.MultiTapeTM.Universal.eBit true], true)
  | _, _ => False

theorem acceptsWithin_encode (d : Desc) (w : List Bool) (t : ℕ) :
    acceptsWithin (encode d) (encode w) t ↔
      universal (d, w.map Turing.MultiTapeTM.Universal.eBit, t) =
        ([Turing.MultiTapeTM.Universal.eBit true], true) := by
  simp [acceptsWithin, Encodable.encodek]

/-- Satisfiability of a Gödel number of a bit-string. Malformed numbers are
not satisfiable. -/
def SatNat (x : ℕ) : Prop :=
  match decode (α := List Bool) x with
  | some w => satBits w
  | none => False

theorem SatNat_encode (w : List Bool) : SatNat (encode w) ↔ satBits w := by
  simp [SatNat, Encodable.encodek]

theorem SatNat_encCNF (φ : CNF ℕ) : SatNat (encode (encCNF φ)) ↔ φ.Satisfiable := by
  rw [SatNat_encode, satBits_encCNF]

/-- The polynomial clock used in `σ_SAT`: `|x|^k + k`. -/
def polyBound (x k : ℕ) : ℕ := inputLen x ^ k + k

theorem polyBound_encCNF (φ : CNF ℕ) (k : ℕ) :
    polyBound (encode (encCNF φ)) k = (encCNF φ).length ^ k + k := by
  simp [polyBound, inputLen_encCNF]

end PCNPStep2
