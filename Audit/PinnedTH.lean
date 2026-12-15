import Audit.PinnedNat

/-! # a non-degenerate diagonal sentence `ρDiagTH` / `σOfTH` (audit-local)

`ρDiag` / `ρDiagPinned` are kept unchanged. Their ℕ-truth rests only on the ill-formed input 7.

`ρDiagTH` diagonalises only on legitimate bit strings. An input `x` must decode as a bit string `w`;
the machine code is read as `#true(w)` and the clock exponent as `#false(w)`:

  `DiagTH x :↔ ∃ w, decode x = some w ∧ ¬ acceptsWithin (#true w) x (polyBound x (#false w))`.

This is the standard (machine, exponent) diagonal. On ill-formed inputs both sides of every
`acceptsWithin e x t ↔ ρDiagTH x` are false (`illformed_agree`), so no counterexample can ever be an
ill-formed input. -/

set_option linter.all false

open Nat.ArithPart₁ (Code)
open Nat Matrix Encodable
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Semiformula

namespace PCNPStep2.Pin

/-- The non-degenerate diagonal predicate (bit strings only). -/
def DiagTHP (x : ℕ) : Prop :=
  ∃ w : List Bool, decode (α := List Bool) x = some w ∧
    ¬ acceptsWithin (w.count true) x (polyBound x (w.count false))

namespace Ex

/-- `CntE (n, x)` = sum of the first `n` element codes of list `x` (= number of `true`s). -/
def CntE : Ex 2 := prec zero (add (var 1) (nth (var 2) (var 0)))

theorem CntE_eval (w : List Bool) : ∀ n, n ≤ w.length →
    CntE.eval ![n, encode w] = (w.take n).count true
  | 0, _ => by simp [CntE, eval]
  | n + 1, h => by
    have ih := CntE_eval w n (by omega)
    have hs : CntE.eval ![n + 1, encode w] =
        CntE.eval ![n, encode w] + hdN (cur (encode w) n) := by
      simp [CntE, eval]
    rw [hs, ih, nth_enc w n (by omega), List.take_succ, List.count_append]
    simp [List.getElem?_eq_getElem (show n < w.length by omega)]
    cases w[n] <;> rfl

/-- `PowE (k, b) = b ^ k`. -/
def PowE : Ex 2 := prec one (mul (var 1) (var 2))

theorem PowE_eval (b : ℕ) : ∀ k, PowE.eval ![k, b] = b ^ k
  | 0 => by simp [PowE, eval]
  | k + 1 => by
    have ih := PowE_eval b k
    have hs : PowE.eval ![k + 1, b] = PowE.eval ![k, b] * b := by
      simp [PowE, eval]
    rw [hs, ih, pow_succ]

/-- `polyBound x k` as an expression. -/
def PolyE {n} (x k : Ex n) : Ex n := add (app2 PowE k (mul (app1 OkBoolE x) (len x))) k

theorem okBool_len (x : ℕ) : (if okP x then 1 else 0) * Lf x = inputLen x := by
  rw [inputLen_eq]; split <;> simp

@[simp] theorem eval_PolyE {n} (x k : Ex n) (v) : (PolyE x k).eval v = polyBound (x.eval v) (k.eval v) := by
  simp only [PolyE, eval, eval_app2, eval_app1, eval_len, OkBoolE_eval, PowE_eval, okBool_len, polyBound]

/-- The characteristic program of `DiagTHP`. -/
def DiagE : Ex 1 :=
  mul (app1 OkBoolE (var 0))
    (letE (sub one (app3 AccE (var 0) (var 1) (PolyE (var 1) (sub (len (var 1)) (var 0)))))
      (app2 CntE (len (var 0)) (var 0)))

theorem count_false_eq (w : List Bool) : w.length - w.count true = w.count false := by
  induction w with
  | nil => rfl
  | cons b l ih =>
    have := List.count_le_length (a := true) (l := l)
    cases b <;> simp [List.count_cons] <;> omega

theorem DiagTHP_encode (w : List Bool) :
    DiagTHP (encode w) ↔ ¬ acceptsWithin (w.count true) (encode w) (polyBound (encode w) (w.count false)) := by
  constructor
  · rintro ⟨w', hw', h⟩
    rw [encodek] at hw'; cases hw'; exact h
  · intro h; exact ⟨w, encodek w, h⟩

theorem DiagTHP_none (x : ℕ) (h : decode (α := List Bool) x = none) : ¬ DiagTHP x := by
  rintro ⟨w, hw, -⟩; rw [h] at hw; cases hw

open Classical in
theorem DiagE_eval (x : ℕ) : DiagE.eval ![x] = if DiagTHP x then 1 else 0 := by
  simp only [DiagE, eval, eval_app1, eval_letE, eval_app3, eval_app2, eval_len, eval_PolyE, OkBoolE_eval,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  cases hw : decode (α := List Bool) x with
  | none =>
    have hok : ¬ okP x := fun h => by have := (isSome_listBool x).mpr h; rw [hw] at this; cases this
    rw [if_neg hok, if_neg (DiagTHP_none x hw)]; simp
  | some w =>
    have hx : encode w = x := decEnc_list decEnc_bool x w hw
    subst hx
    have hok : okP (encode w) := (isSome_listBool _).mp (by rw [hw]; rfl)
    rw [if_pos hok, Lf_enc, CntE_eval w _ le_rfl, List.take_length, count_false_eq, AccE_eval,
      acceptsChar_ofFn, one_mul]
    by_cases hc : acceptsWithinCheck (w.count true) (encode w) (polyBound (encode w) (w.count false))
    · have ha := (acceptsWithinCheck_eq_true_iff _ _ _).mp hc
      rw [hc, if_neg (fun h => ((DiagTHP_encode w).mp h) ha)]; rfl
    · have ha : ¬ acceptsWithin _ _ _ := fun h => hc ((acceptsWithinCheck_eq_true_iff _ _ _).mpr h)
      simp only [Bool.not_eq_true] at hc
      rw [hc, if_pos ((DiagTHP_encode w).mpr ha)]; rfl

end Ex

/-- The explicit pinned code of the diagonal's characteristic function. -/
def c_diagTH : Code 1 := Ex.DiagE.code

def diagTHChar (v : List.Vector ℕ 1) : ℕ := Ex.DiagE.eval ![v.get 0]

theorem c_diagTH_eval : c_diagTH.eval (fun v => Part.some (diagTHChar v)) := by
  have h : Tot c_diagTH (fun v => Ex.DiagE.eval ![v 0]) :=
    (Ex.tot_code Ex.DiagE).of_eq fun v => by
      have hv : v = ![v 0] := by funext i; fin_cases i; rfl
      rw [← hv]
  exact h

/-- **The non-degenerate diagonal formula.** -/
def ρDiagTH : ArithmeticSemisentence 1 := (code c_diagTH : ArithmeticSemisentence 2) /[‘1’, #0]

/-- **The non-degenerate endpoint**: same `σOfPinned` shape, diagonal predicate `ρDiagTH`. -/
def σOfTH : ArithmeticSentence := σOfPinned ρDiagTH

theorem ρDiagTH_sigma1_graph :
    FFL.FirstOrder.Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 (code c_diagTH : ArithmeticSemisentence 2) :=
  code_sigma_one c_diagTH

theorem ρDiagTH_spec (x : ℕ) : ρDiagTH.Evalb ![x] ↔ DiagTHP x := by
  have hg : ρDiagTH.Evalb ![x] ↔ (code c_diagTH : ArithmeticSemisentence 2).Evalb (1 :> ![x]) := by
    simp [ρDiagTH, Semiformula.eval_substs]
  rw [hg, models_code c_diagTH_eval 1 ![x]]
  classical
  simp only [diagTHChar, List.Vector.get_ofFn]
  have : Ex.DiagE.eval ![![x] 0] = if DiagTHP x then 1 else 0 := by simpa using Ex.DiagE_eval x
  rw [this]; split <;> simp_all

/-! ### Non-degeneracy: ill-formed inputs are never counterexamples -/

theorem illformed_agree (x : ℕ) (hx : decode (α := List Bool) x = none) (e t : ℕ) :
    acceptsWithin e x t ↔ ρDiagTH.Evalb ![x] := by
  rw [ρDiagTH_spec]
  have h1 : ¬ acceptsWithin e x t := by
    unfold acceptsWithin; rw [hx]; cases decode (α := Turing.MultiTapeTM.Universal.Desc) e <;> simp
  exact iff_of_false h1 (Ex.DiagTHP_none x hx)

/-- Every counterexample to "`(e, k)` decides `ρDiagTH`" is a well-formed bit string. -/
theorem counterexample_wellformed (e k x : ℕ)
    (h : ¬ (acceptsWithin e x (polyBound x k) ↔ ρDiagTH.Evalb ![x])) :
    (decode (α := List Bool) x).isSome := by
  cases hx : decode (α := List Bool) x with
  | none => exact absurd (illformed_agree x hx e _) h
  | some _ => rfl

/-! ### The diagonal witness and the ℕ theorem -/

/-- The diagonal input for `(e, k)`: the bit string `true^e false^k`. -/
def diagInput (e k : ℕ) : List Bool := List.replicate e true ++ List.replicate k false

theorem diagInput_count (e k : ℕ) :
    (diagInput e k).count true = e ∧ (diagInput e k).count false = k := by
  simp [diagInput, List.count_replicate]

/-- At the legitimate bit string `true^e false^k`, `ρDiagTH` is the negation of `e`'s own
`|x|^k+k`-clocked acceptance. -/
theorem ρDiagTH_diagInput (e k : ℕ) :
    ρDiagTH.Evalb ![encode (diagInput e k)] ↔
      ¬ acceptsWithin e (encode (diagInput e k)) (polyBound (encode (diagInput e k)) k) := by
  rw [ρDiagTH_spec, Ex.DiagTHP_encode, (diagInput_count e k).1, (diagInput_count e k).2]

theorem diagInput_wellformed (e k : ℕ) :
    decode (α := List Bool) (encode (diagInput e k)) = some (diagInput e k) := encodek _

theorem not_decides_ρDiagTH :
    ¬ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ ρDiagTH.Evalb ![x] := by
  rintro ⟨e, k, h⟩
  have := (h (encode (diagInput e k))).trans (ρDiagTH_diagInput e k)
  exact iff_not_self this

theorem nat_not_models_σOfTH : ¬ ℕ↓[ℒₒᵣ] ⊧ σOfTH := by
  rw [σOfTH, models_σOfPinned]; exact not_decides_ρDiagTH

/-- **ℕ ⊧ ∼σOfTH**, by the (machine, exponent) diagonal on well-formed bit strings. -/
theorem nat_models_not_σOfTH : ℕ↓[ℒₒᵣ] ⊧ ∼σOfTH := by
  have := nat_not_models_σOfTH
  rw [models_iff] at this ⊢
  simpa using this

end PCNPStep2.Pin
