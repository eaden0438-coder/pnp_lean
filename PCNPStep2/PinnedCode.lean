import PCNPStep2.SigmaSATChar

/-! # explicit (pinned) `ArithPart₁.Code` terms, no `Classical.epsilon`

Every code here is an explicit data term built from
zero/one/add/mul/proj/equal/lt/comp/rfind, by recursion on the program.
`Tot c f` says that `c` computes the total function `f`. -/

set_option linter.all false

open Nat.ArithPart₁ (Code)
open Nat

namespace PCNPStep2.Pin

def Tot {n} (c : Code n) (f : (Fin n → ℕ) → ℕ) : Prop :=
  c.eval (fun v => Part.some (f v.get))

theorem Tot.of_eq {n} {c : Code n} {f g : (Fin n → ℕ) → ℕ} (h : Tot c f) (H : ∀ v, f v = g v) :
    Tot c g := by
  have : f = g := funext H
  subst this; exact h

theorem eval_congr {n} {c : Code n} {F G : List.Vector ℕ n →. ℕ} (h : c.eval F) (e : ∀ v, F v = G v) :
    c.eval G := by
  have : F = G := funext e
  subst this; exact h

theorem tot_zero (n) : Tot (Code.zero n) (fun _ => 0) := Code.eval.zero
theorem tot_one (n) : Tot (Code.one n) (fun _ => 1) := Code.eval.one
theorem tot_add {n} (i j : Fin n) : Tot (Code.add i j) (fun v => v i + v j) := Code.eval.add i j
theorem tot_mul {n} (i j : Fin n) : Tot (Code.mul i j) (fun v => v i * v j) := Code.eval.mul i j
theorem tot_proj {n} (i : Fin n) : Tot (Code.proj i) (fun v => v i) := Code.eval.proj i
theorem tot_equal {n} (i j : Fin n) : Tot (Code.equal i j) (fun v => isEqNat (v i) (v j)) :=
  Code.eval.equal i j
theorem tot_lt {n} (i j : Fin n) : Tot (Code.lt i j) (fun v => isLtNat (v i) (v j)) :=
  Code.eval.lt i j

theorem tot_comp {m n} {c : Code n} {d : Fin n → Code m} {f : (Fin n → ℕ) → ℕ}
    {g : Fin n → (Fin m → ℕ) → ℕ} (hc : Tot c f) (hd : ∀ i, Tot (d i) (g i)) :
    Tot (c.comp d) (fun v => f (fun i => g i v)) := by
  refine eval_congr (Code.eval.comp c d _ _ hc hd) fun v => ?_
  simp [Vector.mOfFn_part_some]
  congr 1; funext i; simp

/-- Minimisation of a total function with a root everywhere. -/
theorem tot_rfind {n} {c : Code (n + 1)} {f : (Fin (n + 1) → ℕ) → ℕ} (hc : Tot c f)
    (hex : ∀ v : Fin n → ℕ, ∃ y, f (Matrix.vecCons y v) = 0) :
    Tot c.rfind (fun v => Nat.find (hex v)) := by
  refine eval_congr (Code.eval.rfind c _ hc) fun v => ?_
  refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_, ?_⟩)
  · simpa [List.Vector.cons_get] using Nat.find_spec (hex v.get)
  · intro m hm
    simpa [List.Vector.cons_get] using Nat.find_min (hex v.get) hm

/-- Characterising lemma for `tot_rfind`. -/
theorem tot_rfind' {n} {c : Code (n + 1)} {f : (Fin (n + 1) → ℕ) → ℕ} (hc : Tot c f)
    (F : (Fin n → ℕ) → ℕ) (h0 : ∀ v, f (Matrix.vecCons (F v) v) = 0)
    (h1 : ∀ v, ∀ m < F v, f (Matrix.vecCons m v) ≠ 0) : Tot c.rfind F :=
  (tot_rfind hc (fun v => ⟨F v, h0 v⟩)).of_eq fun v => by
    rw [Nat.find_eq_iff]; exact ⟨h0 v, fun m hm => h1 v m hm⟩

/-! ### Derived combinators -/

def comp1 {n} (c : Code 1) (d : Code n) : Code n := c.comp ![d]
def comp2 {n} (c : Code 2) (d e : Code n) : Code n := c.comp ![d, e]
def comp3 {n} (c : Code 3) (d e f : Code n) : Code n := c.comp ![d, e, f]

theorem tot_comp1 {n} {c : Code 1} {d : Code n} {f : ℕ → ℕ} {g}
    (hc : Tot c (fun v => f (v 0))) (hd : Tot d g) : Tot (comp1 c d) (fun v => f (g v)) :=
  (tot_comp hc (g := ![g]) (fun i => by fin_cases i; simpa using hd)).of_eq fun v => by simp

theorem tot_comp2 {n} {c : Code 2} {d e : Code n} {f : ℕ → ℕ → ℕ} {g h}
    (hc : Tot c (fun v => f (v 0) (v 1))) (hd : Tot d g) (he : Tot e h) :
    Tot (comp2 c d e) (fun v => f (g v) (h v)) :=
  (tot_comp hc (g := ![g, h]) (fun i => by fin_cases i <;> simpa)).of_eq fun v => by simp

theorem tot_comp3 {n} {c : Code 3} {d e k : Code n} {f : ℕ → ℕ → ℕ → ℕ} {g h l}
    (hc : Tot c (fun v => f (v 0) (v 1) (v 2))) (hd : Tot d g) (he : Tot e h) (hk : Tot k l) :
    Tot (comp3 c d e k) (fun v => f (g v) (h v) (l v)) :=
  (tot_comp hc (g := ![g, h, l]) (fun i => by fin_cases i <;> simpa)).of_eq fun v => by simp

def cAdd {n} (d e : Code n) : Code n := comp2 (Code.add 0 1) d e
def cMul {n} (d e : Code n) : Code n := comp2 (Code.mul 0 1) d e
def cEq {n} (d e : Code n) : Code n := comp2 (Code.equal 0 1) d e
def cLt {n} (d e : Code n) : Code n := comp2 (Code.lt 0 1) d e

theorem tot_cAdd {n} {d e : Code n} {g h} (hd : Tot d g) (he : Tot e h) :
    Tot (cAdd d e) (fun v => g v + h v) := tot_comp2 (f := (· + ·)) (tot_add 0 1) hd he
theorem tot_cMul {n} {d e : Code n} {g h} (hd : Tot d g) (he : Tot e h) :
    Tot (cMul d e) (fun v => g v * h v) := tot_comp2 (f := (· * ·)) (tot_mul 0 1) hd he
theorem tot_cEq {n} {d e : Code n} {g h} (hd : Tot d g) (he : Tot e h) :
    Tot (cEq d e) (fun v => isEqNat (g v) (h v)) := tot_comp2 (f := isEqNat) (tot_equal 0 1) hd he
theorem tot_cLt {n} {d e : Code n} {g h} (hd : Tot d g) (he : Tot e h) :
    Tot (cLt d e) (fun v => isLtNat (g v) (h v)) := tot_comp2 (f := isLtNat) (tot_lt 0 1) hd he

/-- Numeral constants. -/
def cConst (n : ℕ) : ℕ → Code n
  | 0 => Code.zero n
  | m + 1 => cAdd (cConst n m) (Code.one n)

theorem tot_cConst (n m : ℕ) : Tot (cConst n m) (fun _ => m) := by
  induction m with
  | zero => exact tot_zero n
  | succ m ih => exact tot_cAdd ih (tot_one n)

/-- `if a = 0 then b else c`. -/
def cIfz {n} (a b c : Code n) : Code n :=
  cAdd (cMul (cEq a (Code.zero n)) b) (cMul (cLt (Code.zero n) a) c)

theorem tot_cIfz {n} {a b c : Code n} {fa fb fc} (ha : Tot a fa) (hb : Tot b fb) (hc : Tot c fc) :
    Tot (cIfz a b c) (fun v => if fa v = 0 then fb v else fc v) :=
  (tot_cAdd (tot_cMul (tot_cEq ha (tot_zero n)) hb) (tot_cMul (tot_cLt (tot_zero n) ha) hc)).of_eq
    fun v => by
      by_cases h : fa v = 0 <;> simp [h, isEqNat, isLtNat, Nat.pos_of_ne_zero]

/-! ### Lifting and arithmetic -/

/-- Lift a code past one new leading variable. -/
def lift {n} (d : Code n) : Code (n + 1) := d.comp (fun i => Code.proj i.succ)

theorem tot_lift {n} {d : Code n} {g} (hd : Tot d g) :
    Tot (lift d) (fun v => g (Matrix.vecTail v)) :=
  (tot_comp hd (fun i => tot_proj i.succ)).of_eq fun v => rfl

/-- `a - b`. -/
def cSub {n} (a b : Code n) : Code n :=
  (cLt (cAdd (Code.proj 0) (lift b)) (lift a)).rfind

theorem tot_cSub {n} {a b : Code n} {fa fb} (ha : Tot a fa) (hb : Tot b fb) :
    Tot (cSub a b) (fun v => fa v - fb v) := by
  refine tot_rfind' (tot_cLt (tot_cAdd (tot_proj 0) (tot_lift hb)) (tot_lift ha)) _ ?_ ?_
  · intro v; simp [isLtNat]; omega
  · intro v m hm; simp [isLtNat]; omega

/-- `isEqNat x 0` as a "not" on 0/1-values. -/
def cNot {n} (a : Code n) : Code n := cEq a (Code.zero n)

theorem tot_cNot {n} {a : Code n} {fa} (ha : Tot a fa) :
    Tot (cNot a) (fun v => isEqNat (fa v) 0) := tot_cEq ha (tot_zero n)

/-- `Nat.sqrt a`: least `y` with `a < (y+1)*(y+1)`. -/
def cSqrt {n} (a : Code n) : Code n :=
  (cNot (cLt (lift a) (cMul (cAdd (Code.proj 0) (Code.one _)) (cAdd (Code.proj 0) (Code.one _))))).rfind

theorem tot_cSqrt {n} {a : Code n} {fa} (ha : Tot a fa) :
    Tot (cSqrt a) (fun v => Nat.sqrt (fa v)) := by
  refine tot_rfind' (tot_cNot (tot_cLt (tot_lift ha)
    (tot_cMul (tot_cAdd (tot_proj 0) (tot_one _)) (tot_cAdd (tot_proj 0) (tot_one _))))) _ ?_ ?_
  · intro v; simp [isLtNat, isEqNat, Nat.lt_succ_sqrt]
  · intro v m hm
    have : (m + 1) * (m + 1) ≤ fa v := Nat.le_sqrt.mp hm
    simp [isLtNat, isEqNat]; omega

/-- `a / (d + 1)`: least `q` with `a < (q+1)*(d+1)`. -/
def cDivS {n} (a d : Code n) : Code n :=
  (cNot (cLt (lift a) (cMul (cAdd (Code.proj 0) (Code.one _)) (cAdd (lift d) (Code.one _))))).rfind

theorem tot_cDivS {n} {a d : Code n} {fa fd} (ha : Tot a fa) (hd : Tot d fd) :
    Tot (cDivS a d) (fun v => fa v / (fd v + 1)) := by
  refine tot_rfind' (tot_cNot (tot_cLt (tot_lift ha)
    (tot_cMul (tot_cAdd (tot_proj 0) (tot_one _)) (tot_cAdd (tot_lift hd) (tot_one _))))) _ ?_ ?_
  · intro v
    have := Nat.lt_div_mul_add (a := fa v) (b := fd v + 1) (by omega)
    simp [isLtNat, isEqNat]
    nlinarith [this]
  · intro v m hm
    have h1 : (m + 1) * (fd v + 1) ≤ fa v / (fd v + 1) * (fd v + 1) :=
      Nat.mul_le_mul_right _ hm
    have h2 := Nat.div_mul_le_self (fa v) (fd v + 1)
    simp [isLtNat, isEqNat]; omega

/-- `a % (d + 1)`. -/
def cModS {n} (a d : Code n) : Code n := cSub a (cMul (cDivS a d) (cAdd d (Code.one _)))

theorem tot_cModS {n} {a d : Code n} {fa fd} (ha : Tot a fa) (hd : Tot d fd) :
    Tot (cModS a d) (fun v => fa v % (fd v + 1)) :=
  (tot_cSub ha (tot_cMul (tot_cDivS ha hd) (tot_cAdd hd (tot_one _)))).of_eq fun v => by
    rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm]

def cUnpair1 {n} (a : Code n) : Code n :=
  cIfz (cLt (cSub a (cMul (cSqrt a) (cSqrt a))) (cSqrt a)) (cSqrt a) (cSub a (cMul (cSqrt a) (cSqrt a)))

def cUnpair2 {n} (a : Code n) : Code n :=
  cIfz (cLt (cSub a (cMul (cSqrt a) (cSqrt a))) (cSqrt a))
    (cSub (cSub a (cMul (cSqrt a) (cSqrt a))) (cSqrt a)) (cSqrt a)

theorem tot_cUnpair1 {n} {a : Code n} {fa} (ha : Tot a fa) :
    Tot (cUnpair1 a) (fun v => (Nat.unpair (fa v)).1) := by
  have hs := tot_cSqrt ha
  have hd := tot_cSub ha (tot_cMul hs hs)
  refine (tot_cIfz (tot_cLt hd hs) hs hd).of_eq fun v => ?_
  simp only [Nat.unpair, isLtNat]
  split_ifs <;> simp_all

theorem tot_cUnpair2 {n} {a : Code n} {fa} (ha : Tot a fa) :
    Tot (cUnpair2 a) (fun v => (Nat.unpair (fa v)).2) := by
  have hs := tot_cSqrt ha
  have hd := tot_cSub ha (tot_cMul hs hs)
  refine (tot_cIfz (tot_cLt hd hs) (tot_cSub hd hs) hs).of_eq fun v => ?_
  simp only [Nat.unpair, isLtNat]
  split_ifs <;> simp_all

/-- Gödel's β-function `Nat.beta z i`. -/
def cBeta {n} (z i : Code n) : Code n :=
  cModS (cUnpair1 z) (cMul (cAdd i (Code.one _)) (cUnpair2 z))

theorem tot_cBeta {n} {z i : Code n} {fz fi} (hz : Tot z fz) (hi : Tot i fi) :
    Tot (cBeta z i) (fun v => Nat.beta (fz v) (fi v)) :=
  (tot_cModS (tot_cUnpair1 hz) (tot_cMul (tot_cAdd hi (tot_one _)) (tot_cUnpair2 hz))).of_eq
    fun v => rfl

/-! ### Primitive recursion, compiled through the β-function -/

open Matrix in
theorem tot_comp_cc {m n} {c : Code (n + 2)} {d0 d1 : Code m} {ds : Fin n → Code m}
    {f : (Fin (n + 2) → ℕ) → ℕ} {g0 g1} {gs : Fin n → (Fin m → ℕ) → ℕ}
    (hc : Tot c f) (h0 : Tot d0 g0) (h1 : Tot d1 g1) (hs : ∀ j, Tot (ds j) (gs j)) :
    Tot (c.comp (vecCons d0 (vecCons d1 ds)))
      (fun v => f (vecCons (g0 v) (vecCons (g1 v) (fun j => gs j v)))) := by
  refine (tot_comp hc (g := vecCons g0 (vecCons g1 gs))
    (fun i => Fin.cases h0 (Fin.cases h1 hs) i)).of_eq fun v => ?_
  congr 1; funext i; refine Fin.cases rfl (Fin.cases rfl fun _ => rfl) i

/-- The value of primitive recursion. -/
def recF {n} (f : (Fin n → ℕ) → ℕ) (g : (Fin (n + 2) → ℕ) → ℕ) (y : ℕ) (w : Fin n → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f w) (fun i IH => g (Matrix.vecCons i (Matrix.vecCons IH w))) y

@[simp] theorem recF_zero {n} (f : (Fin n → ℕ) → ℕ) (g) (w) : recF f g 0 w = f w := rfl
@[simp] theorem recF_succ {n} (f : (Fin n → ℕ) → ℕ) (g) (y w) :
    recF f g (y + 1) w = g (Matrix.vecCons y (Matrix.vecCons (recF f g y w) w)) := rfl

theorem beta_rec {n} (f : (Fin n → ℕ) → ℕ) (g : (Fin (n + 2) → ℕ) → ℕ) {z y : ℕ} {w}
    (h0 : Nat.beta z 0 = f w)
    (hs : ∀ i < y, Nat.beta z (i + 1) = g (Matrix.vecCons i (Matrix.vecCons (Nat.beta z i) w))) :
    ∀ m ≤ y, Nat.beta z m = recF f g m w := by
  intro m hm
  induction m with
  | zero => simpa using h0
  | succ m ih => rw [hs m (by omega), ih (by omega)]; rfl

theorem beta_rec_exists {n} (f : (Fin n → ℕ) → ℕ) (g : (Fin (n + 2) → ℕ) → ℕ) (y : ℕ) (w) :
    ∃ z, Nat.beta z 0 = f w ∧
      ∀ i < y, Nat.beta z (i + 1) = g (Matrix.vecCons i (Matrix.vecCons (Nat.beta z i) w)) := by
  let l : List ℕ := List.ofFn fun i : Fin (y + 1) => recF f g i w
  have hl : ∀ m ≤ y, Nat.beta (Nat.unbeta l) m = recF f g m w := by
    intro m hm
    have := Nat.beta_unbeta_coe l ⟨m, by simp only [l, List.length_ofFn]; omega⟩
    rw [this]; simp only [l, Fin.getElem_fin, List.getElem_ofFn]
  refine ⟨Nat.unbeta l, by simpa using hl 0 (by omega), fun i hi => ?_⟩
  rw [hl (i + 1) (by omega), hl i (by omega)]; rfl

section prec
open Matrix
variable {n : ℕ}

/-- Mismatch test at index `i` (arity `n+3`: `i, z, y, w`). -/
def badF (g : (Fin (n + 2) → ℕ) → ℕ) (v : Fin (n + 3) → ℕ) : ℕ :=
  isLtNat (v 0) (v 2) *
    isEqNat (Nat.beta (v 1) (v 0 + 1))
      (g (vecCons (v 0) (vecCons (Nat.beta (v 1) (v 0)) (vecTail (vecTail (vecTail v))))))

def cBad (cg : Code (n + 2)) : Code (n + 3) :=
  cMul (cLt (Code.proj 0) (Code.proj 2))
    (cEq (cBeta (Code.proj 1) (cAdd (Code.proj 0) (Code.one _)))
      (cg.comp (vecCons (Code.proj 0) (vecCons (cBeta (Code.proj 1) (Code.proj 0))
        (fun j => Code.proj j.succ.succ.succ)))))

theorem tot_cBad {cg : Code (n + 2)} {g} (hg : Tot cg g) : Tot (cBad cg) (badF g) := by
  refine (tot_cMul (tot_cLt (tot_proj 0) (tot_proj 2))
    (tot_cEq (tot_cBeta (tot_proj 1) (tot_cAdd (tot_proj 0) (tot_one _)))
      (tot_comp_cc hg (tot_proj 0) (tot_cBeta (tot_proj 1) (tot_proj 0))
        (fun j => tot_proj j.succ.succ.succ)))).of_eq fun v => rfl

theorem hexB (g : (Fin (n + 2) → ℕ) → ℕ) (u : Fin (n + 2) → ℕ) :
    ∃ i, badF g (vecCons i u) = 0 := ⟨u 1, by simp [badF, isLtNat]⟩

theorem find_hexB_iff (g : (Fin (n + 2) → ℕ) → ℕ) (u : Fin (n + 2) → ℕ) :
    Nat.find (hexB g u) = u 1 ↔
      ∀ i < u 1, Nat.beta (u 0) (i + 1) =
        g (vecCons i (vecCons (Nat.beta (u 0) i) (vecTail (vecTail u)))) := by
  constructor
  · intro h i hi
    have := Nat.find_min (hexB g u) (h ▸ hi)
    by_contra hne
    exact this (by simp [badF, isLtNat, isEqNat, hi, hne])
  · intro h
    rw [Nat.find_eq_iff]
    refine ⟨by simp [badF, isLtNat], fun m hm => ?_⟩
    simp [badF, isLtNat, isEqNat, hm, h m hm]

/-- Search for a β-code of the recursion sequence (arity `n+2`: `z, y, w`). -/
def GF (f : (Fin n → ℕ) → ℕ) (g : (Fin (n + 2) → ℕ) → ℕ) (u : Fin (n + 2) → ℕ) : ℕ :=
  isEqNat (Nat.beta (u 0) 0) (f (vecTail (vecTail u))) * isEqNat (Nat.find (hexB g u)) (u 1)

def cG (cf : Code n) (cg : Code (n + 2)) : Code (n + 2) :=
  cMul (cEq (cBeta (Code.proj 0) (Code.zero _)) (cf.comp fun j => Code.proj j.succ.succ))
    (cEq (cBad cg).rfind (Code.proj 1))

theorem tot_cG {cf : Code n} {cg : Code (n + 2)} {f g} (hf : Tot cf f) (hg : Tot cg g) :
    Tot (cG cf cg) (GF f g) :=
  (tot_cMul (tot_cEq (tot_cBeta (tot_proj 0) (tot_zero _))
      (tot_comp hf fun j => tot_proj j.succ.succ))
    (tot_cEq (tot_rfind (tot_cBad hg) (hexB g)) (tot_proj 1))).of_eq fun v => rfl

theorem hexZ (f : (Fin n → ℕ) → ℕ) (g : (Fin (n + 2) → ℕ) → ℕ) (u : Fin (n + 1) → ℕ) :
    ∃ z, isEqNat (GF f g (vecCons z u)) 0 = 0 := by
  obtain ⟨z, h0, hs⟩ := beta_rec_exists f g (u 0) (vecTail u)
  refine ⟨z, ?_⟩
  have hB : Nat.find (hexB g (vecCons z u)) = u 0 :=
    (find_hexB_iff g _).mpr (by simpa using hs)
  simp [GF, isEqNat, h0, hB]

/-- The pinned primitive-recursion code. -/
def cPrec (cf : Code n) (cg : Code (n + 2)) : Code (n + 1) :=
  cBeta (cNot (cG cf cg)).rfind (Code.proj 0)

theorem tot_cPrec {cf : Code n} {cg : Code (n + 2)} {f g} (hf : Tot cf f) (hg : Tot cg g) :
    Tot (cPrec cf cg) (fun v => recF f g (v 0) (vecTail v)) := by
  refine (tot_cBeta (tot_rfind (tot_cNot (tot_cG hf hg)) (hexZ f g)) (tot_proj 0)).of_eq
    fun u => ?_
  have hz := Nat.find_spec (hexZ f g u)
  set z := Nat.find (hexZ f g u)
  have hG : GF f g (vecCons z u) ≠ 0 := by
    intro h; simp [h, isEqNat] at hz
  simp only [GF, ne_eq, mul_eq_zero, not_or] at hG
  have h0 : Nat.beta z 0 = f (vecTail u) := by
    by_contra h; exact hG.1 (by simp [isEqNat, h])
  have hB : Nat.find (hexB g (vecCons z u)) = u 0 := by
    by_contra h; exact hG.2 (by simp [isEqNat, h])
  replace hB := (find_hexB_iff g _).mp hB
  exact beta_rec f g (y := u 0) h0 (by simpa using hB) (u 0) le_rfl

end prec

/-! ### `inputLen` and `polyBound` -/

section poly
open Matrix Encodable

/-- One decoding step of `Encodable.decodeList`: drop the head cell. -/
def stepf (c : ℕ) : ℕ := if c = 0 then 0 else (Nat.unpair (c - 1)).2

def cur (x i : ℕ) : ℕ := stepf^[i] x

theorem stepf_le (c : ℕ) : stepf c ≤ c - 1 := by
  unfold stepf; split_ifs
  · omega
  · exact Nat.unpair_right_le _

theorem cur_le (x i : ℕ) : cur x i ≤ x - i := by
  induction i with
  | zero => simp [cur]
  | succ i ih =>
    simp only [cur, Function.iterate_succ_apply'] at *
    have := stepf_le (stepf^[i] x); omega

theorem cur_exists (x : ℕ) : ∃ i, cur x i = 0 := ⟨x, by have := cur_le x x; omega⟩

/-- Number of cells of the list code `x`. -/
def Lf (x : ℕ) : ℕ := Nat.find (cur_exists x)

/-- All cells of `x` are Bool codes (`0` or `1`). -/
def okP (x : ℕ) : Prop := ∀ i < Lf x, (Nat.unpair (cur x i - 1)).1 < 2

instance : DecidablePred okP := fun x => by unfold okP; infer_instance

theorem cur_succ_succ (v i : ℕ) : cur (v + 1) (i + 1) = cur (Nat.unpair v).2 i := by
  simp [cur, Function.iterate_succ_apply, stepf]

theorem Lf_zero : Lf 0 = 0 := by
  rw [Lf, Nat.find_eq_iff]; simp [cur]

theorem Lf_succ (v : ℕ) : Lf (v + 1) = Lf (Nat.unpair v).2 + 1 := by
  rw [Lf, Nat.find_eq_iff]
  refine ⟨by rw [cur_succ_succ]; exact Nat.find_spec (cur_exists _), fun m hm => ?_⟩
  rcases m with _ | m
  · simp [cur]
  · rw [cur_succ_succ]; exact Nat.find_min (cur_exists _) (by simp [Lf] at hm ⊢; omega)

theorem okP_succ (v : ℕ) : okP (v + 1) ↔ (Nat.unpair v).1 < 2 ∧ okP (Nat.unpair v).2 := by
  unfold okP; rw [Lf_succ]
  constructor
  · intro h
    refine ⟨by simpa [cur] using h 0 (by omega), fun i hi => ?_⟩
    simpa [cur_succ_succ] using h (i + 1) (by omega)
  · rintro ⟨h0, h⟩ i hi
    rcases i with _ | i
    · simpa [cur] using h0
    · rw [cur_succ_succ]; exact h i (by omega)

theorem decode_bool_isSome (k : ℕ) : (decode (α := Bool) k).isSome ↔ k < 2 := by
  rcases k with _ | _ | k
  · decide
  · decide
  · have : decode (α := Bool) (k + 2) = none := by
      simp [decode, Encodable.decodeSum]
      cases hb : k.bodd <;> simp
    simp [this]

theorem decode_list_length (x : ℕ) :
    (decode (α := List Bool) x).map List.length = if okP x then some (Lf x) else none := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases x with _ | v
    · simp [okP, Lf_zero]
    · have ih2 := ih (Nat.unpair v).2 (Nat.lt_succ_of_le (Nat.unpair_right_le v))
      rw [Encodable.decode_list_succ]
      have hb := decode_bool_isSome (Nat.unpair v).1
      by_cases hok : okP (v + 1)
      · rw [if_pos hok]
        obtain ⟨h1, h2⟩ := (okP_succ v).mp hok
        rw [if_pos h2] at ih2
        obtain ⟨b, hb1⟩ := Option.isSome_iff_exists.mp (hb.mpr h1)
        cases hw : decode (α := List Bool) (Nat.unpair v).2 with
        | none => simp [hw] at ih2
        | some w =>
          simp [hw] at ih2
          simp [hb1, hw, ih2, Lf_succ]
      · rw [if_neg hok]
        rw [okP_succ] at hok
        by_cases h1 : (Nat.unpair v).1 < 2
        · have h2 : ¬ okP (Nat.unpair v).2 := fun h => hok ⟨h1, h⟩
          rw [if_neg h2] at ih2
          cases hw : decode (α := List Bool) (Nat.unpair v).2 with
          | none => cases decode (α := Bool) (Nat.unpair v).1 <;> rfl
          | some w => simp [hw] at ih2
        · have : decode (α := Bool) (Nat.unpair v).1 = none := by
            cases h : decode (α := Bool) (Nat.unpair v).1
            · rfl
            · exact absurd (hb.mp (by simp [h])) h1
          rw [this]; rfl

theorem inputLen_eq (x : ℕ) : inputLen x = if okP x then Lf x else 0 := by
  have := decode_list_length x
  unfold inputLen
  cases h : decode (α := List Bool) x <;> simp_all <;> split_ifs at this ⊢ <;> simp_all

/-- Code for `stepf` applied to a code. -/
def cStep {n} (a : Code n) : Code n := cIfz a (Code.zero n) (cUnpair2 (cSub a (Code.one n)))

theorem tot_cStep {n} {a : Code n} {fa} (ha : Tot a fa) : Tot (cStep a) (fun v => stepf (fa v)) :=
  (tot_cIfz ha (tot_zero n) (tot_cUnpair2 (tot_cSub ha (tot_one n)))).of_eq fun v => by
    simp [stepf]

/-- `cur x i`, arity 2 with variables `(i, x)`. -/
def cCur : Code 2 := cPrec (Code.proj 0) (cStep (Code.proj 1))

theorem tot_cCur : Tot cCur (fun v => cur (v 1) (v 0)) := by
  refine (tot_cPrec (tot_proj 0) (tot_cStep (tot_proj 1))).of_eq fun v => ?_
  generalize v 0 = i
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [recF_succ]
    show stepf _ = stepf^[i + 1] (v 1)
    rw [Function.iterate_succ_apply', ← cur, ← ih]; rfl

/-- `Lf x`, arity 1. -/
def cLf : Code 1 := cCur.rfind

theorem tot_cLf : Tot cLf (fun v => Lf (v 0)) :=
  (tot_rfind tot_cCur (fun v => by simpa using cur_exists (v 0))).of_eq fun v => by
    simp [Lf]

/-- Validity search, arity 2 with variables `(i, x)`. -/
def cOkSearch : Code 2 :=
  cMul (cLt (Code.proj 0) (lift cLf))
    (cLt (cUnpair1 (cSub cCur (Code.one 2))) (cConst 2 2))

def okSearchF (v : Fin 2 → ℕ) : ℕ :=
  isLtNat (v 0) (Lf (v 1)) * isLtNat (Nat.unpair (cur (v 1) (v 0) - 1)).1 2

theorem tot_cOkSearch : Tot cOkSearch okSearchF :=
  (tot_cMul (tot_cLt (tot_proj 0) (tot_lift tot_cLf))
    (tot_cLt (tot_cUnpair1 (tot_cSub tot_cCur (tot_one 2))) (tot_cConst 2 2))).of_eq fun v => rfl

theorem hexOk (v : Fin 1 → ℕ) : ∃ i, okSearchF (vecCons i v) = 0 :=
  ⟨Lf (v 0), by simp [okSearchF, isLtNat]⟩

theorem find_hexOk_iff (v : Fin 1 → ℕ) : Nat.find (hexOk v) = Lf (v 0) ↔ okP (v 0) := by
  constructor
  · intro h i hi
    have := Nat.find_min (hexOk v) (h ▸ hi)
    by_contra hne
    exact this (by simp [okSearchF, isLtNat, hi, hne])
  · intro h
    rw [Nat.find_eq_iff]
    refine ⟨by simp [okSearchF, isLtNat], fun m hm => ?_⟩
    simp [okSearchF, isLtNat, hm, h m hm]

/-- The pinned code of `inputLen`, arity 1. -/
def cInputLen : Code 1 := cMul (cEq cOkSearch.rfind cLf) cLf

theorem tot_cInputLen : Tot cInputLen (fun v => inputLen (v 0)) := by
  refine (tot_cMul (tot_cEq (tot_rfind tot_cOkSearch hexOk) tot_cLf) tot_cLf).of_eq fun v => ?_
  rw [inputLen_eq]
  by_cases h : okP (v 0)
  · simp [h, (find_hexOk_iff v).mpr h, isEqNat]
  · have : Nat.find (hexOk v) ≠ Lf (v 0) := fun e => h ((find_hexOk_iff v).mp e)
    simp [h, this, isEqNat]

/-- `b ^ k`, arity 2 with variables `(k, b)`. -/
def cPow : Code 2 := cPrec (Code.one 1) (cMul (Code.proj 1) (Code.proj 2))

theorem tot_cPow : Tot cPow (fun v => v 1 ^ v 0) := by
  refine (tot_cPrec (tot_one 1) (tot_cMul (tot_proj 1) (tot_proj 2))).of_eq fun v => ?_
  generalize v 0 = k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [recF_succ]
    rw [pow_succ, ← ih]; rfl

/-- **The pinned code `c_poly`** for `polyBound x k = inputLen x ^ k + k`,
arity 2 with variables `(x, k)`. -/
def c_poly : Code 2 :=
  cAdd (comp2 cPow (Code.proj 1) (comp1 cInputLen (Code.proj 0))) (Code.proj 1)

theorem tot_c_poly : Tot c_poly (fun v => polyBound (v 0) (v 1)) :=
  (tot_cAdd (tot_comp2 (f := fun k b => b ^ k) tot_cPow (tot_proj 1)
    (tot_comp1 (f := inputLen) tot_cInputLen (tot_proj 0))) (tot_proj 1)).of_eq fun v => rfl

theorem c_poly_eval : c_poly.eval (fun v => Part.some (polyBoundChar v)) := tot_c_poly

end poly

/-! ### The pinned graph formula and its ℕ-agreement -/

section graph
open FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- `polyBound`'s graph, written with the explicit code `c_poly` (no `Classical.epsilon`;
note this definition is computable data). -/
def polyBoundGraphPinned : ArithmeticSemisentence 3 := code c_poly

theorem polyBoundGraphPinned_sigma1 :
    FFL.FirstOrder.Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 polyBoundGraphPinned := code_sigma_one c_poly

/-- ℕ-agreement with the intended semantics (via Foundation's public `models_code`). -/
theorem polyBoundGraphPinned_spec (t x k : ℕ) :
    polyBoundGraphPinned.Evalb (t :> ![x, k]) ↔ t = polyBound x k := by
  rw [polyBoundGraphPinned, models_code c_poly_eval t ![x, k]]
  simp [polyBoundChar_ofFn, eq_comm]

end graph

end PCNPStep2.Pin
