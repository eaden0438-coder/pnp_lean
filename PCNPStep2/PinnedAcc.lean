import PCNPStep2.PinnedCode

/-! # pinned code for `acceptsWithin` (c_acc)

A small total expression language `Ex` (each constructor is one of the pinned combinators of
`Audit/PinnedCode.lean`), its evaluation `Ex.eval`, and the compiler `Ex.code` into explicit
`Nat.ArithPart₁.Code` with `tot_code : Tot e.code e.eval`. -/

set_option linter.all false

open Nat.ArithPart₁ (Code)
open Nat Matrix

namespace PCNPStep2.Pin

inductive Ex : ℕ → Type
  | var {n} (i : Fin n) : Ex n
  | zero {n} : Ex n
  | one {n} : Ex n
  | add {n} : Ex n → Ex n → Ex n
  | mul {n} : Ex n → Ex n → Ex n
  | sub {n} : Ex n → Ex n → Ex n
  | eq {n} : Ex n → Ex n → Ex n
  | lt {n} : Ex n → Ex n → Ex n
  | ifz {n} : Ex n → Ex n → Ex n → Ex n
  | sqrt {n} : Ex n → Ex n
  | divS {n} : Ex n → Ex n → Ex n
  | comp {m n} : Ex m → (Fin m → Ex n) → Ex n
  | prec {n} : Ex n → Ex (n + 2) → Ex (n + 1)

namespace Ex

def eval : {n : ℕ} → Ex n → (Fin n → ℕ) → ℕ
  | _, var i, v => v i
  | _, zero, _ => 0
  | _, one, _ => 1
  | _, add a b, v => a.eval v + b.eval v
  | _, mul a b, v => a.eval v * b.eval v
  | _, sub a b, v => a.eval v - b.eval v
  | _, eq a b, v => isEqNat (a.eval v) (b.eval v)
  | _, lt a b, v => isLtNat (a.eval v) (b.eval v)
  | _, ifz a b c, v => if a.eval v = 0 then b.eval v else c.eval v
  | _, sqrt a, v => Nat.sqrt (a.eval v)
  | _, divS a d, v => a.eval v / (d.eval v + 1)
  | _, comp f g, v => f.eval (fun i => (g i).eval v)
  | _, prec f g, v => recF f.eval g.eval (v 0) (vecTail v)

def code : {n : ℕ} → Ex n → Code n
  | _, var i => Code.proj i
  | n, zero => Code.zero n
  | n, one => Code.one n
  | _, add a b => cAdd a.code b.code
  | _, mul a b => cMul a.code b.code
  | _, sub a b => cSub a.code b.code
  | _, eq a b => cEq a.code b.code
  | _, lt a b => cLt a.code b.code
  | _, ifz a b c => cIfz a.code b.code c.code
  | _, sqrt a => cSqrt a.code
  | _, divS a d => cDivS a.code d.code
  | _, comp f g => f.code.comp fun i => (g i).code
  | _, prec f g => cPrec f.code g.code

theorem tot_code : ∀ {n : ℕ} (e : Ex n), Tot e.code e.eval
  | _, var i => tot_proj i
  | n, zero => tot_zero n
  | n, one => tot_one n
  | _, add a b => tot_cAdd (tot_code a) (tot_code b)
  | _, mul a b => tot_cMul (tot_code a) (tot_code b)
  | _, sub a b => tot_cSub (tot_code a) (tot_code b)
  | _, eq a b => tot_cEq (tot_code a) (tot_code b)
  | _, lt a b => tot_cLt (tot_code a) (tot_code b)
  | _, ifz a b c => tot_cIfz (tot_code a) (tot_code b) (tot_code c)
  | _, sqrt a => tot_cSqrt (tot_code a)
  | _, divS a d => tot_cDivS (tot_code a) (tot_code d)
  | _, comp f g => tot_comp (tot_code f) fun i => tot_code (g i)
  | _, prec f g => tot_cPrec (tot_code f) (tot_code g)

end Ex

namespace Ex

attribute [simp] eval

def app1 {n} (f : Ex 1) (a : Ex n) : Ex n := comp f ![a]
def app2 {n} (f : Ex 2) (a b : Ex n) : Ex n := comp f ![a, b]
def app3 {n} (f : Ex 3) (a b c : Ex n) : Ex n := comp f ![a, b, c]
def app4 {n} (f : Ex 4) (a b c d : Ex n) : Ex n := comp f ![a, b, c, d]

@[simp] theorem eval_app1 {n} (f : Ex 1) (a : Ex n) (v) : (app1 f a).eval v = f.eval ![a.eval v] := by
  simp only [app1, eval]; congr 1; funext i; fin_cases i; rfl
@[simp] theorem eval_app2 {n} (f : Ex 2) (a b : Ex n) (v) :
    (app2 f a b).eval v = f.eval ![a.eval v, b.eval v] := by
  simp only [app2, eval]; congr 1; funext i; fin_cases i <;> rfl
@[simp] theorem eval_app3 {n} (f : Ex 3) (a b c : Ex n) (v) :
    (app3 f a b c).eval v = f.eval ![a.eval v, b.eval v, c.eval v] := by
  simp only [app3, eval]; congr 1; funext i; fin_cases i <;> rfl
@[simp] theorem eval_app4 {n} (f : Ex 4) (a b c d : Ex n) (v) :
    (app4 f a b c d).eval v = f.eval ![a.eval v, b.eval v, c.eval v, d.eval v] := by
  simp only [app4, eval]; congr 1; funext i; fin_cases i <;> rfl

def cst {n} : ℕ → Ex n
  | 0 => zero
  | k + 1 => add (cst k) one

@[simp] theorem eval_cst {n} (k : ℕ) (v : Fin n → ℕ) : (cst k).eval v = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cst, ih]

/-- Closed programs (arity fixed), applied via `app*` so that the code term stays shared. -/
def PairE : Ex 2 :=
  ifz (lt (var 0) (var 1)) (add (add (mul (var 0) (var 0)) (var 0)) (var 1))
    (add (mul (var 1) (var 1)) (var 0))

theorem PairE_eval (v) : PairE.eval v = Nat.pair (v 0) (v 1) := by
  by_cases h : v 0 < v 1 <;> simp [PairE, isLtNat, Nat.pair, h]

def U1E : Ex 1 :=
  ifz (lt (sub (var 0) (mul (sqrt (var 0)) (sqrt (var 0)))) (sqrt (var 0))) (sqrt (var 0))
    (sub (var 0) (mul (sqrt (var 0)) (sqrt (var 0))))

def U2E : Ex 1 :=
  ifz (lt (sub (var 0) (mul (sqrt (var 0)) (sqrt (var 0)))) (sqrt (var 0)))
    (sub (sub (var 0) (mul (sqrt (var 0)) (sqrt (var 0)))) (sqrt (var 0))) (sqrt (var 0))

theorem U1E_eval (v) : U1E.eval v = (Nat.unpair (v 0)).1 := by
  simp only [U1E, eval, isLtNat, Nat.unpair]
  split_ifs <;> simp_all

theorem U2E_eval (v) : U2E.eval v = (Nat.unpair (v 0)).2 := by
  simp only [U2E, eval, isLtNat, Nat.unpair]
  split_ifs <;> simp_all

def pair {n} (a b : Ex n) : Ex n := app2 PairE a b
def unp1 {n} (a : Ex n) : Ex n := app1 U1E a
def unp2 {n} (a : Ex n) : Ex n := app1 U2E a

@[simp] theorem eval_pair {n} (a b : Ex n) (v) : (pair a b).eval v = Nat.pair (a.eval v) (b.eval v) := by
  simp [pair, PairE_eval]
@[simp] theorem eval_unp1 {n} (a : Ex n) (v) : (unp1 a).eval v = (Nat.unpair (a.eval v)).1 := by
  simp [unp1, U1E_eval]
@[simp] theorem eval_unp2 {n} (a : Ex n) (v) : (unp2 a).eval v = (Nat.unpair (a.eval v)).2 := by
  simp [unp2, U2E_eval]

/-! List codes (`Encodable (List ℕ)`: `[] ↦ 0`, `a :: l ↦ pair a l + 1`). -/

def ConsE : Ex 2 := add (pair (var 0) (var 1)) one
def TlE : Ex 1 := ifz (var 0) zero (unp2 (sub (var 0) one))
def HdE : Ex 1 := ifz (var 0) zero (unp1 (sub (var 0) one))
def HeadOptE : Ex 1 := ifz (var 0) zero (add (unp1 (sub (var 0) one)) one)

def cons {n} (a l : Ex n) : Ex n := app2 ConsE a l
def tl {n} (l : Ex n) : Ex n := app1 TlE l
def hd {n} (l : Ex n) : Ex n := app1 HdE l
def headOpt {n} (l : Ex n) : Ex n := app1 HeadOptE l

/-- `ntl l` : code of the tail of the list code `l` (`stepf`). -/
@[simp] theorem eval_cons {n} (a l : Ex n) (v) : (cons a l).eval v = Nat.pair (a.eval v) (l.eval v) + 1 := by
  simp [cons, ConsE]
@[simp] theorem eval_tl {n} (l : Ex n) (v) : (tl l).eval v = stepf (l.eval v) := by
  simp [tl, TlE, stepf]
def hdN (c : ℕ) : ℕ := if c = 0 then 0 else (Nat.unpair (c - 1)).1
def headOptN (c : ℕ) : ℕ := if c = 0 then 0 else (Nat.unpair (c - 1)).1 + 1
@[simp] theorem eval_hd {n} (l : Ex n) (v) : (hd l).eval v = hdN (l.eval v) := by
  simp [hd, HdE, hdN]
@[simp] theorem eval_headOpt {n} (l : Ex n) (v) : (headOpt l).eval v = headOptN (l.eval v) := by
  simp [headOpt, HeadOptE, headOptN]

theorem cur_succ' (x i : ℕ) : cur x (i + 1) = stepf (cur x i) := by
  simp [cur, Function.iterate_succ_apply']

def RecDropE : Ex 2 := prec (var 0) (tl (var 1))

theorem RecDropE_eval (v) : RecDropE.eval v = cur (v 1) (v 0) := by
  simp only [RecDropE, eval]
  generalize v 0 = i
  induction i with
  | zero => rfl
  | succ i ih => rw [recF_succ, cur_succ', ← ih]; simp

/-- `drop l i` -/
def drop {n} (l i : Ex n) : Ex n := app2 RecDropE i l
@[simp] theorem eval_drop {n} (l i : Ex n) (v) : (drop l i).eval v = cur (l.eval v) (i.eval v) := by
  simp [drop, RecDropE_eval]

/-- Substitution into the first variable, keeping the others. -/
def subst0 {m n} (p : Ex (n + 1)) (a : Ex m) (ws : Fin n → Ex m) : Ex m := comp p (vecCons a ws)

@[simp] theorem eval_subst0 {m n} (p : Ex (n + 1)) (a : Ex m) (ws : Fin n → Ex m) (v) :
    (subst0 p a ws).eval v = p.eval (vecCons (a.eval v) (fun j => (ws j).eval v)) := by
  simp only [subst0, eval]; congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i

/-! ### Bounded minimisation (via `prec`) -/

/-- `BminE p`, arity `n+1` with variables `(k, w)`: the least `i < k` with `p (i, w) = 0`, else `k`. -/
def BminE {n} (p : Ex (n + 1)) : Ex (n + 1) :=
  prec zero (ifz (eq (var 1) (var 0)) (var 1)
    (ifz (subst0 p (var 0) (fun j => var j.succ.succ)) (var 0) (add (var 0) one)))

theorem BminE_succ {n} (p : Ex (n + 1)) (k : ℕ) (w : Fin n → ℕ) :
    (BminE p).eval (vecCons (k + 1) w) =
      let b := (BminE p).eval (vecCons k w)
      if isEqNat b k = 0 then b else if p.eval (vecCons k w) = 0 then k else k + 1 := by
  simp only [BminE, eval, recF_succ, Matrix.tail_cons]
  simp

theorem BminE_zero {n} (p : Ex (n + 1)) (w : Fin n → ℕ) : (BminE p).eval (vecCons 0 w) = 0 := rfl

theorem BminE_spec {n} (p : Ex (n + 1)) (w : Fin n → ℕ) (k : ℕ) :
    (BminE p).eval (vecCons k w) ≤ k ∧
    ((BminE p).eval (vecCons k w) < k → p.eval (vecCons ((BminE p).eval (vecCons k w)) w) = 0) ∧
    ∀ i < (BminE p).eval (vecCons k w), p.eval (vecCons i w) ≠ 0 := by
  induction k with
  | zero => simp [BminE_zero]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [BminE_succ]
    simp only
    by_cases hb : (BminE p).eval (vecCons k w) = k
    · have : isEqNat ((BminE p).eval (vecCons k w)) k ≠ 0 := by simp [isEqNat, hb]
      rw [if_neg this]
      by_cases hp : p.eval (vecCons k w) = 0
      · rw [if_pos hp]
        exact ⟨by omega, fun _ => hp, fun i hi => h3 i (by omega)⟩
      · rw [if_neg hp]
        refine ⟨le_rfl, fun h => absurd h (lt_irrefl _), fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact h3 i (by omega)
        · subst hi; exact hp
    · have : isEqNat ((BminE p).eval (vecCons k w)) k = 0 := by simp [isEqNat, hb]
      rw [if_pos this]
      exact ⟨by omega, fun _ => h2 (by omega), h3⟩

theorem BminE_eq_iff {n} (p : Ex (n + 1)) (w : Fin n → ℕ) (k : ℕ) :
    (BminE p).eval (vecCons k w) = k ↔ ∀ i < k, p.eval (vecCons i w) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := BminE_spec p w k
  constructor
  · intro h; rw [h] at h3; exact h3
  · intro h
    by_contra hne
    exact h _ (by omega) (h2 (by omega))

/-! ### Building a list code from an index function -/

def BuildInnerE {n} (f : Ex (n + 1)) : Ex (n + 2) :=
  prec zero (cons (subst0 f (sub (sub (var 2) one) (var 0)) (fun j => var j.succ.succ.succ)) (var 1))

theorem BuildInnerE_eval {n} (f : Ex (n + 1)) (L : ℕ) (w : Fin n → ℕ) :
    ∀ k ≤ L, (BuildInnerE f).eval (vecCons k (vecCons L w)) =
      Encodable.encode ((List.range' (L - k) k).map fun i => f.eval (vecCons i w)) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih := ih (by omega)
    simp only [BuildInnerE, eval, recF_succ] at ih ⊢
    simp only [Matrix.tail_cons] at ih ⊢
    simp [ih]
    have : L - (k + 1) + 1 = L - k := by omega
    rw [List.range'_succ, this]
    simp only [List.map_cons, Encodable.encode_list_cons, Encodable.encode_nat]
    have h2 : L - 1 - k = L - (k + 1) := by omega
    simp only [Matrix.cons_val_zero] at ih
    rw [h2, ih]

/-- `BuildE f`, arity `n+1` with variables `(L, w)`: the list code of `[f 0, …, f (L-1)]`. -/
def BuildE {n} (f : Ex (n + 1)) : Ex (n + 1) :=
  comp (BuildInnerE f) (vecCons (var 0) (vecCons (var 0) (fun j => var j.succ)))

theorem BuildE_eval {n} (f : Ex (n + 1)) (L : ℕ) (w : Fin n → ℕ) :
    (BuildE f).eval (vecCons L w) =
      Encodable.encode ((List.range L).map fun i => f.eval (vecCons i w)) := by
  have := BuildInnerE_eval f L w L le_rfl
  simp only [Nat.sub_self, ← List.range_eq_range'] at this
  rw [← this]
  simp only [BuildE, eval]
  congr 1; funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

/-! ### List codes: semantics on encoded lists -/

section listsem
open Encodable

theorem encN_cons (a : ℕ) (l : List ℕ) : encode (a :: l) = Nat.pair a (encode l) + 1 := by
  simp [encode_list_cons]

theorem encN_nil : encode ([] : List ℕ) = 0 := rfl

theorem enc_list_map {α} [Encodable α] (l : List α) : encode l = encode (l.map encode) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encode_list_cons, ih]

theorem encN_eq_zero (l : List ℕ) : encode l = 0 ↔ l = [] := by
  cases l <;> simp [encN_cons, encN_nil]

theorem stepf_encN (l : List ℕ) : stepf (encode l) = encode l.tail := by
  cases l with
  | nil => rfl
  | cons a l => simp [stepf, encN_cons]

theorem cur_encN (l : List ℕ) (i : ℕ) : cur (encode l) i = encode (l.drop i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cur_succ', ih, stepf_encN, List.tail_drop]

theorem hdN_encN (l : List ℕ) : hdN (encode l) = l.headD 0 := by
  cases l with
  | nil => rfl
  | cons a l => simp [hdN, encN_cons]

theorem headOptN_encN (l : List ℕ) : headOptN (encode l) = encode l.head? := by
  cases l with
  | nil => rfl
  | cons a l => simp [headOptN, encN_cons]

theorem nth_encN (l : List ℕ) (i : ℕ) (h : i < l.length) : hdN (cur (encode l) i) = l[i] := by
  rw [cur_encN, hdN_encN, List.drop_eq_getElem_cons h]; rfl

end listsem

def LenE : Ex 1 := comp (BminE (drop (var 1) (var 0))) ![add (var 0) one, var 0]

theorem LenE_eval (x : ℕ) : LenE.eval ![x] = Lf x := by
  have hspec := BminE_spec (drop (var 1) (var 0)) ![x] (x + 1)
  have heq : LenE.eval ![x] = (BminE (drop (var 1) (var 0))).eval (vecCons (x + 1) ![x]) := by
    simp only [LenE, eval]; congr 1; funext i; fin_cases i <;> rfl
  rw [heq]
  obtain ⟨h1, h2, h3⟩ := hspec
  simp only [eval_drop, eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2 h3
  have hlt : (BminE (drop (var 1) (var 0))).eval (vecCons (x + 1) ![x]) < x + 1 := by
    by_contra hge
    have : (BminE (drop (var 1) (var 0))).eval (vecCons (x + 1) ![x]) = x + 1 := by omega
    have := h3 x (by omega)
    have h0 := cur_le x x
    simp at this; omega
  rw [Lf, eq_comm, Nat.find_eq_iff]
  exact ⟨by simpa using h2 hlt, fun m hm => by simpa using h3 m hm⟩

def len {n} (l : Ex n) : Ex n := app1 LenE l
@[simp] theorem eval_len {n} (l : Ex n) (v) : (len l).eval v = Lf (l.eval v) := by
  simp [len, LenE_eval]

theorem Lf_encN (l : List ℕ) : Lf (Encodable.encode l) = l.length := by
  rw [Lf, Nat.find_eq_iff]
  refine ⟨by rw [cur_encN, encN_eq_zero]; simp, fun m hm => ?_⟩
  rw [cur_encN, encN_eq_zero]; simp; omega

def nth {n} (l i : Ex n) : Ex n := hd (drop l i)
@[simp] theorem eval_nth {n} (l i : Ex n) (v) : (nth l i).eval v = hdN (cur (l.eval v) (i.eval v)) := by
  simp [nth]

/-- Elementwise semantics for lists of an encodable type. -/
theorem Lf_enc {α} [Encodable α] (l : List α) : Lf (Encodable.encode l) = l.length := by
  rw [enc_list_map, Lf_encN]; simp

theorem nth_enc {α} [Encodable α] (l : List α) (i : ℕ) (h : i < l.length) :
    hdN (cur (Encodable.encode l) i) = Encodable.encode l[i] := by
  rw [enc_list_map, nth_encN _ _ (by simpa using h)]; simp

/-- Build from an index function, on encoded results. -/
theorem BuildE_enc {n} {β} [Encodable β] (f : Ex (n + 1)) (w : Fin n → ℕ) (l : List β)
    (hf : ∀ i (h : i < l.length), f.eval (vecCons i w) = Encodable.encode l[i]) :
    (BuildE f).eval (vecCons l.length w) = Encodable.encode l := by
  rw [BuildE_eval]
  conv_rhs => rw [enc_list_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp at h1
  simp [hf i h1]

/-! ### Integers, tapes, input -/

section tape
open Encodable Turing.MultiTapeTM Turing.MultiTapeTM.Universal

theorem enc_tape (t : Tape) :
    encode t = Nat.pair (encode t.head) (Nat.pair (encode t.left) (encode t.right)) := rfl
theorem enc_optN (o : Option ℕ) : encode o = o.elim 0 (· + 1) := by cases o <;> rfl
theorem enc_sign (s : SignType) : encode s = (signTypeEquivFin s).val := rfl

theorem enc_cons {α} [Encodable α] (a : α) (l : List α) :
    encode (a :: l) = Nat.pair (encode a) (encode l) + 1 := by simp [encode_list_cons]
theorem stepf_enc {α} [Encodable α] (l : List α) : stepf (encode l) = encode l.tail := by
  rw [enc_list_map, stepf_encN, enc_list_map l.tail, List.map_tail]

def mod2 {n} (a : Ex n) : Ex n := sub a (mul (divS a one) (cst 2))
@[simp] theorem eval_mod2 {n} (a : Ex n) (v) : (mod2 a).eval v = a.eval v % 2 := by
  simp [mod2]; omega

def ISuccE : Ex 1 :=
  ifz (eq (var 0) one) (ifz (mod2 (var 0)) (add (var 0) (cst 2)) (sub (var 0) (cst 2))) zero
def IPredE : Ex 1 :=
  ifz (eq (var 0) zero) (ifz (mod2 (var 0)) (sub (var 0) (cst 2)) (add (var 0) (cst 2))) one

theorem ISuccE_eval (z : ℤ) : ISuccE.eval ![encode z] = encode (z + 1) := by
  rw [← intSuccCode_encode]
  generalize encode z = n
  simp [ISuccE, intSuccCode, isEqNat]

theorem IPredE_eval (z : ℤ) : IPredE.eval ![encode z] = encode (z - 1) := by
  rw [← intPredCode_encode]
  generalize encode z = n
  simp [IPredE, intPredCode, isEqNat]

/-- `Tape.read`, arity 1. -/
def ReadE : Ex 1 := hd (unp2 (unp2 (var 0)))

theorem hdN_enc_opt (l : List (Option ℕ)) : hdN (encode l) = encode (l.headD none) := by
  cases l with
  | nil => rfl
  | cons a l => simp [hdN, enc_cons]

theorem ReadE_eval (t : Tape) : ReadE.eval ![encode t] = encode t.read := by
  simp [ReadE, enc_tape, hdN_enc_opt, Tape.read]

/-- `Tape.write`, arity 2 `(t, o)`. -/
def WriteE : Ex 2 :=
  pair (unp1 (var 0)) (pair (unp1 (unp2 (var 0))) (cons (var 1) (tl (unp2 (unp2 (var 0))))))

theorem WriteE_eval (t : Tape) (o : Option ℕ) :
    WriteE.eval ![encode t, encode o] = encode (t.write o) := by
  simp [WriteE, enc_tape, Tape.write, stepf_enc, enc_cons]

/-- `Tape.move`, arity 2 `(t, m)`. -/
def MoveE : Ex 2 :=
  ifz (var 1) (var 0)
    (ifz (sub (var 1) one)
      (pair (app1 IPredE (unp1 (var 0)))
        (pair (tl (unp1 (unp2 (var 0)))) (cons (hd (unp1 (unp2 (var 0)))) (unp2 (unp2 (var 0))))))
      (pair (app1 ISuccE (unp1 (var 0)))
        (pair (cons (app1 ReadE (var 0)) (unp1 (unp2 (var 0)))) (tl (unp2 (unp2 (var 0)))))))

theorem MoveE_eval (t : Tape) (m : SignType) :
    MoveE.eval ![encode t, encode m] = encode (t.move m) := by
  have hr := ReadE_eval t
  have hs := ISuccE_eval t.head
  have hp := IPredE_eval t.head
  rcases m with _ | _ | _
  · simp [MoveE, enc_sign, signTypeEquivFin, Tape.move]
  · simp [MoveE, enc_sign, signTypeEquivFin, Tape.move, enc_tape, stepf_enc, enc_cons,
      hdN_enc_opt] at hr hs hp ⊢
    exact hp
  · simp [MoveE, enc_sign, signTypeEquivFin, Tape.move, enc_tape, stepf_enc, enc_cons] at hr hs hp ⊢
    exact ⟨hs, hr⟩

end tape

section tape2
open Encodable Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- `Tape.apply`, arity 2 `(t, a)`. -/
def ApplyE : Ex 2 :=
  app2 MoveE (ifz (unp1 (var 1)) (var 0) (app2 WriteE (var 0) (sub (unp1 (var 1)) one))) (unp2 (var 1))

theorem ApplyE_eval (t : Tape) (a : Option (Option ℕ) × SignType) :
    ApplyE.eval ![encode t, encode a] = encode (t.apply a) := by
  obtain ⟨w, m⟩ := a
  cases w with
  | none =>
    have := MoveE_eval t m
    simp [ApplyE, Tape.apply] at this ⊢; exact this
  | some o =>
    have := MoveE_eval (t.write o) m
    have hw := WriteE_eval t o
    simp [ApplyE, Tape.apply, Encodable.encode_some] at this hw ⊢
    rw [hw]; exact this

/-- `inputSymbol`, arity 2 `(x, p)`. -/
def InputSymE : Ex 2 := ifz (var 1) zero (headOpt (drop (var 0) (sub (var 1) one)))

theorem InputSymE_eval (xs : List ℕ) (p : ℕ) :
    InputSymE.eval ![encode xs, p] = encode (inputSymbol xs p) := by
  by_cases hp : p = 0
  · simp [InputSymE, inputSymbol, hp]
  · simp [InputSymE, inputSymbol, hp, cur_encN, headOptN_encN]

/-- `moveInput`, arity 3 `(p, a, m)`. -/
def MoveInE : Ex 3 :=
  ifz (var 2) (var 0) (ifz (sub (var 2) one) (sub (var 0) one)
    (ifz (mul (var 0) (eq (var 1) zero)) (add (var 0) one) (var 0)))

theorem MoveInE_eval (p : ℕ) (a : Option ℕ) (m : SignType) :
    MoveInE.eval ![p, encode a, encode m] = moveInput p a m := by
  rcases m with _ | _ | _ <;> cases a <;> by_cases hp : p = 0 <;>
    simp [MoveInE, moveInput, enc_sign, signTypeEquivFin, isEqNat, hp, Encodable.encode_some]

theorem eval_comp_cons_vars {n} (f : Ex (n + 1)) (a : Ex n) (v : Fin n → ℕ) :
    (comp f (vecCons a (fun j => var j))).eval v = f.eval (vecCons (a.eval v) v) := by
  simp only [eval]; congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem applyTapes_length (ts : List Tape) (acts) : (applyTapes ts acts).length = ts.length := by
  induction ts generalizing acts with
  | nil => rfl
  | cons t ts ih => cases acts <;> simp [applyTapes, ih]

theorem applyTapes_getD (ts : List Tape) (acts : List (Option (Option ℕ) × SignType)) (i : ℕ)
    (h : i < ts.length) : (applyTapes ts acts).getD i default =
      if i < acts.length then (ts.getD i default).apply (acts.getD i default) else ts.getD i default := by
  induction ts generalizing acts i with
  | nil => simp at h
  | cons t ts ih =>
    cases acts with
    | nil => simp [applyTapes]
    | cons a acts =>
      cases i with
      | zero => simp [applyTapes]
      | succ i => simpa [applyTapes] using ih acts i (by simpa using h)

/-- `applyTapes`, arity 2 `(ts, acts)`. -/
def ApplyTapesE : Ex 2 :=
  comp (BuildE (ifz (lt (var 0) (len (var 2))) (nth (var 1) (var 0))
      (app2 ApplyE (nth (var 1) (var 0)) (nth (var 2) (var 0)))))
    (vecCons (len (var 0)) (fun j => var j))

theorem ApplyTapesE_eval (ts : List Tape) (acts : List (Option (Option ℕ) × SignType)) :
    ApplyTapesE.eval ![encode ts, encode acts] = encode (applyTapes ts acts) := by
  rw [ApplyTapesE, eval_comp_cons_vars]
  simp only [eval_len, Matrix.cons_val_zero, eval, Lf_enc]
  rw [← applyTapes_length ts acts]
  apply BuildE_enc
  intro i hi
  have hi' : i < ts.length := by simpa [applyTapes_length] using hi
  rw [← List.getD_eq_getElem _ default hi, applyTapes_getD _ _ _ hi']
  simp only [eval, eval_len, eval_nth, eval_app2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Lf_enc, isLtNat]
  rw [nth_enc ts i hi']
  by_cases ha : i < acts.length
  · simp [ha]
    rw [nth_enc acts i ha, ApplyE_eval]
    simp [List.getElem?_eq_getElem hi', List.getD_eq_getElem _ _ ha]
  · simp [ha, List.getElem?_eq_getElem hi']

/-- `ts.map Tape.read`, arity 1. -/
def MapReadE : Ex 1 :=
  comp (BuildE (app1 ReadE (nth (var 1) (var 0)))) (vecCons (len (var 0)) (fun j => var j))

theorem MapReadE_eval (ts : List Tape) : MapReadE.eval ![encode ts] = encode (ts.map Tape.read) := by
  rw [MapReadE, eval_comp_cons_vars]
  simp only [eval_len, Matrix.cons_val_zero, eval, Lf_enc]
  rw [← List.length_map (f := Tape.read)]
  apply BuildE_enc
  intro i hi
  have hi' : i < ts.length := by simpa using hi
  simp only [eval_app1, eval_nth, eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [nth_enc ts i hi', ReadE_eval]
  simp

/-- `List.replicate n blank`, arity 1. -/
def ReplicateE : Ex 1 := comp (BuildE zero) (vecCons (var 0) (fun j => var j))

theorem ReplicateE_eval (n : ℕ) :
    ReplicateE.eval ![n] = encode (List.replicate n (⟨0, [], []⟩ : Tape)) := by
  rw [ReplicateE, eval_comp_cons_vars]
  simp only [eval, Matrix.cons_val_zero]
  have := BuildE_enc (n := 1) zero ![n] (List.replicate n (⟨0, [], []⟩ : Tape)) (fun i h => by
    simp; rfl)
  simpa using this

end tape2

/-! ### Table lookup, one step, `stepOut`, `init`, simulation -/

section step
open Encodable Turing.MultiTapeTM Turing.MultiTapeTM.Universal

theorem unp1_enc_prod {α β} [Encodable α] [Encodable β] (e : α × β) :
    (Nat.unpair (encode e)).1 = encode e.1 := by cases e; simp [Encodable.encode_prod_val]
theorem unp2_enc_prod {α β} [Encodable α] [Encodable β] (e : α × β) :
    (Nat.unpair (encode e)).2 = encode e.2 := by cases e; simp [Encodable.encode_prod_val]

def letE {n} (body : Ex (n + 1)) (val : Ex n) : Ex n := comp body (vecCons val (fun j => var j))
@[simp] theorem eval_letE {n} (body : Ex (n + 1)) (val : Ex n) (v) :
    (letE body val).eval v = body.eval (vecCons (val.eval v) v) := eval_comp_cons_vars body val v

/-- Index of the first table entry with key `k`, arity 2 `(table, k)`; the length if none. -/
def FindE : Ex 2 :=
  comp (BminE (eq (eq (unp1 (nth (var 1) (var 0))) (var 2)) zero)) (vecCons (len (var 0)) (fun j => var j))

theorem FindE_spec (tbl : List (Key × Act)) (k : Key) :
    (if h : FindE.eval ![encode tbl, encode k] < tbl.length then some tbl[FindE.eval ![encode tbl, encode k]]
      else none) = tbl.find? (fun e => decide (e.1 = k)) := by
  have hB : FindE.eval ![encode tbl, encode k] =
      (BminE (eq (eq (unp1 (nth (var 1) (var 0))) (var 2)) zero)).eval
        (vecCons tbl.length ![encode tbl, encode k]) := by
    rw [FindE, eval_comp_cons_vars]; simp [Lf_enc]
  have hP : ∀ i (hi : i < tbl.length),
      (eq (eq (unp1 (nth (var 1) (var 0))) (var 2)) zero).eval (vecCons i ![encode tbl, encode k]) = 0 ↔
        tbl[i].1 = k := by
    intro i hi
    simp only [eval, eval_unp1, eval_nth, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [nth_enc tbl i hi]
    rw [unp1_enc_prod]
    simp [isEqNat, Encodable.encode_inj]
  obtain ⟨h1, h2, h3⟩ := BminE_spec (eq (eq (unp1 (nth (var 1) (var 0))) (var 2)) zero)
    ![encode tbl, encode k] tbl.length
  rw [← hB] at h1 h2 h3
  set B := FindE.eval ![encode tbl, encode k]
  by_cases hlt : B < tbl.length
  · rw [dif_pos hlt]; symm
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using (hP B hlt).mp (h2 hlt), B, hlt, rfl, fun j hj => ?_⟩
    have := h3 j hj
    have hj' : j < tbl.length := by omega
    have : ¬ tbl[j].1 = k := fun e => this ((hP j hj').mpr e)
    simpa using this
  · rw [dif_neg hlt]; symm
    rw [List.find?_eq_none]
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have := h3 j (by omega)
    have : ¬ tbl[j].1 = k := fun e => this ((hP j hj).mpr e)
    simpa using this

theorem FindE_spec' (tbl : List (Key × Act)) (q : ℕ) (a : Option ℕ) (rd : List (Option ℕ)) :
    (if h : FindE.eval ![encode tbl, Nat.pair q (Nat.pair (encode a) (encode rd))] < tbl.length then
        some tbl[FindE.eval ![encode tbl, Nat.pair q (Nat.pair (encode a) (encode rd))]]
      else none) = tbl.find? (fun e => decide (e.1 = ⟨q, a, rd⟩)) :=
  FindE_spec tbl ⟨q, a, rd⟩

theorem enc_scfg (c : SCfg) :
    encode c = Nat.pair (encode c.state) (Nat.pair c.inputPos (encode c.workTapes)) := rfl
theorem enc_desc (d : Desc) : encode d = Nat.pair d.tapes (Nat.pair d.q₀ (encode d.table)) := rfl
theorem enc_act (a : Act) : encode a =
    Nat.pair (encode a.inputTape) (Nat.pair (encode a.workTapes) (Nat.pair (encode a.output) (encode a.state))) := rfl

/-- One step, arity 3 `(e, x, c)`, returning `pair (code of the next cfg) (code of the emitted symbol)`. -/
def StepE : Ex 3 :=
  ifz (unp1 (var 2)) (pair (var 2) zero)
    (letE
      (letE
        (ifz (lt (var 0) (len (unp2 (unp2 (var 2))))) (pair (pair zero (unp2 (var 4))) zero)
          (letE
            (pair (pair (unp2 (unp2 (unp2 (var 0))))
                (pair (app3 MoveInE (unp1 (unp2 (var 5))) (var 2) (unp1 (var 0)))
                  (app2 ApplyTapesE (unp2 (unp2 (var 5))) (unp1 (unp2 (var 0))))))
              (unp1 (unp2 (unp2 (var 0)))))
            (unp2 (nth (unp2 (unp2 (var 2))) (var 0)))))
        (app2 FindE (unp2 (unp2 (var 1)))
          (pair (sub (unp1 (var 3)) one) (pair (var 0) (app1 MapReadE (unp2 (unp2 (var 3))))))))
      (app2 InputSymE (var 1) (unp1 (unp2 (var 2)))))

theorem StepE_eval (d : Desc) (xs : List ℕ) (c : SCfg) :
    StepE.eval ![encode d, encode xs, encode c] =
      Nat.pair (encode (Universal.step d xs c).1) (encode (Universal.step d xs c).2) := by
  obtain ⟨st, ip, ts⟩ := c
  cases st with
  | none => simp [StepE, Universal.step, enc_scfg]
  | some q =>
    have hf := FindE_spec' d.table q (inputSymbol xs ip) (ts.map Tape.read)
    simp [StepE, enc_scfg, enc_desc, InputSymE_eval, MapReadE_eval, Lf_enc]
    generalize hidx : FindE.eval _ = idx at hf ⊢
    simp only [Universal.step, SCfg.key]
    by_cases hlt : idx < d.table.length
    · have hl : ¬ isLtNat idx d.table.length = 0 := by simp [isLtNat, hlt]
      rw [if_neg hl]
      rw [dif_pos hlt] at hf
      split
      next heq => have h2 := hf.trans heq; cases h2
      next e heq =>
        have h2 := hf.trans heq
        cases h2
        rw [nth_enc _ _ hlt, unp2_enc_prod, enc_act]
        simp [MoveInE_eval, ApplyTapesE_eval, Act.apply]
    · have hl : isLtNat idx d.table.length = 0 := by simp [isLtNat, hlt]
      rw [if_pos hl]
      rw [dif_neg hlt] at hf
      split
      next heq => simp
      next e heq => have h2 := hf.trans heq; cases h2

/-- `stepOut` with the output kept reversed, arity 3 `(e, x, s)`. -/
def StepOutE : Ex 3 :=
  letE (pair (unp1 (var 0)) (ifz (unp2 (var 0)) (unp2 (var 3)) (cons (sub (unp2 (var 0)) one) (unp2 (var 3)))))
    (app3 StepE (var 0) (var 1) (unp1 (var 2)))

theorem StepOutE_eval (d : Desc) (xs : List ℕ) (c : SCfg) (out : List ℕ) :
    StepOutE.eval ![encode d, encode xs, Nat.pair (encode c) (encode out.reverse)] =
      Nat.pair (encode (stepOut d xs (c, out)).1) (encode (stepOut d xs (c, out)).2.reverse) := by
  simp [StepOutE, StepE_eval, stepOut]
  cases (Universal.step d xs c).2 with
  | none => simp
  | some y => simp [Encodable.encode_some, enc_cons]

/-- `init`, arity 1 `(e)`, paired with the empty output. -/
def InitE : Ex 1 :=
  pair (pair (add (unp1 (unp2 (var 0))) one) (pair one (app1 ReplicateE (unp1 (var 0))))) zero

theorem InitE_eval (d : Desc) : InitE.eval ![encode d] = Nat.pair (encode (init d)) (encode ([] : List ℕ).reverse) := by
  simp [InitE, enc_desc, ReplicateE_eval, init, enc_scfg]

/-- Simulation, arity 3 `(t, e, x)`. -/
def SimE : Ex 3 := prec (app1 InitE (var 0)) (app3 StepOutE (var 2) (var 3) (var 1))

theorem SimE_eval (t : ℕ) (d : Desc) (xs : List ℕ) :
    SimE.eval ![t, encode d, encode xs] =
      Nat.pair (encode ((stepOut d xs)^[t] (init d, [])).1)
        (encode ((stepOut d xs)^[t] (init d, [])).2.reverse) := by
  induction t with
  | zero =>
    simp only [SimE, eval, Matrix.cons_val_zero, recF_zero, eval_app1]
    simpa using InitE_eval d
  | succ t ih =>
    simp only [SimE, eval, Matrix.cons_val_zero, recF_succ, eval_app3] at ih ⊢
    rw [Function.iterate_succ_apply']
    simp only [Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_succ] at ih ⊢
    rw [ih]
    have h3 : (![t, Nat.pair (encode ((stepOut d xs)^[t] (init d, [])).1)
        (encode ((stepOut d xs)^[t] (init d, [])).2.reverse), encode d, encode xs] : Fin 4 → ℕ) 3 =
        encode xs := rfl
    rw [h3]
    exact StepOutE_eval d xs _ _

end step

/-! ### Decoding facts (ℕ side): validity and `encode ∘ decode = id` on valid codes -/

section dec
open Encodable Turing.MultiTapeTM Turing.MultiTapeTM.Universal

def DecEnc (α : Type) [Encodable α] : Prop := ∀ n (a : α), decode n = some a → encode a = n

theorem decEnc_nat : DecEnc ℕ := fun n a h => by simpa using h.symm

theorem decEnc_prod {α β : Type} [Encodable α] [Encodable β] (ha : DecEnc α) (hb : DecEnc β) :
    DecEnc (α × β) := by
  intro n p h
  rw [Encodable.decode_prod_val] at h
  cases h1 : decode (α := α) (Nat.unpair n).1 with
  | none => simp [h1] at h
  | some a =>
    cases h2 : decode (α := β) (Nat.unpair n).2 with
    | none => simp [h1, h2] at h
    | some b =>
      simp [h1, h2] at h
      subst h
      simp [Encodable.encode_prod_val, ha _ _ h1, hb _ _ h2]

theorem decEnc_option {α : Type} [Encodable α] (ha : DecEnc α) : DecEnc (Option α) := by
  intro n o h
  cases n with
  | zero => simp at h; subst h; rfl
  | succ n =>
    rw [Encodable.decode_option_succ] at h
    cases h1 : decode (α := α) n with
    | none => simp [h1] at h
    | some a => simp [h1] at h; subst h; simp [ha _ _ h1]

theorem decEnc_list {α : Type} [Encodable α] (ha : DecEnc α) : DecEnc (List α) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l h
    cases n with
    | zero => simp at h; subst h; rfl
    | succ v =>
      rw [Encodable.decode_list_succ] at h
      cases h1 : decode (α := α) (Nat.unpair v).1 with
      | none => rw [h1] at h; cases h
      | some a =>
        cases h2 : decode (α := List α) (Nat.unpair v).2 with
        | none => rw [h1, h2] at h; cases h
        | some l' =>
          simp [h1, h2] at h
          subst h
          rw [enc_cons, ha _ _ h1, ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le v)) _ h2]
          simp

theorem decEnc_fin3 : DecEnc (Fin 3) := by
  intro n a h
  simp [decode, decodeSubtype] at h
  split_ifs at h with hn
  · simp at h; subst h; rfl
  · simp at h

theorem decEnc_bool : DecEnc Bool := by
  intro n b h
  rcases n with _ | _ | n
  · cases b <;> simp_all <;> rfl
  · cases b <;> simp_all <;> first | rfl | (exact absurd h (by decide))
  · have : decode (α := Bool) (n + 2) = none := by
      simp [decode, Encodable.decodeSum]
      cases hb : n.bodd <;> simp
    rw [this] at h; cases h

theorem decEnc_int : DecEnc ℤ := by
  intro n z h
  have : decode (α := ℤ) n = some (Equiv.intEquivNat.symm n) := by
    rw [Encodable.decode_ofEquiv]; simp
  rw [this] at h; cases h
  rw [encode_int]; simp

theorem decEnc_sign : DecEnc SignType := by
  intro n s h
  rw [Encodable.decode_ofEquiv signTypeEquivFin] at h
  cases h1 : decode (α := Fin 3) n with
  | none => simp [h1] at h
  | some i =>
    simp [h1] at h; subst h
    rw [enc_sign]; simp; exact decEnc_fin3 n i h1

theorem decEnc_key : DecEnc Key := by
  intro n k h
  rw [Encodable.decode_ofEquiv keyEquiv] at h
  cases h1 : decode (α := ℕ × Option ℕ × List (Option ℕ)) n with
  | none => rw [h1] at h; cases h
  | some p =>
    rw [h1] at h; cases h
    have := decEnc_prod decEnc_nat (decEnc_prod (decEnc_option decEnc_nat)
      (decEnc_list (decEnc_option decEnc_nat))) n p h1
    rw [← this]; change encode (keyEquiv (keyEquiv.symm p)) = _; rw [Equiv.apply_symm_apply]

theorem decEnc_act : DecEnc Act := by
  intro n k h
  rw [Encodable.decode_ofEquiv actEquiv] at h
  cases h1 : decode (α := SignType × List (Option (Option ℕ) × SignType) × Option ℕ × Option ℕ) n with
  | none => rw [h1] at h; cases h
  | some p =>
    rw [h1] at h; cases h
    have := decEnc_prod decEnc_sign (decEnc_prod (decEnc_list (decEnc_prod
      (decEnc_option (decEnc_option decEnc_nat)) decEnc_sign))
      (decEnc_prod (decEnc_option decEnc_nat) (decEnc_option decEnc_nat))) n p h1
    rw [← this]; change encode (actEquiv (actEquiv.symm p)) = _; rw [Equiv.apply_symm_apply]

theorem decEnc_desc : DecEnc Desc := by
  intro n k h
  rw [Encodable.decode_ofEquiv descEquiv] at h
  cases h1 : decode (α := ℕ × ℕ × List (Key × Act)) n with
  | none => rw [h1] at h; cases h
  | some p =>
    rw [h1] at h; cases h
    have := decEnc_prod decEnc_nat (decEnc_prod decEnc_nat (decEnc_list (decEnc_prod decEnc_key decEnc_act)))
      n p h1
    rw [← this]; change encode (descEquiv (descEquiv.symm p)) = _; rw [Equiv.apply_symm_apply]

end dec

section valid
open Encodable Turing.MultiTapeTM Turing.MultiTapeTM.Universal

theorem isSome_list {α : Type} [Encodable α] (x : ℕ) :
    (decode (α := List α) x).isSome ↔ ∀ i < Lf x, (decode (α := α) (hdN (cur x i))).isSome := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    cases x with
    | zero => simp [Lf_zero]
    | succ v =>
      rw [Encodable.decode_list_succ, Lf_succ]
      have ih2 := ih (Nat.unpair v).2 (Nat.lt_succ_of_le (Nat.unpair_right_le v))
      have e0 : hdN (cur (v + 1) 0) = (Nat.unpair v).1 := by simp [cur, hdN]
      constructor
      · intro h i hi
        cases h1 : decode (α := α) (Nat.unpair v).1 with
        | none => rw [h1] at h; cases h
        | some a =>
          cases h2 : decode (α := List α) (Nat.unpair v).2 with
          | none => rw [h1, h2] at h; cases h
          | some l =>
            rcases i with _ | i
            · rw [e0, h1]; rfl
            · rw [cur_succ_succ]; exact (ih2.mp (by rw [h2]; rfl)) i (by omega)
      · intro h
        have h0 := h 0 (by omega)
        rw [e0] at h0
        have hr : (decode (α := List α) (Nat.unpair v).2).isSome :=
          ih2.mpr fun i hi => by simpa [cur_succ_succ] using h (i + 1) (by omega)
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h0
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hr
        rw [ha, hl]; rfl

theorem isSome_prod {α β : Type} [Encodable α] [Encodable β] (n : ℕ) :
    (decode (α := α × β) n).isSome ↔
      (decode (α := α) (Nat.unpair n).1).isSome ∧ (decode (α := β) (Nat.unpair n).2).isSome := by
  rw [Encodable.decode_prod_val]
  cases decode (α := α) (Nat.unpair n).1 <;> cases decode (α := β) (Nat.unpair n).2 <;> simp

theorem isSome_option {α : Type} [Encodable α] (ha : ∀ m, (decode (α := α) m).isSome) (n : ℕ) :
    (decode (α := Option α) n).isSome := by
  cases n with
  | zero => rfl
  | succ n => rw [Encodable.decode_option_succ]; obtain ⟨a, h⟩ := Option.isSome_iff_exists.mp (ha n); rw [h]; rfl

theorem isSome_nat (n : ℕ) : (decode (α := ℕ) n).isSome := rfl

theorem isSome_sign (n : ℕ) : (decode (α := SignType) n).isSome ↔ n < 3 := by
  rw [Encodable.decode_ofEquiv signTypeEquivFin]
  have : (decode (α := Fin 3) n).isSome ↔ n < 3 := by
    simp [decode, decodeSubtype]; split_ifs <;> simp_all
  rw [← this]; cases decode (α := Fin 3) n <;> simp

theorem isSome_key (n : ℕ) : (decode (α := Key) n).isSome := by
  rw [Encodable.decode_ofEquiv keyEquiv]
  have : (decode (α := ℕ × Option ℕ × List (Option ℕ)) n).isSome := by
    rw [isSome_prod, isSome_prod, isSome_list]
    exact ⟨rfl, isSome_option isSome_nat _, fun i _ => isSome_option isSome_nat _⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp this
  rw [hp]; rfl

theorem isSome_act (n : ℕ) : (decode (α := Act) n).isSome ↔
    (Nat.unpair n).1 < 3 ∧
      ∀ j < Lf (Nat.unpair (Nat.unpair n).2).1,
        (Nat.unpair (hdN (cur (Nat.unpair (Nat.unpair n).2).1 j))).2 < 3 := by
  rw [Encodable.decode_ofEquiv actEquiv]
  have : (decode (α := SignType × List (Option (Option ℕ) × SignType) × Option ℕ × Option ℕ) n).isSome ↔
      ((Nat.unpair n).1 < 3 ∧
      ∀ j < Lf (Nat.unpair (Nat.unpair n).2).1,
        (Nat.unpair (hdN (cur (Nat.unpair (Nat.unpair n).2).1 j))).2 < 3) := by
    rw [isSome_prod, isSome_prod, isSome_list, isSome_sign, isSome_prod]
    simp only [isSome_prod, isSome_sign, isSome_option (isSome_option isSome_nat),
      isSome_option isSome_nat, true_and, and_true]
  rw [← this]
  cases decode (α := SignType × List (Option (Option ℕ) × SignType) × Option ℕ × Option ℕ) n <;> simp

/-- Validity of a `Desc` code, in arithmetic form. -/
def ValidDescP (e : ℕ) : Prop :=
  ∀ i < Lf (Nat.unpair (Nat.unpair e).2).2,
    (decode (α := Key × Act) (hdN (cur (Nat.unpair (Nat.unpair e).2).2 i))).isSome

theorem isSome_desc (e : ℕ) : (decode (α := Desc) e).isSome ↔ ValidDescP e := by
  rw [Encodable.decode_ofEquiv descEquiv]
  have : (decode (α := ℕ × ℕ × List (Key × Act)) e).isSome ↔ ValidDescP e := by
    rw [isSome_prod, isSome_prod, isSome_list]
    simp [isSome_nat, ValidDescP]
  rw [← this]
  cases decode (α := ℕ × ℕ × List (Key × Act)) e <;> simp

theorem isSome_entry (m : ℕ) : (decode (α := Key × Act) m).isSome ↔
    (Nat.unpair (Nat.unpair m).2).1 < 3 ∧
      ∀ j < Lf (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).1,
        (Nat.unpair (hdN (cur (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).1 j))).2 < 3 := by
  rw [isSome_prod, isSome_act]; simp [isSome_key]

end valid

section acc
open Encodable Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- `AllE p L`: `1` if `p (i, ·) ≠ 0` for all `i < L`, else `0`. -/
def AllE {n} (p : Ex (n + 1)) (L : Ex n) : Ex n := eq (comp (BminE p) (vecCons L (fun j => var j))) L

theorem eval_AllE {n} (p : Ex (n + 1)) (L : Ex n) (v) :
    (AllE p L).eval v = if ∀ i < L.eval v, p.eval (vecCons i v) ≠ 0 then 1 else 0 := by
  have hc : (AllE p L).eval v = isEqNat ((BminE p).eval (vecCons (L.eval v) v)) (L.eval v) := by
    simp only [AllE, eval]; congr 2; funext i; exact Fin.cases rfl (fun _ => rfl) i
  rw [hc]
  by_cases h : ∀ i < L.eval v, p.eval (vecCons i v) ≠ 0
  · rw [if_pos h, (BminE_eq_iff p v _).mpr h]; simp [isEqNat]
  · rw [if_neg h]
    have : (BminE p).eval (vecCons (L.eval v) v) ≠ L.eval v := fun e => h ((BminE_eq_iff p v _).mp e)
    simp [isEqNat, this]

/-- Validity of a `List Bool` code, arity 1. -/
def OkBoolE : Ex 1 := AllE (lt (unp1 (sub (drop (var 1) (var 0)) one)) (cst 2)) (len (var 0))

theorem OkBoolE_eval (x : ℕ) : OkBoolE.eval ![x] = if okP x then 1 else 0 := by
  rw [OkBoolE, eval_AllE]
  simp [okP, isLtNat]

/-- Validity of a `Desc` code, arity 1. -/
def ValidDescE : Ex 1 :=
  AllE (mul (lt (unp1 (unp2 (nth (unp2 (unp2 (var 1))) (var 0)))) (cst 3))
      (AllE (lt (unp2 (nth (unp1 (unp2 (unp2 (nth (unp2 (unp2 (var 2))) (var 1))))) (var 0))) (cst 3))
        (len (unp1 (unp2 (unp2 (nth (unp2 (unp2 (var 1))) (var 0))))))))
    (len (unp2 (unp2 (var 0))))

theorem ValidDescE_eval (e : ℕ) : ValidDescE.eval ![e] = if (decode (α := Desc) e).isSome then 1 else 0 := by
  rw [ValidDescE, eval_AllE]
  have hiff : (∀ i < (len (unp2 (unp2 (var 0)))).eval ![e],
      (mul (lt (unp1 (unp2 (nth (unp2 (unp2 (var 1))) (var 0)))) (cst 3))
      (AllE (lt (unp2 (nth (unp1 (unp2 (unp2 (nth (unp2 (unp2 (var 2))) (var 1))))) (var 0))) (cst 3))
        (len (unp1 (unp2 (unp2 (nth (unp2 (unp2 (var 1))) (var 0)))))))).eval (vecCons i ![e]) ≠ 0) ↔
      ValidDescP e := by
    simp only [ValidDescP, isSome_entry]
    apply forall_congr'; intro i
    simp only [eval, eval_AllE, eval_unp1, eval_unp2, eval_nth, eval_len, eval_cst, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    apply imp_congr_right; intro _
    by_cases h1 : (Nat.unpair (Nat.unpair (hdN (cur (Nat.unpair (Nat.unpair e).2).2 i))).2).1 < 3 <;>
      simp [isLtNat, h1]
  by_cases h : (decode (α := Desc) e).isSome
  · rw [if_pos h, if_pos (hiff.mpr ((isSome_desc e).mp h))]
  · rw [if_neg h, if_neg (fun h' => h ((isSome_desc e).mpr (hiff.mp h')))]

/-- **The pinned characteristic program of `acceptsWithin`**, arity 3 `(e, x, t)`. -/
def AccE : Ex 3 :=
  mul (mul (app1 ValidDescE (var 0)) (app1 OkBoolE (var 1)))
    (letE (mul (eq (unp1 (unp1 (var 0))) zero) (eq (unp2 (var 0)) (cst 3)))
      (app3 SimE (var 2) (var 0) (var 1)))

theorem encode_map_eBit (w : List Bool) : encode (w.map (fun b => (eBit : Bool ↪ ℕ) b)) = encode w := by
  rw [enc_list_map w]
  congr 1
  apply List.map_congr_left
  intro b _; cases b <;> rfl

theorem isSome_listBool (x : ℕ) : (decode (α := List Bool) x).isSome ↔ okP x := by
  have := decode_list_length x
  cases h : decode (α := List Bool) x <;> by_cases hp : okP x <;> simp_all

theorem acc_final (c : SCfg × List ℕ) :
    (Nat.unpair (encode c.1)).1.isEqNat 0 * (encode c.2.reverse).isEqNat 3 =
      cond (decide ((c.2, c.1.state.isNone) = ([(eBit : Bool ↪ ℕ) true], true))) 1 0 := by
  obtain ⟨cfg, out⟩ := c
  have h3 : (3 : ℕ) = encode ([1] : List ℕ) := rfl
  have hrev : out.reverse = [1] ↔ out = [1] := by
    constructor
    · intro h; have := congrArg List.reverse h; simpa using this
    · intro h; simp [h]
  have hst : encode cfg.state = 0 ↔ cfg.state = none := by
    cases cfg.state <;> simp
  have hb : (eBit : Bool ↪ ℕ) true = 1 := rfl
  simp only [enc_scfg, Nat.unpair_pair, hb]
  rw [h3]
  have hne : encode out.reverse = encode ([1] : List ℕ) ↔ out = [1] :=
    Encodable.encode_inj.trans hrev
  rw [← h3] at hne ⊢
  by_cases hs : cfg.state = none <;> by_cases ho : out = [1]
  · simp [isEqNat, hs, ho]; rfl
  · have : ¬ encode out.reverse = 3 := fun h => ho (hne.mp h)
    simp [isEqNat, hs, ho, this]
  · have : ¬ encode cfg.state = 0 := fun h => hs (hst.mp h)
    simp [isEqNat, hs, ho, this]
  · have : ¬ encode cfg.state = 0 := fun h => hs (hst.mp h)
    simp [isEqNat, hs, ho, this]

theorem AccE_eval (e x t : ℕ) : AccE.eval ![e, x, t] = acceptsChar (List.Vector.ofFn ![e, x, t]) := by
  simp only [AccE, eval, eval_app1, eval_app3, eval_letE, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, ValidDescE_eval, OkBoolE_eval]
  simp only [acceptsChar, List.Vector.get_ofFn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, acceptsWithinCheck]
  cases hd : decode (α := Desc) e with
  | none => simp
  | some d =>
    cases hw : decode (α := List Bool) x with
    | none =>
      have : ¬ okP x := fun h => by have := (isSome_listBool x).mpr h; rw [hw] at this; cases this
      simp [this]
    | some w =>
      have hok : okP x := (isSome_listBool x).mp (by rw [hw]; rfl)
      have he : encode d = e := decEnc_desc e d hd
      have hx : encode w = x := decEnc_list decEnc_bool x w hw
      subst he hx
      have e1 : ((if (some d).isSome = true then (1:ℕ) else 0) * if okP (encode w) then 1 else 0) = 1 := by
        rw [if_pos hok]; rfl
      rw [e1, one_mul, ← encode_map_eBit w, SimE_eval]
      change _ = cond (decide (universal (d, w.map (fun b => (eBit : Bool ↪ ℕ) b), t) = ([eBit true], true))) 1 0
      simp only [universal, simulate]
      simp only [eval, eval_unp1, eval_unp2, eval_cst, Matrix.cons_val_zero, Nat.unpair_pair]
      exact acc_final _

end acc

end Ex

end PCNPStep2.Pin

namespace PCNPStep2.Pin

/-- **c_acc**: the explicit pinned `Code 3` computing `acceptsChar`. -/
def c_acc : Code 3 := Ex.AccE.code

theorem tot_c_acc : Tot c_acc (fun v => acceptsChar (List.Vector.ofFn v)) :=
  (Ex.tot_code Ex.AccE).of_eq fun v => by
    have hv : v = ![v 0, v 1, v 2] := by
      funext i; fin_cases i <;> rfl
    rw [hv, Ex.AccE_eval]

theorem c_acc_eval : c_acc.eval (fun v => Part.some (acceptsChar v)) :=
  eval_congr tot_c_acc fun v => by simp [List.Vector.ofFn_get]

end PCNPStep2.Pin
