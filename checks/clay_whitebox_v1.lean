/- draft (statements; endpoint proofs sorry). “算完” read by the paper's white-box n (1.7 L154–166),
   layer (1)/(2) (命题 F remark L607–613) and the loop source (命题 F L596–603, 命题 I L645–647, L401).
   Self-check (see report): "no last round" here is the rule field `rule12_13`, i.e. the paper's reading of 1.2+1.3
   taken as a premise; it is not derived from polyBound / acceptsWithin.
   SELF-CHECK: cellDone_false uses only fields of R, never a, b, n, k, polyBound, m3_*: the clause is empty for every
   white-box n by the rule premise (point A), and the step trigger is the polyBoundGraph⇜[#0,a,b]⋏ρ shape (point B).
   N2/N3 not met; R is a premise beyond hCon. Not shipped as success; judges whether rule12_13 is Clay 1.2+1.3. -/
import PCNPStep2.ClayEnv
open FFL FFL.FirstOrder
namespace PCNPStep2

/-- The Clay rules as the paper reads them, on computations (not formulas). -/
structure ClayRulesW where
  /-- computations; `cell n k` = the computation the t cell asks for at the white-box n (a given length, 1.7 L160)
      and degree k. -/
  Comp : Type
  cell : ℕ → ℕ → Comp
  /-- 1.2 (L401 “把这个 n 上的计算压进多项式时间，这一动作本身仍是一次计算”; 命题 F L598 “C(W_i) 自己是一次计算”):
      executing the compression of c is itself a computation. -/
  exec : Comp → Comp
  /-- layer (2) (L611 “仍在 E 里，仍要对每一个 n 把那件事做成落在 U 之内”): still to be made to fit U. -/
  stillToFit : Comp → Prop
  /-- 2.2 (L182) + 1.3: the t cell's computation, at every white-box n, is layer (2). -/
  cell_layer2 : ∀ n k, stillToFit (cell n k)
  /-- 1.2 + 1.3 (命题 F L598 “这个计算量又包含在同一个要求里”; 命题 I L645 “执行这一压缩，还得 1 bit 1 bit 地读”):
      the execution of a layer-(2) compression is again layer (2). -/
  rule12_13 : ∀ c, stillToFit c → stillToFit (exec c)

/-- “这一格 t 算完” at white-box n, degree k (8.2 L823 “交出最后的 T_M”): some round of compression is the
    last one, i.e. its execution no longer has to be fit into U. -/
def cellDone (R : ClayRulesW) (n k : ℕ) : Prop :=
  ∃ i : ℕ, ¬ R.stillToFit (R.exec^[i] (R.cell n k))

/-- 命题 F (L596 “没有一个 i，使 W_i 已经是最后一次、不必再压”) at every white-box n, every k. -/
theorem cellDone_false (R : ClayRulesW) (n k : ℕ) : ¬ cellDone R n k := by
  rintro ⟨i, hi⟩
  apply hi
  clear hi
  induction i with
  | zero => exact R.cell_layer2 n k
  | succ i ih => rw [Function.iterate_succ_apply']; exact R.rule12_13 _ ih

/-- Clay-rule derivability with the white-box clause: a t-cell step (as in the earlier file) completes only if, at every
    white-box value n of its input term a (and value k of b), the cell is done (1.7 L164: “对一切 n” sweeps
    white-box n). -/
def ClayDerivesW (R : ClayRulesW) (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ p : 𝗣𝗔.Proof φ,
    LK.Derivation.IsCutFree p.derivation ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (τ : SyntacticTerm ℒₒᵣ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) : Semiproposition ℒₒᵣ 3)
              ⇜ ![#0, a, b]) ⋏ ρ)/[τ]⦄),
        StepOf (LK.Derivation.exs d) p.derivation →
          ∀ (e : Fin 1 → ℕ) (f : ℕ → ℕ),
            cellDone R (Semiterm.val (M := ℕ) e f a) (Semiterm.val (M := ℕ) e f b)) ∧
    (∀ (Γ : LK.Sequent ℒₒᵣ) (a b : SyntacticSemiterm ℒₒᵣ 1) (ρ : Semiproposition ℒₒᵣ 1)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (∼(((Rewriting.emb (polyBoundGraph : ArithmeticSemisentence 3) :
              Semiproposition ℒₒᵣ 3) ⇜ ![#0, a, b]) ⋏ ρ))⦄),
        StepOf (LK.Derivation.all s) p.derivation →
          ∀ (e : Fin 1 → ℕ) (f : ℕ → ℕ),
            cellDone R (Semiterm.val (M := ℕ) e f a) (Semiterm.val (M := ℕ) e f b))

/-- endpoints (proof would be: descent_eq / descent_ne of the earlier file, then cellDone_false). -/
theorem clayW_eq_end (R : ClayRulesW) (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesW R σ_SAT := by
  sorry
theorem clayW_ne_end (R : ClayRulesW) (hCon : Entailment.Consistent 𝗣𝗔) : ¬ ClayDerivesW R (∼σ_SAT) := by
  sorry

end PCNPStep2
#print axioms PCNPStep2.cellDone_false
