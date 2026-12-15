/-
   pcnp_lean_complete 按三层分开写（。
  第 1 层：只由克莱规则推出（RuleTheorems.lean），不带 p。
  第 2 层：“= 已证”假设下（∀ p: 𝗭𝗙𝗖.Proof φ_Clay …）真正依赖交出的 M、k 的那些合取项。
  第 3 层：“≠ 已证”/ ≠ 子假设下：判定步 s 判定的就是 ∼T（第 4 环），以及 stuck_at_delivery 的 ≠ 端。
  pcnp_lean_complete 原样保留；这里不丢任何合取项：移到第 1 层的六项（无最大 n、实例长度无界、U 有限、一步一格、
  停机后不动、开始格局）在第 1 层对一切机器 / 一切 k 写出。目标仍是 P_C_NP_Core，这里不陈述也不推出它。
  无新 def/abbrev/编码。
-/
import PCNPStep2.RuleTheorems
import PCNPStep2.Complete

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 第 1 层：只由规则推出，没有 p、没有 = / ≠ 已证的假设（框架 hCon 只在第 1 环）。 -/
theorem layer1_rules (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    -- 无最大 n（L202、L272）
    (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
    -- 实例长度无界（L220–234、L520–526）
    (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) ∧
    -- 每个 k、每个 n 上 U 有限（L204–214）
    (∀ k n : ℕ, U k n < ⊤) ∧
    -- 一步一格（L196、L673），对任何机器
    (∀ (M : TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
      run M w (m + 1) = step M (run M w m) h) ∧
    -- 停机后不动（L196）
    (∀ (M : TuringMachine Bool) (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
      (run M w (m + j)).IsHalting) ∧
    -- 开始格局（L236–250、L339）
    (∀ (M : TuringMachine Bool) (w : List Bool), run M w 0 = init M w ∧ (run M w 0).state = M.q0) ∧
    -- 不锁 k（L301–311、L437），对任何机器
    (∀ (M : TuringMachine Bool) (k k' : ℕ), k ≤ k' → Delivered M k → Delivered M k') ∧
    -- / stmtF_task：每个 n 压得进 U；命题 A/A′/B 数值形式（L536、L550、L749）
    (∀ k : ℕ, ∀ x W : ℕ, ∃ r : ℚ, 0 < r ∧ r * (W : ℚ) ≤ (polyBound x k : ℚ)) ∧
    (∀ k : ℕ, ∀ r : ℚ, 0 < r → ∀ N : ℕ, ∃ x W : ℕ, N ≤ inputLen x ∧ (polyBound x k : ℚ) < r * (W : ℚ)) ∧
    -- 第 1 环框架
    (¬ ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ (𝗭𝗙𝗖 ⊢ ∼φ_Clay))) ∧
    -- 第 3 环：φ_Clay 逐字是 ∃e T(e)
    (Rewriting.emb φ_Clay =
      (∃¹ Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) : Proposition ℒₛₑₜ)) ∧
    -- 第 6 环数值层与这一步 t(P200）
    (∀ t x k e, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) ∧
    (∀ k x : ℕ, ∃ t, t = polyBound x k ∧ polyBoundGraph.Evalb (t :> ![x, k])) :=
  ⟨rule_no_largest_n, rule_instances_unbounded, rule_U_finite, rule_one_step_per_cell,
    rule_halting_persists, rule_run_start, rule_delivered_mono,
    fun k => (rule_every_n_fits k).1, fun k => (rule_propA k).2.2,
    rule_frame hCon, rule_target_is_rules_target, formula_step_t_is_target, target_requirement_holds⟩

/-- 第 2 层：“= 已证”假设下，真正依赖交出那一步给出的 M、k 的合取项（取自 pcnp_lean_complete，原稿行同彼处）。 -/
theorem layer2_eq_assumption (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          RunsInPolynomialTime M ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧
            tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length) ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            tM M (Cslib.Complexity.encCNF φ) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          (∀ N : ℕ, ∀ w : List Bool, w.length = N →
            ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k N) ∧
          (∀ (w : List Bool) (j : ℕ), (j : ENat) ≤ tM M w →
            ∃ c : ℕ, ((j + c : ℕ) : ENat) = tM M w ∧ (c : ENat) ≤ U k w.length) ∧
          (∀ k' : ℕ, k ≤ k' → Delivered M k') ∧
          (∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length) ∧
          (∀ (w : List Bool) (s : ℕ → ℕ) (i : ℕ), s i < s (i + 1) →
            ((s (i + 1) : ℕ) : ENat) ≤ tM M w →
            1 ≤ s (i + 1) - s i ∧ ((s (i + 1) - s i : ℕ) : ENat) ≤ U k w.length) ∧
          ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ Millennium.ClayPVersusNP) ∧
          (¬ M.IsHaltingState M.q0 ∧ ∀ w : List Bool, 1 ≤ tM M w ∧ tM M w ≤ U k w.length) ∧
          (∀ (w : List Bool) (b : ℕ), (b : ENat) ≤ tM M w → (b : ENat) ≤ U k w.length) := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, -, -, h4, h5, -, h6b, -, h7b, h8, -, -, hlen, h23, hkm, hseg,
    h5s, hZ, hR5, hCD⟩ := (pcnp_lean_complete hCon).1 p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, h1, hP, h4, h5, h6b, h7b, h8, hlen, h23, hkm, hseg, h5s, hZ, hR5, hCD⟩

/-- 第 3 层：“≠ 已证”/ ≠ 子假设下：任何判定步 s 判定的就是 ∼T（第 4 环）；以及 stuck_at_delivery 的 ≠ 端。 -/
theorem layer3_ne_assumption (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (∀ {ψ : Semiproposition ℒₛₑₜ 1}, ∀¹ ψ = Rewriting.emb (∼φ_Clay) →
      ψ = ∼(Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)) ∧
    (∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),
      ∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧
        (∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
          (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
          (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) q.derivation) ∧
        (𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP)) :=
  ⟨fun hψ => link4_judged_is_negT hψ, (stuck_at_delivery hCon).2⟩

/-- 三层合在一起（不丢合取项：第 2 层的 = 端与 stuck_at_delivery 的 = 端同 pcnp_lean_complete）。 -/
theorem pcnp_lean_layered (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    type_of% (layer1_rules hCon) ∧ type_of% (layer2_eq_assumption hCon) ∧
    type_of% (stuck_at_delivery hCon).1 ∧ type_of% (layer3_ne_assumption hCon) :=
  ⟨layer1_rules hCon, layer2_eq_assumption hCon, (stuck_at_delivery hCon).1, layer3_ne_assumption hCon⟩

end PCNPStep2

#print axioms PCNPStep2.layer1_rules
#print axioms PCNPStep2.layer2_eq_assumption
#print axioms PCNPStep2.layer3_ne_assumption
#print axioms PCNPStep2.pcnp_lean_layered
