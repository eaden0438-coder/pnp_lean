import PCNPStep2.HybridStop
import PCNPStep2.MachineCodes

/-!
  8.2 链条第 4–5 步，证明一侧。只写陈述，不证。
  每个候选写成 `example : (S) → (S) := id`：Lean 只检查 S 是良构的命题，不证明 S，
  不引入 def/abbrev/编码，不用 sorry。
  链条：8.1 L819 → 8.2 L823“给出它就是给出神奇捷径”→ 命题 A → 命题 F 没有最后一次
  → 命题 G 第二层 L621–623 不把 t_i 当成最后的 T_M → 在交出那一步被撞回（L823）。
  φ_Clay = toSet σ_SAT，σ_SAT = ∃ e ∃ k ∀ x ∃ t (PolyBound(x,k,t) ∧ (AcceptsWithin(e,x,t) ↔ Sat(x)))
  （SigmaSAT.lean L19/L193）。最外层 exs 交出的项 t 就是机器码 e 的位置；
  ψ[t] 写的是“∃ k，最后的 T_M ≤ |x|^k + k”——这就是证明一侧的“交出最后的 T_M”（L823）。
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/- 候选 1（纯语法；= Bounce_8_2 逐字）。
   L819：一个仍在 E 里的证明走到要交出等于的那一步，都必须对着 U 说话；
   L823：在“要交出最后的 T_M”这一步被撞回去。
   诚实说明：要证它就是要证目标本身；里面没有任何对象指向 T_M、命题 F 或 G。
   形式上避开 L623（不说 run 不停机）与 L829（不说不存在机器），但只是把目标重说一遍。 -/
example :
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        ¬ StepOf (LK.Derivation.exs d) p.derivation) →
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        ¬ StepOf (LK.Derivation.exs d) p.derivation) := id

/- 候选 2（交出那一步的内容，经 d 的语义；最接近原稿顺序：2.2.1 八步 → 碰撞 → 2.3.2 第五步/命题 F
   → 8.2，因为它把“交出 t”和“t 所交出的最后的 T_M”放在同一句里）。
   子句：
   · StepOf (exs d) p.derivation —— 8.2 L823 交出那一步；
   · 对每个赋值 f，t 的值是某个 ℕ 码 e（Universe.ofNat e）—— 交出的项就是机器码的位置（L823“给出它”）；
   · ∃ k, ∀ x, (acceptsWithin e x (polyBound x k) ↔ SatNat x) —— ψ[t] 的内容：最后的 T_M ≤ |x|^k+k
     （L823“交出最后的 T_M，满足 U”；命题 G 第二层 L621–623 所说的“当成最后的 T_M”就是这一句）；
   · → False —— 与命题 F/G 撞上（L623“故不把 t_i 当成最后的 T_M”）。
   诚实说明：要证它，需要从“存在 e、k 使 e 在 |x|^k+k 步内判定 SAT”推出 False，
   即证明不存在这样的机器——这正是 L829 禁止的写法（“改写成已经证明不存在这样的机器”，即 ≠）。
   它避开 L623（不涉及 run 不停机），不避开 L829。命题 F/G 在 Lean 里没有对象碰到 e、k，用不上。 -/
example :
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∀ (f : ℕ → Universe.{0}) (e : ℕ),
          t.val (M := Universe.{0}) ![] f = Universe.ofNat e →
          (∃ k : ℕ, ∀ x : ℕ, (acceptsWithin e x (polyBound x k) ↔ SatNat x)) → False) →
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∀ (f : ℕ → Universe.{0}) (e : ℕ),
          t.val (M := Universe.{0}) ![] f = Universe.ofNat e →
          (∃ k : ℕ, ∀ x : ℕ, (acceptsWithin e x (polyBound x k) ↔ SatNat x)) → False) := id

/- 候选 3（交出的那条序列本身推不出）。
   子句：StepOf (exs d) p.derivation —— L823 交出那一步；
   ¬ Nonempty (⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄) —— 交出的序列（含 ψ[t]：最后的 T_M）在 E 里推不出（L823 被撞回）。
   诚实说明：前提里已有 d: ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄，结论与之矛盾，所以它就是“交出 ⇒ False”= 候选 1。
   要证它需要 ZFC 推不出某条序列这一类结论，强度与目标相同。形式上避开 L623、L829，但无新内容。 -/
example :
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation → ¬ Nonempty (⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄)) →
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation → ¬ Nonempty (⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄)) := id

end PCNPStep2
