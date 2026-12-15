/-
  W_0、C(W_i)、|C(W_i)| 在 E 里的写法，以及接到 8.2 撞回的那一条（陈述稿，过目前不证）。
  全部只用 E 已有的东西：Env.run / Env.tM（Cook 1.2、§1 的 t_M(w)）。不立新类型、新关系、新公理。
  原稿：命题 D（L580）去执行是把 R 按 n 压到不超过 U，那是计算；2.3（L297）|C(X)| 是这次压缩
  自己作为一次计算所带的计算量；2.3.2 第五步（L329）W_{i+1}=|C(W_i)|；命题 F（L590–603）；
  命题 G（L617–623）不把 t_i 当成最后的 T_M；L609 声称多项式时间做 SAT 的机器在 8.2 被撞回。
  不可能开一个本身体积是 0 的计算规则（|C(X)| ≥ 1）；压缩没有最小值
  （说的是压缩程度，W_i 不写成递减）；神奇捷径做的就是式子那份工作。
  无 sorry、无公理、无证明。
-/
import PCNPStep2.Delivery
import PCNP.Environment

namespace PCNPStep2.Compression

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open PCNPStep2 (StepOf)

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- U = n^k + k（Cook 1.3 的那一截，rfl 展开为 `RunsInPolynomialTime` 里的右端）。 -/
abbrev U (k n : ℕ) : ENat := ((n ^ k + k : ℕ) : ENat)

/-- 一次计算：E 里的一台机器和一个输入（Cook 1.2：由开始格局出发的唯一格局序列）。 -/
abbrev Run (σ : Type) [DecidableEq σ] [Fintype σ] := Σ _M : TuringMachine σ, List σ

/-- 一次计算的计算量：就是 E 的 t_M(w)。 -/
noncomputable abbrev amount (r : Run σ) : ENat := tM r.1 r.2

/-- W_0：交出的那台机器 M 在输入 w 上真正要走的计算的计算量。 -/
noncomputable abbrev W0 (M : TuringMachine σ) (w : List σ) : ENat := tM M w

/-- 计算环节：`exec i` 是去执行 C(W_i) 的那一次计算（命题 D、2.3.2 第五步）。
  W_{i+1} = |C(W_i)| = 这次计算自己的计算量。 -/
noncomputable def W (M : TuringMachine σ) (w : List σ) (exec : ℕ → Run σ) : ℕ → ENat
  | 0 => W0 M w
  | i + 1 => amount (exec i)

/-- 𝓡 在第 i 次上的要求：C(W_i) ≤ U。这是要求，不是已经成立的结论。 -/
abbrev Req (M : TuringMachine σ) (w : List σ) (exec : ℕ → Run σ) (k n i : ℕ) : Prop :=
  W M w exec i ≤ U k n

/-- |C(X)| ≥ 1：去执行的那次计算不是 0 步，即开始格局不是停机格局。 -/
abbrev Works (r : Run σ) : Prop := ¬ (init r.1 r.2).IsHalting

/-- 命题 F：对一切 i，W_{i+1} = |C(W_i)|，这一次计算量至少一步，并且同一个要求
  C(W_{i+1}) ≤ U 照样落在它上面（同一句话，不是另一条规则）。不写 W 递减。 -/
abbrev PropF : Prop :=
  ∀ (M : TuringMachine σ) (w : List σ) (exec : ℕ → Run σ), (∀ i, Works (exec i)) →
    ∀ k n i, W M w exec (i + 1) = amount (exec i) ∧ 1 ≤ W M w exec (i + 1) ∧
      (Req M w exec k n (i + 1) ↔ amount (exec i) ≤ U k n)

/-- “第 i 次是最后一次、不必再压”：要求在 i 上，而 i+1 上不再有要求。
  (认可的写法：Req i ∧ ¬ Req (i+1)。） -/
abbrev LastAt (M : TuringMachine σ) (w : List σ) (exec : ℕ → Run σ) (k n i : ℕ) : Prop :=
  Req M w exec k n i ∧ ¬ Req M w exec k n (i + 1)

/-- 命题 F 的“没有一个 i 是最后一次”。 -/
abbrev NoLast : Prop :=
  ∀ (M : TuringMachine σ) (w : List σ) (exec : ℕ → Run σ) k n i, ¬ LastAt M w exec k n i

/-- 接桥（8.2、L609、命题 G）：E 里一个不含切的 φ_Clay 证明里，exs 交出 t 的那一步，
  就是把计算环节里的某一个 i 当成最后一次。 -/
abbrev Link_8_2 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
    ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
      (s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      ∃¹ ψ = Rewriting.emb φ_Clay → StepOf (LK.Derivation.exs s) p.derivation →
        ∃ (M : TuringMachine σ) (w : List σ) (exec : ℕ → Run σ) (k n i : ℕ),
          LastAt M w exec k n i

end PCNPStep2.Compression
