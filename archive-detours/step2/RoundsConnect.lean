/-
  连接陈述（陈述稿，过目前不证）：原稿 2.2（压缩过程就是这次计算本身）+ 命题 F，
  经 8.2 落在交出的那台 M 自己在工作输入 w（一个 SAT 实例的编码，对着 n 要压的那件事）上的这一次计算上。
  Compression.PropF 的记账：W_{i+1} = |C(W_i)| = amount (exec i)，1 ≤ W_{i+1}（Works），
  Req (i+1) ↔ amount (exec i) ≤ U。 修订：第 i 轮占 [s i, s (i+1))，|C(W_i)| 是这一段的步数
  RoundSteps s i；第 i+1 轮就是计算/读取这个时间的那一次计算（生成环 NextRoundReads），
  同一个 ≤ U 落在它上面；“没有最后一轮”由这一环推出，不另行断言。
  为什么不直接把 exec 填成段：`Run σ := Σ M, List σ`、`amount r := tM r.1 r.2` 总是从开始格局
  `init M w` 数起；run M w 中间从第 s i 步起的一段不是这个类型的值。填 exec i := ⟨M, w⟩ 就是
  RoundsOwn 的整段重复（已作废）。所以这里在计算量这一层逐项对上 PropF 的三条，不换机器。
  全是 abbrev，无 sorry、无新公理、无证明。
-/
import PCNPStep2.RoundsDelivery

namespace PCNPStep2.Compression

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open PCNPStep2 (StepOf)

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- 生成下一轮的那一环（2.2、2.3.2 第五步、命题 F）。第 i+1 轮
  （run M w 的第 s (i+1) 步到第 s (i+2) 步）就是计算/读取第 i 轮的时间 RoundSteps s i 的那一次计算：
  * 它是一次真正去做的计算（1.2，过程不省去；至少一步）：这一段里格局真的走了，
    第 s (i+1) 步与第 s (i+2) 步的格局不同；
  * 它算出/读到的就是第 i 轮的时间：到第 s (i+2) 步，带上（Cook 的 x y，`leftRev.reverse ++ right`）
    含着 RoundSteps s i 的二进制写法（cslib `encNat`，经 M 的 Σ ⊆ Γ 嵌入 `M.embed`），一格一位；
  * 同一个 ≤ U（hk 的 U k |w|）落在这一段上。
-/
abbrev NextRoundReads (M : TuringMachine Bool) (w : List Bool) (k : ℕ) (s : ℕ → ℕ) (i : ℕ) :
    Prop :=
  run M w (s (i + 1)) ≠ run M w (s (i + 2)) ∧
  ((Cslib.Encoding.encNat (RoundSteps s i)).map M.embed) <:+:
    ((run M w (s (i + 2))).leftRev.reverse ++ (run M w (s (i + 2))).right) ∧
  ((RoundSteps s (i + 1) : ℕ) : ENat) ≤ U k w.length

/-- 命题 F 落在 M 自己在 w 上的这一次计算上：轮次是首尾相接的段（Rounds），并且每一轮的时间
  都由下一轮去计算/读取（NextRoundReads）。“每一轮结束时还没停机”不在这里另写，它由这一环推出
  （见 PropF_own_of_reads）。 -/
abbrev PropF_run (M : TuringMachine Bool) (w : List Bool) (k : ℕ) (s : ℕ → ℕ) : Prop :=
  Rounds s ∧ ∀ i, NextRoundReads M w k s i

/-- 由那一环推出没有最后一轮（陈述，不在这里证）：下一轮真的走了格局，而停机格局保持不动
  （Cook 1.2，`run` 的定义），所以每一轮结束时这次计算都还没停机。 -/
abbrev PropF_own_of_reads : Prop :=
  ∀ (M : TuringMachine Bool) (w : List Bool) (k : ℕ) (s : ℕ → ℕ),
    PropF_run M w k s → PropF_own M w s

/-- 连接陈述：前提逐字是 `Bounce_8_2` 的前提（交出那一步）；M、k 由它给出（satDeciderOfClay ∘
  delivery_is_shortcut），工作输入 w 是某个 SAT 实例 φ 的编码 encCNF φ，
  M 在 w 上的这一次计算满足 PropF_run。不在这里证。 -/
abbrev ConnectOfDelivery : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
    ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
      (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      ∃¹ ψ = Rewriting.emb φ_Clay → StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∃ (φ : Cslib.Logic.PL.CNF ℕ) (s : ℕ → ℕ),
            PropF_run M (Cslib.Complexity.encCNF φ) k s

/- 计划（只写，不证）：
  * PropF_own_of_reads：第 i 轮结束（第 s i 步）若已停机，则停机保持，第 s (i+1) 步与 s (i+2) 步
    格局相同，与 NextRoundReads i 的第一条相冲突（i = 0 时 s 0 ≤ s 1，同样由保持推出）。
  * ConnectOfDelivery ⇒ RoundsOfDelivery：取出 M、k、hdec、hk、φ、s、PropF_run，
    令 w := encCNF φ，交出 ⟨M, k, hdec, hk, w, s, Rounds s, PropF_own_of_reads …⟩。
  * 证 ConnectOfDelivery 时：M、k、hdec、hk 照 satDeciderOfClay (delivery_is_shortcut ⟨p⟩)；
    s 由 M 在 encCNF φ 上的这一次计算按 2.2/2.3.2 第五步与 的生成环切段；
    每一段由下一段计算/读取它的时间，是要从交出那一步推出的内容（它与 hk 的冲突就是撞回）。
  * 然后 Bounce_8_2 由 RoundsOfDelivery 与 bounceRounds_8_2 得到。 -/

end PCNPStep2.Compression
