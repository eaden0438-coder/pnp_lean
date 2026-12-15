/-
  交出 = 的那台机器上的轮次（陈述稿，过目前不证）。
  对应：原稿 8.2（L821–823：交出它就是交出神奇捷径，命题 A、A′、B、F、I 落在它身上）、
  2.2（L236–250）、2.3.2 第五步（L329）、命题 F（L590–603）、质疑段（L605–613）；
   所需事实：下一轮存在、没有最后一轮；撞回在交出那一步；每轮 ≥ 1 步；
  神奇捷径做式子那份工作是必然事件，不是前提。
  交出的机器：一个不含切的 𝗭𝗙𝗖 ⊢ φ_Clay 证明里 exs 那一步交出的、判定 SAT 的机器（σ = Bool，
  输入是 SAT 实例的 encCNF 编码），对着 U 的界 `Delivered M k`。
  只用已有的：StepOf、IsCutFree、exs（Foundation/Delivery.lean）、Env.Accepts、Env.run、
  Env.Config.IsHalting、Env.TM、U、Delivered、Rounds、PropF_own（RoundsSeg.lean）、
  cslib 的 SAT、encCNF（φ_Clay 本身就是用它们写的）。全是 abbrev；无 sorry、无新公理、无证明。
-/
import PCNPStep2.RoundsSeg
import CslibFrontier.Computability.Complexity.Classes.P.Complement

namespace PCNPStep2.Compression

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open PCNPStep2 (StepOf Bounce_8_2)

/- 证明计划（只写陈述；顺序如下，全部作为定理证出，不作前提）：
  1. 定理 BounceRounds_8_2（RoundsSeg.lean）；
  2. 桥 SATDeciderOfClay（下面，只是要证的陈述）：ClayPVersusNP 给出 Env 里判定 SAT 的 M 与 k；
  3. 定理 RoundsOfDelivery，用 delivery_is_shortcut ⟨p⟩ 得到 ClayPVersusNP，再用第 2 条取出 M、k；
  4. 定理 Bounce_8_2：由 RoundsOfDelivery 与 BounceRounds_8_2 直接得到。 -/

/-- 轮次来自交出（陈述）。前提逐字就是 `Bounce_8_2` 的前提：E 里一个不含切的 φ_Clay 证明，
  以及其中 exs 交出的那一步。结论里的 M、k 都由这一步本身给出（8.2：交出它就是交出神奇捷径），
  不是外加的：M 在 Env 里判定 SAT（对一切 CNF 实例 φ，M 接受 encCNF φ 当且仅当 φ 可满足），
  M 对着 U 的界 `Delivered M k`，并且 M 在某个输入 w 上的那一次计算里有轮次 s
  （s 0 = 0，严格递增，每轮 ≥ 1 步），每一轮结束时这次计算都还没停机（命题 F）。不在这里证。 -/
abbrev RoundsOfDelivery : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
    ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
      (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      ∃¹ ψ = Rewriting.emb φ_Clay → StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∃ (w : List Bool) (s : ℕ → ℕ), Rounds s ∧ PropF_own M w s

/-- 桥（要证的陈述，不作前提）：ClayPVersusNP 给出 Env（Cook 1.1–1.3，Bool 字母表）里一台
  判定 SAT 的机器 M 与 k，`Delivered M k`。由 delivery_is_shortcut_SAT 的 SAT ∈ P encCNF
  与已有的 cslib ↔ Env 模拟证出。不在这里证。 -/
abbrev SATDeciderOfClay : Prop :=
  Millennium.ClayPVersusNP →
    ∃ (M : TuringMachine Bool) (k : ℕ),
      (∀ φ : Cslib.Logic.PL.CNF ℕ,
        Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
      Delivered M k

end PCNPStep2.Compression
