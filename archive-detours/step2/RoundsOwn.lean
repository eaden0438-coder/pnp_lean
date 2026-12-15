/-
  【已作废 / SUPERSEDED】这里每一轮都是整个 ⟨M, w⟩ 重复一次，所以 W 塌成同一个数。
  交出 = 的那台机器由 8.2 就是神奇捷径，C 就作用在它自己这一次计算上；
  正确的写法是同一次计算里首尾相接的段（每段 ≥ 1 步），见 RoundsSeg.lean 与 RoundsDelivery.lean。
  文件原样保留，不再使用。
-/
/-
  把计算环节的每一轮 W_i 绑在“交出的那台捷径自己的计算”上（陈述稿，过目前不证 NoLastOwn、LinkOwn_8_2）。
  对应：LOGIC_ANCHOR.md §4.2（2.3.2 第五步 W_{i+1}=|C(W_i)|）、§4.5（命题 F、G）、§4.7（8.2）；
  原稿 2.2（L236–250：做成落在 U 之内的过程是“这个计算的格局序列的一段，或者本身就是一次计算”）、
  2.3.2 第二步（L322）、2.3.3（L333–335：压缩不是运行中另执行的一个操作）、
  命题 F（L590–603）、命题 G（L617–623）、8.1–8.2（L817–823）。
  不再有 Chain（另一台压缩机 Mc 加码）；不再有任何 Task 前提；
  W、Req、LastAt、U、Run、amount 一字不动，只改它们的 `exec` 绑在哪里。
  本文件新写的只有 abbrev，逐字展开为 E 里已有的东西；
  无 sorry、无新公理。证明的只有两条：Delivered 来自 ClayPVersusNP（delivered_of_clay）与装配。
-/
import PCNPStep2.BounceAttempt

namespace PCNPStep2.Compression

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open PCNPStep2 (StepOf Bounce_8_2 delivery_is_shortcut)

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- 交出的捷径对着 U 说的那句话（8.1，L817–819；Cook 1.3）：
  `T_M(n) ≤ n^k+k` 对一切 n。逐字就是 `RunsInPolynomialTime` 里 k 取定后的内容。 -/
abbrev Delivered (M : TuringMachine σ) (k : ℕ) : Prop := ∀ n : ℕ, TM M n ≤ U k n

/-- `Delivered` 就是 E 的 `RunsInPolynomialTime`（rfl）。 -/
theorem runsInPolynomialTime_iff_delivered (M : TuringMachine σ) :
    RunsInPolynomialTime M ↔ ∃ k, Delivered M k := Iff.rfl

/-- 每一次去做的计算，都是交出的那台 M 自己在输入 w 上的那一次计算 ⟨M, w⟩
  （2.2：过程不省去，做成落在 U 之内的过程就是这个计算本身；2.3.3：不另执行一个操作）。
  不是另一台机器，不是任意的 `exec`。 -/
abbrev Own (M : TuringMachine σ) (w : List σ) : ℕ → Run σ := fun _ ↦ ⟨M, w⟩

/-- 交出的那台 M 来自 ClayPVersusNP（不是前提）：对每个至少两个符号的字母表、每个 NP 里的语言 L，
  ClayPVersusNP 逼出一台 M 与 k，`Delivered M k`，且 M 接受的就是 L（SAT 是其中一个 L）。 -/
theorem delivered_of_clay (hC : Millennium.ClayPVersusNP) (hσ : 1 < Fintype.card σ)
    (L : Env.Language σ) (hL : L ∈ Env.NP σ) :
    ∃ (M : TuringMachine σ) (k : ℕ), Delivered M k ∧ acceptedLanguage M = L := by
  have h : Env.P σ = Env.NP σ := (Env.PeqNP_iff_ClayPVersusNP.mpr hC) σ hσ
  have hLP : L ∈ Env.P σ := h ▸ hL
  obtain ⟨M, ⟨k, hk⟩, hM⟩ := hLP
  exact ⟨M, k, hk, hM⟩

/-- 修订的“没有最后一次”：ClayPVersusNP 逼出的那台捷径（Delivered M k），在它自己的计算 ⟨M, w⟩ 上，
  对着 U 的长度取 w 的长度，没有任何一轮 i 是最后一次。
  每一轮的 Req 要从 `Delivered M k` 推出（= 从 ClayPVersusNP 推出，见 delivered_of_clay），
  不加任何别的前提；不在这里证。 -/
abbrev NoLastOwn : Prop :=
  Millennium.ClayPVersusNP →
    ∀ (M : TuringMachine σ) (k : ℕ), Delivered M k →
      ∀ (w : List σ) (i : ℕ), ¬ LastAt M w (Own M w) k w.length i

/-- 修订的接桥（8.2、命题 G）：E 里一个不含切的 φ_Clay 证明里 exs 交出 t 的那一步，
  就是把交出的那台捷径自己的计算里的某一轮 i 当成最后一次。不在这里证。 -/
abbrev LinkOwn_8_2 : Prop :=
  ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
    ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
      (s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
      ∃¹ ψ = Rewriting.emb φ_Clay → StepOf (LK.Derivation.exs s) p.derivation →
        ∃ (M : TuringMachine σ) (k : ℕ), Delivered M k ∧
          ∃ (w : List σ) (i : ℕ), LastAt M w (Own M w) k w.length i

/-- 装配：接桥加上没有最后一次，就是 8.2 撞回。ClayPVersusNP 由这个 φ_Clay 证明本身给出
  （`delivery_is_shortcut`），不另设前提。 -/
theorem bounce_8_2_of_own (hN : NoLastOwn (σ := σ)) (hL : LinkOwn_8_2 (σ := σ)) :
    Bounce_8_2 := by
  intro p hp Γ ψ t s hψ hstep
  obtain ⟨M, k, hd, w, i, h⟩ := hL p hp Γ ψ t s hψ hstep
  exact hN (delivery_is_shortcut ⟨p⟩) M k hd w i h

end PCNPStep2.Compression

#print axioms PCNPStep2.Compression.runsInPolynomialTime_iff_delivered
#print axioms PCNPStep2.Compression.delivered_of_clay
#print axioms PCNPStep2.Compression.bounce_8_2_of_own
