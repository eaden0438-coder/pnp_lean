/-
  把计算环节的轮次写成交出的那台 M 在 w 上的“同一次计算”里首尾相接的段（陈述稿，过目前不证）。
  对应：原稿 8.2（L821–823：交出 = 就是交出神奇捷径，命题 A、A′、B、F、I 落在它身上）、
  2.2（L236–250：压缩过程本身就是这次计算）、2.3.2 第五步（L329）、命题 F（L590–603）、
  质疑段（L605–613）、LOGIC_ANCHOR.md §4.2、§4.5、§4.7； （|C| ≥ 1）。
  第 i 轮占这一次计算的步数区间 [s i, s (i+1))，每一轮至少一步；
  第 0 轮压那件事（n 的工作），第 1 轮是执行这一压缩所花的步，第 2 轮是压这些步所花的步，如此下去。
  各轮是同一次计算里互不相交的段，不是各自整个 ⟨M, w⟩（RoundsOwn 已作废）。
  只用 E 已有的：Env.run、Env.Config.IsHalting、Env.tM、Env.TM、U、Delivered。全是 abbrev。
  无 sorry、无新公理、无证明；只写陈述。
-/
import PCNPStep2.RoundsOwn

namespace PCNPStep2.Compression

open Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- 轮次的分界：`s i` 是第 i 轮开始的步数（第 0 轮从第 0 步起），严格递增，
  所以第 i 轮占 [s i, s (i+1))，每一轮至少一步：|C| ≥ 1）。 -/
abbrev Rounds (s : ℕ → ℕ) : Prop := StrictMono s ∧ s 0 = 0

/-- 第 i 轮这一段的步数（只是 `s` 的差，不是新对象）。 -/
abbrev RoundSteps (s : ℕ → ℕ) (i : ℕ) : ℕ := s (i + 1) - s i

/-- 命题 F 落在交出的那台 M 自己的这一次计算上（8.2：交出它就是交出神奇捷径）：
  每一轮结束时（第 s i 步）这次计算还没有停机，所以下一轮存在，没有最后一轮。 -/
abbrev PropF_own (M : TuringMachine σ) (w : List σ) (s : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, ¬ (run M w (s i)).IsHalting

/-- 撞回 8.2（陈述）：交出的 M 满足对着 U 的界（`Delivered M k`，来自 ClayPVersusNP，见
  `delivered_of_clay`），若它的这一次计算被切成这样的轮次，并且每一轮结束时都还没停机，则矛盾。
  （即 `tM M w` 会是 ⊤，与 `tM M w ≤ U k w.length` 冲突。）不在这里证。 -/
abbrev BounceRounds_8_2 : Prop :=
  ∀ (M : TuringMachine σ) (k : ℕ), Delivered M k →
    ∀ (w : List σ) (s : ℕ → ℕ), Rounds s → PropF_own M w s → False

end PCNPStep2.Compression
