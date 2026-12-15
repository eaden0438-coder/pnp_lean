/-
  原组装（59c05f9 / bee86cd / 731c1ae / 8b54e7e）不动：前段 交出 → satDeciderOfClay；
  后段 没有最后一轮 + T_M ≤ U → 撞回。人为的 `Rounds`/`PropF_own` 换成格局序列本身的段（Cook 1.2）：
  分段点 s : ℕ → ℕ 严格递增、s 0 = 0，每段结束时 run M w (s i) 不停机。无新定义、无 sorry。
-/
import PCNPStep2.ClayBound
import PCNPStep2.Delivery

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- Cook 1.2：停机格局之后 run 不再动（`run` 的定义）。 -/
theorem run_halt_persist (M : TuringMachine σ) (w : List σ) :
    ∀ m j, (run M w m).IsHalting → (run M w (m + j)).IsHalting := by
  intro m j hm
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    have e : run M w (m + (j + 1)) = run M w (m + j) := by
      change run M w ((m + j) + 1) = _
      simp only [run, ih, dite_true]
    rw [e]; exact ih

/-- 命题 A（L540–544，Cook 1.2/1.3）：交出的 M 在每个输入上，其格局序列本身在某个 m ≤ U 步停机。 -/
theorem propA_run (M : TuringMachine σ) (k : ℕ) (hk : Delivered M k) (w : List σ) :
    ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length := by
  have hfin : tM M w ≤ U k w.length :=
    (le_sSup ⟨w, rfl, rfl⟩ : tM M w ≤ TM M w.length).trans (hk w.length)
  have hne : ∃ n, (run M w n).IsHalting := by
    by_contra h
    push Not at h
    have : tM M w = ⊤ := by
      unfold tM
      have e : {n : ℕ | (run M w n).IsHalting} = ∅ := by ext n; simp [h n]
      rw [e, Set.image_empty, sInf_empty]
    rw [this] at hfin
    exact absurd (lt_of_le_of_lt hfin (ENat.natCast_lt_top _)) (lt_irrefl _)
  classical
  refine ⟨Nat.find hne, Nat.find_spec hne, le_trans ?_ hfin⟩
  unfold tM
  refine le_sInf ?_
  rintro _ ⟨j, hj, rfl⟩
  exact Nat.cast_le.mpr (Nat.find_min' hne hj)

/-- 后段（= 59c05f9 的 bounceRounds_8_2，同一脚本，Rounds/PropF_own 换成 run 上的段）：
  每段 ≥ 1 步、每段结束都不停机（没有最后一轮），与 T_M ≤ U 冲突。 -/
theorem bounce_segments (M : TuringMachine σ) (k : ℕ) (hk : Delivered M k)
    (w : List σ) (s : ℕ → ℕ) (hmono : StrictMono s)
    (hF : ∀ i, ¬ (run M w (s i)).IsHalting) : False := by
  have never : ∀ m, ¬ (run M w m).IsHalting := by
    intro m hm
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hmono.id_le m)
    exact hF m (hj ▸ run_halt_persist M w m j hm)
  obtain ⟨m, hm, -⟩ := propA_run M k hk w
  exact never m hm

/-- 组装：中段（交出 ⇒ 交出的 M 在某个 w 的格局序列上有没有最后一轮的段）⇒ Bounce_8_2。
  中段写成显式前提（逐字是 8b54e7e 的 RoundsOfDelivery，Rounds/PropF_own 展开到 run）。 -/
theorem bounce_8_2_of_middle
    (hmid : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
        ∃¹ ψ = Rewriting.emb φ_Clay → StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (M : TuringMachine Bool) (k : ℕ),
            (∀ φ : Cslib.Logic.PL.CNF ℕ,
              Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
            Delivered M k ∧
            ∃ (w : List Bool) (s : ℕ → ℕ), StrictMono s ∧ s 0 = 0 ∧
              ∀ i, ¬ (run M w (s i)).IsHalting) :
    Bounce_8_2 := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, -, hk, w, s, hmono, -, hF⟩ := hmid p hp Γ ψ t d hψ hs
  exact bounce_segments M k hk w s hmono hF

/-- 中段的结论自带 `Delivered M k`，而 `propA_run` 由它给出每个 w 上都在 U 内停机；
  所以中段的 run 结论对交出的那台 M 不能成立：中段 ⇔ Bounce_8_2 本身。 -/
theorem middle_iff_bounce_8_2 :
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
        ∃¹ ψ = Rewriting.emb φ_Clay → StepOf (LK.Derivation.exs d) p.derivation →
          ∃ (M : TuringMachine Bool) (k : ℕ),
            (∀ φ : Cslib.Logic.PL.CNF ℕ,
              Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
            Delivered M k ∧
            ∃ (w : List Bool) (s : ℕ → ℕ), StrictMono s ∧ s 0 = 0 ∧
              ∀ i, ¬ (run M w (s i)).IsHalting) ↔ Bounce_8_2 := by
  refine ⟨bounce_8_2_of_middle, fun hB p hp Γ ψ t d hψ hs => (hB p hp Γ ψ t d hψ hs).elim⟩

end PCNPStep2

#print axioms PCNPStep2.propA_run
#print axioms PCNPStep2.bounce_segments
#print axioms PCNPStep2.bounce_8_2_of_middle
#print axioms PCNPStep2.middle_iff_bounce_8_2
