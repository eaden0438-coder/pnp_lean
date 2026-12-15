/-
   续：命题 F（L590–611）改写在交出的 M 自己那一次计算 run M w 的段上(只写陈述，不证）。
  W 0 = tM M w（L590/L603）；s 严格递增、s 0 = 0；第 i 段从 s i 到 s (i+1)，
  W (i+1) = s (i+1) - s i ≥ 1（W_{i+1} = |C(W_i)|，这段格局序列本身就是一次计算，Cook 1.2）；
  每段结束时还没停机（没有最后一次）；每段 ≤ U k |w|。
  中段不变（唯一前提是交出，结论 ¬ StepOf exs）。无新 def/abbrev/编码，无 sorry。
-/
import PCNPStep2.PropFMiddle

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 组装：命题 F（段形式，待证）+ 中段（待证）+ 已证各件 ⇒ Bounce_8_2。 -/
theorem bounce_8_2_of_propF_segments_middle
    (hF : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∃ (w : List Bool) (W : ℕ → ℕ) (s : ℕ → ℕ),
            (W 0 : ENat) = tM M w ∧
            StrictMono s ∧ s 0 = 0 ∧
            ∀ i : ℕ,
              W (i + 1) = s (i + 1) - s i ∧
              1 ≤ W (i + 1) ∧
              ¬ (run M w (s (i + 1))).IsHalting ∧
              (W (i + 1) : ENat) ≤ U k w.length)
    (hmid : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        ¬ StepOf (LK.Derivation.exs d) p.derivation) :
    Bounce_8_2 := by
  have _ := hF
  intro p hp Γ ψ t d hψ hs
  exact hmid p hp Γ ψ t d hψ hs

/-- 另证：段形式的命题 F 单独（不用中段）就给出 Bounce_8_2：
  段的终点不停机 + run 停机后不动（1.2）+ Delivered M k（T_M ≤ U）⇒ 冲突（bounce_segments）。 -/
theorem bounce_8_2_of_propF_segments
    (hF : ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∃ (w : List Bool) (W : ℕ → ℕ) (s : ℕ → ℕ),
            (W 0 : ENat) = tM M w ∧
            StrictMono s ∧ s 0 = 0 ∧
            ∀ i : ℕ,
              W (i + 1) = s (i + 1) - s i ∧
              1 ≤ W (i + 1) ∧
              ¬ (run M w (s (i + 1))).IsHalting ∧
              (W (i + 1) : ENat) ≤ U k w.length) :
    Bounce_8_2 := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, -, hk, w, W, s, -, hmono, -, hseg⟩ := hF p hp Γ ψ t d hψ hs
  refine bounce_segments M k hk w (fun i => s (i + 1)) (hmono.comp (strictMono_id.add_const 1)) ?_
  intro i
  exact (hseg i).2.2.1

end PCNPStep2

#print axioms PCNPStep2.bounce_8_2_of_propF_segments_middle
#print axioms PCNPStep2.bounce_8_2_of_propF_segments
