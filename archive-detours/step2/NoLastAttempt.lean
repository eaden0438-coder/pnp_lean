/-
   新 LastAt（Req i ∧ ¬ Req (i+1)）之下：“没有最后一次”与接桥各自在 E 里等于什么。
  只用 E 已有的 Env.tM / Req / W；不造任何具体机器，不拿任何已给的机器作反例或检验。
  无 sorry、无新公理、无新定义。Lean 停下的位置见 STEP2_FI_DESIGN.md §31。
-/
import PCNPStep2.BounceAttempt

open Env FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace PCNPStep2.Compression

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- “没有最后一次”就是“不存在最后一次”。 -/
theorem noLast_iff_not_exists :
    NoLast (σ := σ) ↔ ¬ ∃ (M : TuringMachine σ) (w : List σ) (exec : ℕ → Run σ) (k n i : ℕ),
      LastAt M w exec k n i := by
  constructor
  · rintro h ⟨M, w, exec, k, n, i, hL⟩; exact h M w exec k n i hL
  · intro h M w exec k n i hL; exact h ⟨M, w, exec, k, n, i, hL⟩

/-- “没有最后一次”在 E 里逐字等于：对每个 k、n，只要有一次计算的计算量落在 U k n 之内，
  则每一次计算的计算量都落在 U k n 之内。 -/
theorem noLast_iff_all_runs :
    NoLast (σ := σ) ↔
      ∀ k n : ℕ, (∃ r : Run σ, amount r ≤ U k n) → ∀ r : Run σ, amount r ≤ U k n := by
  constructor
  · rintro h k n ⟨⟨M, w⟩, hr⟩ r
    by_contra hc
    exact h M w (fun _ ↦ r) k n 0 ⟨hr, hc⟩
  · rintro h M w exec k n i ⟨hi, hni⟩
    apply hni
    cases i with
    | zero => exact h k n ⟨⟨M, w⟩, hi⟩ (exec 0)
    | succ j => exact h k n ⟨exec j, hi⟩ (exec (j + 1))

/-- 接桥在 E 里等于：𝗭𝗙𝗖 证出 φ_Clay，则“没有最后一次”不成立。 -/
theorem link_iff_provable_imp_not_noLast :
    Link_8_2 (σ := σ) ↔ ((𝗭𝗙𝗖 ⊢ φ_Clay) → ¬ NoLast (σ := σ)) := by
  rw [noLast_iff_not_exists, not_not]
  constructor
  · intro hL h
    obtain ⟨p, hp⟩ := exists_cutFree_proof h
    obtain ⟨Γ, ψ, t, s, hψ, hs⟩ := delivery_8_2 p hp
    exact hL p hp Γ ψ t s hψ hs
  · intro h p _ _ _ _ _ _ _
    exact h ⟨p⟩

/-- “没有最后一次”与接桥一起给出 8.2 撞回（不要求 Works）。 -/
theorem bounce_8_2_of_noLast_link (hN : NoLast (σ := σ)) (hL : Link_8_2 (σ := σ)) :
    Bounce_8_2 :=
  bounce_of_link hN hL

end PCNPStep2.Compression

#print axioms PCNPStep2.Compression.noLast_iff_not_exists
#print axioms PCNPStep2.Compression.noLast_iff_all_runs
#print axioms PCNPStep2.Compression.link_iff_provable_imp_not_noLast
#print axioms PCNPStep2.Compression.bounce_8_2_of_noLast_link
