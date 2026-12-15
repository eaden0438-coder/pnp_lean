import PCNPStep2.HybridStop

/-!
  2.2.1 八步（L184–218）逐条核对(的对照）。
  主语是交出那一步交出的这台 M（8.2 L823：给出它就是给出神奇捷径），由 delivery_is_shortcut、
  satDeciderOfClay 取出 M、k。每条都是无前提的引理：只由交出那一步出发，不另立对象。
  无 sorry、无新 def/abbrev/编码，不引用 archive-detours。
  这里不陈述也不推出 P_C_NP_Core、Bounce_8_2、Bounce_8_3。
  引擎一半不写成“run 永不停机”（L623、L829）。层 (2) 是任务本身，这台 M 必须完成它，但 M 不是它。
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 第一（L192，Cook 1.3，2.1）：交出的 M 上，真正去做那件事的计算的运行时间不超过 U = n^k+k。 -/
theorem step221_first :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ w : List Bool, tM M w ≤ U k w.length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  exact ⟨M, k, hdec, hk, fun w ↦
    (le_sSup ⟨w, rfl, rfl⟩ : tM M w ≤ TM M w.length).trans (hk w.length)⟩

/-- 第二（L194，1.6）：不另立对象。这台 M 是 8.2 交出的捷径（判定 SAT，L823）；它上面的
  `Delivered` 就是 1.3 对它自己的 T_M 所说的性质 `RunsInPolynomialTime`（层 (1)）。
  两层不并成一句：这里不把这一性质写成压缩，也不写成层 (2) 的任务。 -/
theorem step221_second :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧ RunsInPolynomialTime M := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  exact ⟨M, k, hdec, hk, (runsInPolynomialTime_iff_delivered M).mpr ⟨k, hk⟩⟩

/-- 第三（L196，Cook 1.2、1.1）：做成它的过程就是这台 M 自己的 run；没停机时下一格局就是一步
  step（一步一格）；停机以后格局序列不再动（f6919bb 的 h_third_step、h_third_halt）。 -/
theorem step221_third :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
            (run M w (m + j)).IsHalting) := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, ?_, ?_⟩
  · intro w m h
    show (if h' : (run M w m).IsHalting then run M w m else step M (run M w m) h') = _
    rw [dif_neg h]
  · intro w m j hm
    induction j with
    | zero => simpa using hm
    | succ j ih =>
      have e : run M w (m + (j + 1)) = run M w (m + j) := by
        change run M w ((m + j) + 1) = _
        simp only [run, ih, dite_true]
      rw [e]; exact ih

/-- 第四（L198，Cook 1.3）：这一过程的步数就是 t_M(w)（run 第一次停机的那一步），它在整段
  运行时间 T_M(|w|) 里，由 Delivered 必须 ≤ U。 -/
theorem step221_fourth :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧
            tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, fun w ↦ ?_⟩
  have hle : tM M w ≤ TM M w.length := le_sSup ⟨w, rfl, rfl⟩
  have hfin : tM M w ≤ U k w.length := hle.trans (hk w.length)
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
  have heq : tM M w = (Nat.find hne : ENat) := by
    apply le_antisymm
    · exact sInf_le ⟨Nat.find hne, Nat.find_spec hne, rfl⟩
    · unfold tM
      refine le_sInf ?_
      rintro _ ⟨j, hj, rfl⟩
      exact Nat.cast_le.mpr (Nat.find_min' hne hj)
  refine ⟨Nat.find hne, Nat.find_spec hne, fun j hj ↦ Nat.find_min hne hj, heq, hle, ?_⟩
  rw [← heq]; exact hfin

/-- 第五（L200）：n 已经出现在 U = n^k+k 里，并且对一切 n 成立（写成 n^k+k 原样）。 -/
theorem step221_fifth :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          ∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat) := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  exact ⟨M, k, hdec, hk⟩

/-- 第六（L202；引理 2–3 L520–526）：这个“对一切 n”就是自然数没有最大元：任给已经写完的 N，
  N+1 仍是自然数；并且有比 N 更长的 SAT 实例，交出的 M 在它上面仍要 ≤ U。 -/
theorem step221_sixth :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ N : ℕ, N < N + 1) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            tM M (Cslib.Complexity.encCNF φ) ≤ U k (Cslib.Complexity.encCNF φ).length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, fun N ↦ Nat.lt_succ_self N, fun N ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := encCNF_length_unbounded N
  exact ⟨φ, hφ, (le_sSup ⟨_, rfl, rfl⟩ : tM M _ ≤ TM M _).trans (hk _)⟩

/-- 第七（L204–214，1.1、1.3）：k 取定以后不随 n 改（∃ k 在 ∀ n 之前）；对某一个 n，n^k+k 有限；
  一步永远是一个 step；所以对每一个 n（每一个输入 w），这一次计算被压到 ≤ U 步内停机。
  压缩是这一步跟下来的，不是加进来的对象。 -/
theorem step221_seventh :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, fun n ↦ ENat.natCast_lt_top _, ?_, propA_run M k hk⟩
  intro w m h
  show (if h' : (run M w m).IsHalting then run M w m else step M (run M w m) h') = _
  rw [dif_neg h]

/-- 第八（L216，“由第六和第七”；原稿此处未展开，推导取自（11-30 05:09–05:12）、
  （11-30 00:06）、（11-29 12:27）、（12-02 13:21））：每一个 n 仍是白盒、是有限的具体长度，
  对这一个 n 压进 U 就是对这一个有限长度去做（U k n < ⊤：趋近于，不是已经无限压缩）；n 没有固定的
  大小范围，任给已经写完的 N 都有更长的实例，交出的 M 在它上面仍用同一个不随 n 改变的 k 压到 ≤ U 步内
  停机并给出判定。随着 n 的数值越大，这一压缩趋近于无限压缩；主语是这一压缩，不是 n。 -/
theorem step221_eighth :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, hk, fun n ↦ ENat.natCast_lt_top _, fun N ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := encCNF_length_unbounded N
  exact ⟨φ, hφ, propA_run M k hk _⟩

/-- 碰撞段（L220–234）：同一台交出的 M、同一个 k 上，两边碰到一起。
  数学本身一边（L226，第六）：没有最大的自然数，任给 N 有更长的 SAT 实例。
  克莱规则一边（L228，1.1–1.3）：一步一格是 step（1.1）；格局序列本身、停机后不动（1.2）；
  对一切 n，T_M(n) ≤ n^k+k（1.3）。碰到一起（L232，第三、第四、第七）：对每一个输入，这一次计算
  在 ≤ U 步内停机，步数就是 t_M(w)。压缩不是另加的对象(第七）。 -/
theorem collision_221 :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          -- 数学本身一边（L226）
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) ∧
          -- 克莱规则一边（L228）
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
            (run M w (m + j)).IsHalting) ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          -- 碰到一起（L232）
          ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ tM M w = (m : ENat) ∧
            (m : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  refine ⟨M, k, hdec, encCNF_length_unbounded, ?_, ?_, hk, fun w ↦ ?_⟩
  · intro w m h
    show (if h' : (run M w m).IsHalting then run M w m else step M (run M w m) h') = _
    rw [dif_neg h]
  · intro w m j hm
    induction j with
    | zero => simpa using hm
    | succ j ih =>
      have e : run M w (m + (j + 1)) = run M w (m + j) := by
        change run M w ((m + j) + 1) = _
        simp only [run, ih, dite_true]
      rw [e]; exact ih
  · have hle : tM M w ≤ TM M w.length := le_sSup ⟨w, rfl, rfl⟩
    have hfin : tM M w ≤ U k w.length := hle.trans (hk w.length)
    have hne : ∃ n, (run M w n).IsHalting := by
      obtain ⟨m, hm, _⟩ := propA_run M k hk w
      exact ⟨m, hm⟩
    classical
    have heq : tM M w = (Nat.find hne : ENat) := by
      apply le_antisymm
      · exact sInf_le ⟨Nat.find hne, Nat.find_spec hne, rfl⟩
      · unfold tM
        refine le_sInf ?_
        rintro _ ⟨j, hj, rfl⟩
        exact Nat.cast_le.mpr (Nat.find_min' hne hj)
    exact ⟨Nat.find hne, Nat.find_spec hne, heq, heq ▸ hfin⟩

end PCNPStep2

#print axioms PCNPStep2.step221_first
#print axioms PCNPStep2.step221_second
#print axioms PCNPStep2.step221_third
#print axioms PCNPStep2.step221_fourth
#print axioms PCNPStep2.step221_fifth
#print axioms PCNPStep2.step221_sixth
#print axioms PCNPStep2.step221_seventh
#print axioms PCNPStep2.step221_eighth
#print axioms PCNPStep2.collision_221

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 2.2.1 八步与碰撞段（L184–234）在同一台交出的 M、同一个 k 上（只从交出那一步取一次 M、k）。
  第一 L192；第二 L194；第三 L196；第四 L198；第五 L200；第六 L202；第七 L204–214；
  第八 L216（原稿此处未展开；推导取自）；碰撞 L220–234。 -/
theorem steps221_one_M :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          -- 第一（L192）
          Delivered M k ∧ (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          -- 第二（L194）
          RunsInPolynomialTime M ∧
          -- 第三（L196）
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
            (run M w (m + j)).IsHalting) ∧
          -- 第四（L198）
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧
            tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length) ∧
          -- 第五（L200）
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          -- 第六（L202）
          (∀ N : ℕ, N < N + 1) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            tM M (Cslib.Complexity.encCNF φ) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- 第七（L204–214）
          (∀ n : ℕ, U k n < ⊤) ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          -- 第八（L216）
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- 碰撞（L220–234）：数学本身一边
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) := by
  intro p _ _ _ _ _ _ _
  obtain ⟨M, k, hdec, hk⟩ := satDeciderOfClay (delivery_is_shortcut ⟨p⟩)
  have h1 : ∀ w : List Bool, tM M w ≤ U k w.length := fun w ↦
    (le_sSup ⟨w, rfl, rfl⟩ : tM M w ≤ TM M w.length).trans (hk w.length)
  have h3a : ∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
      run M w (m + 1) = step M (run M w m) h := by
    intro w m h
    show (if h' : (run M w m).IsHalting then run M w m else step M (run M w m) h') = _
    rw [dif_neg h]
  have h3b : ∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
      (run M w (m + j)).IsHalting := by
    intro w m j hm
    induction j with
    | zero => simpa using hm
    | succ j ih =>
      have e : run M w (m + (j + 1)) = run M w (m + j) := by
        change run M w ((m + j) + 1) = _
        simp only [run, ih, dite_true]
      rw [e]; exact ih
  have h4 : ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
      (∀ j < m, ¬ (run M w j).IsHalting) ∧
      tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length := by
    intro w
    have hle : tM M w ≤ TM M w.length := le_sSup ⟨w, rfl, rfl⟩
    have hne : ∃ n, (run M w n).IsHalting := by
      obtain ⟨m, hm, _⟩ := propA_run M k hk w
      exact ⟨m, hm⟩
    classical
    have heq : tM M w = (Nat.find hne : ENat) := by
      apply le_antisymm
      · exact sInf_le ⟨Nat.find hne, Nat.find_spec hne, rfl⟩
      · unfold tM
        refine le_sInf ?_
        rintro _ ⟨j, hj, rfl⟩
        exact Nat.cast_le.mpr (Nat.find_min' hne hj)
    exact ⟨Nat.find hne, Nat.find_spec hne, fun j hj ↦ Nat.find_min hne hj, heq, hle,
      heq ▸ h1 w⟩
  refine ⟨M, k, hdec, hk, h1, (runsInPolynomialTime_iff_delivered M).mpr ⟨k, hk⟩, h3a, h3b,
    h4, hk, fun N ↦ Nat.lt_succ_self N, fun N ↦ ?_, fun n ↦ ENat.natCast_lt_top _,
    propA_run M k hk, fun N ↦ ?_, encCNF_length_unbounded⟩
  · obtain ⟨φ, hφ⟩ := encCNF_length_unbounded N
    exact ⟨φ, hφ, h1 _⟩
  · obtain ⟨φ, hφ⟩ := encCNF_length_unbounded N
    exact ⟨φ, hφ, propA_run M k hk _⟩

end PCNPStep2

#print axioms PCNPStep2.steps221_one_M
