import PCNPStep2.Steps222

/-!
  2.4 与推理 1–6（L339–512）在交出的这台 M 上逐条核对（原稿顺序）。M、k 由 steps221_one_M 从同一个交出那一步取出。
  无 sorry、无新 def/abbrev/编码，不引用 archive-detours，不用已经给出的机器作检验。
  引擎一半不写成“run 永不停机”。层 (2)（计算环节 W_{i+1}=|C(W_i)|、没有最后一次，以及两种规则的循环）是任务本身，
  M 必须完成它但不是它；这些停在已记录的命题 F/G 停点，即 stuck_at_delivery，这里不另写。
  引理 1–5（L516–534）逐条就是推理 1–4（原稿“由推理 n。证完”），不另立定理。
  不陈述也不推出 P_C_NP_Core、Bounce_8_2、Bounce_8_3。
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 2.4（L339–367）：按顺序，不颠倒。在交出的 M 上：先有要对着压的 n（输入写在开始格局里，run 0 = init，状态 q0）；之后每一步是一个 step；读取 R 与各截 C₁、C₂ 都是这次运行里的一段，各 ≤ U。计算环节 C(W_i) ≤ U、W_{i+1}=|C(W_i)|、没有最后一次是层 (2) 的任务，停在已记录的命题 F 停点（stuck_at_delivery），这里不写。 -/
theorem sec24_order :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ w : List Bool, run M w 0 = init M w ∧ (run M w 0).state = M.q0) ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun w ↦ ⟨rfl, ?_⟩, h3a, fun w a b _ hb ↦ le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))⟩
  show (init M w).state = M.q0
  unfold init; split <;> rfl

/-- 推理 1（L375–377）：任意神奇捷径若存在，仍在环境 E 里，不能靠另一套数学逃。交出它的是这同一个 𝗭𝗙𝗖 里的证明，它满足的是这同一套数学里的 Clay 陈述（delivery_is_shortcut）。 -/
theorem reasoning1_in_E :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (𝗭𝗙𝗖 ⊢ φ_Clay) ∧ Millennium.ClayPVersusNP := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, ⟨p⟩, delivery_is_shortcut ⟨p⟩⟩

/-- 推理 2（L379–405，含“n 仍是白盒”“两处趋近于无限压缩”“某一个 n 上的样子不改写成一切 n”）：n 出现在 U = n^k+k 里，对一切 n；n 取遍自然数、没有最大的；每一个白盒的 n 上 U 有限；任给已经写完的 N 都有更长的实例，M 在它上面仍 ≤ U 停机。 -/
theorem reasoning2_n_appears :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h5, ?_, h7a, h8⟩
  rintro ⟨N, hN⟩
  exact absurd (hN (N + 1)) (by omega)

/-- 推理 3（L407–427，含“不改写成已经装得下”“没有最大的自然数，与最大的一位”）：U 没有自适应，k 不随 n （∃ k 在 ∀ n 前），一步永远是一个 step；没有最大的自然数；对某一个 n，U 有限，不是已经装得下一切 n；每个输入都被压到 ≤ U 步内停机。 -/
theorem reasoning3_no_adapt :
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
          (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          ∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h3a, ?_, h7a, h7b⟩
  rintro ⟨N, hN⟩
  exact absurd (hN (N + 1)) (by omega)

/-- 推理 4（L429–439）：压缩多少绝对跟 n 严格相关，写成 ≤ U（右端 n^k+k 只随 n 走），不另造比例字母；等比例或不等比例都可以，不锁 k：对任何 k' ≥ k 也 ≤ n^{k'}+k'。“两个 n 抵消、不是 n/n=1”是有限写法层的话，Lean 里没有单独的命题，这里不写。 -/
theorem reasoning4_le_U :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          ∀ k' : ℕ, k ≤ k' → ∀ n : ℕ, TM M n ≤ ((n ^ k' + k' : ℕ) : ENat) := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h5, fun k' hkk n ↦ (hk n).trans ?_⟩
  show (((n ^ k + k : ℕ)) : ENat) ≤ ((n ^ k' + k' : ℕ) : ENat)
  apply Nat.cast_le.mpr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rcases Nat.eq_zero_or_pos k' with rfl | hk'
      · simp
      · simp [Nat.zero_pow hk']; omega
    · simp [Nat.zero_pow hk0, Nat.zero_pow (lt_of_lt_of_le hk0 hkk)]; omega
  · have := Nat.pow_le_pow_right hn hkk
    omega

/-- 推理 5（L441–457，含“接近，不是已经瞬间”（L455–457））与 L487–508（直接约去、省略 1 bit 经过的计算量违背 1.1、1.2）：计算量就是步数，步数就是时间（tM），被压到 ≤ U；已经瞬间就是零步，与一步永远是一格相冲突：交出的 M 的开始状态不是停机状态，所以每个输入上至少走一步，0 < t_M(w) ≤ U。计算环节每一次仍 ≤ U、没有最后一次属命题 F，停在已记录的停点，这里不写。 -/
theorem reasoning5_not_instant :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ¬ M.IsHaltingState M.q0 ∧
          ∀ w : List Bool, 1 ≤ tM M w ∧ tM M w ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  have hq : ¬ M.IsHaltingState M.q0 := by
    intro hq0
    have hst : ∀ w : List Bool, (init M w).state = M.q0 := by
      intro w; unfold init; split <;> rfl
    have hstay : ∀ (w : List Bool) (n : ℕ), run M w n = init M w := by
      intro w n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hh : (run M w n).IsHalting := by
          show M.IsHaltingState (run M w n).state
          rw [ih, hst]; exact hq0
        change (if h' : (run M w n).IsHalting then run M w n else step M (run M w n) h') = _
        rw [dif_pos hh, ih]
    have hacc : ∀ w : List Bool, Accepts M w ↔ M.q0 = M.qaccept := by
      intro w
      constructor
      · rintro ⟨n, hn⟩; rw [hstay, hst] at hn; exact hn
      · intro h; exact ⟨0, by rw [hstay, hst]; exact h⟩
    have hsat : ([] : Cslib.Logic.PL.CNF ℕ) ∈ Cslib.Complexity.SAT := ⟨fun _ => true, rfl⟩
    have hunsat : ([[]] : Cslib.Logic.PL.CNF ℕ) ∉ Cslib.Complexity.SAT := by
      rintro ⟨σ, h⟩; simp [Cslib.Logic.PL.CNF.eval, Cslib.Logic.PL.Clause.eval] at h
    exact hunsat ((hdec _).mp ((hacc _).mpr ((hacc _).mp ((hdec _).mpr hsat))))
  refine ⟨M, k, hdec, hk, hq, fun w ↦ ⟨?_, h1 w⟩⟩
  obtain ⟨m, hm, -, heq, -, -⟩ := h4 w
  rw [heq]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exfalso
    apply hq
    have : (run M w 0).state = M.q0 := by
      show (init M w).state = M.q0
      unfold init; split <;> rfl
    rw [← this]; exact hm
  · exact_mod_cast hpos

/-- 推理 6（L471–479）：两种规则。R₁（1 bit 逐步读，一步一格）在交出的 M 上是：没停机时下一格局就是一步 step；ℛ(R₁)（把逐步读本身的时间压到 ≤ U）在交出的 M 上是：t_M(w) ≤ U，并且这次运行里任一段 ≤ U；执行仍是 step。两条在这台 M 上各自成立，没有违反(20:00）。R₁ ⇒ ℛ(R₁) ⇒ R₁ 这一循环是层 (2) 的，与命题 I 并列，停在已记录的停点（stuck_at_delivery），这里不写成循环。 -/
theorem reasoning6_two_rules :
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
          (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, h3a, h1, fun w a b _ hb ↦ le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))⟩

/-- 五环（L665–691），只写落在交出的 M 上、原稿与记录确实写到的那几部分：
  第一环（L671）：交出的 M 一定压缩——对一切 n 压进 U（2.2.1 八步，steps221_one_M），任给 N 有更长实例仍 ≤ U 停机；
  第二环（L673）：去执行仍是一次计算，一步一格是 step，计算量就是步数 t_M(w)；
  第三环（L675）的数学一半：真正去做的计算落在 U 之内，每个输入在 ≤ U 步停机（f6919bb 的 h_halts）；
  第四环（L677–683）的两条规则：R₁ 是 step，ℛ(R₁) 是 t_M(w) ≤ U。
  第三环的“对一切 i，C(W_i) ≤ U、W_{i+1}=|C(W_i)|、没有最后一次”、第四环的循环 R₁ ⇒ ℛ(R₁) ⇒ R₁、第五环（L685，
  没有终止出口），以及命题 H（L625–637）、命题 I 的循环（L639–663）、区域 C（L727–733）、命题 K（L741–743），
  都是层 (2) 的任务与循环，停在已记录的命题 F/G 停点，即 stuck_at_delivery，这里不写。
  第五环自己写明“这不是计算永不终止，也不是付某步数以后停机”（L685），所以这里也不写运行不停。 -/
theorem five_rings_on_delivered :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          -- 第一环（L671）
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- 第二环（L673）
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧ tM M w = (m : ENat)) ∧
          -- 第三环（L675）的数学一半
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          -- 第四环（L677）的两条规则
          (∀ w : List Bool, tM M w ≤ U k w.length) := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h8, h3a, fun w ↦ ?_, h7b, h1⟩
  obtain ⟨m, hm, hmin, heq, -, -⟩ := h4 w
  exact ⟨m, hm, hmin, heq⟩

end PCNPStep2

#print axioms PCNPStep2.sec24_order
#print axioms PCNPStep2.reasoning1_in_E
#print axioms PCNPStep2.reasoning2_n_appears
#print axioms PCNPStep2.reasoning3_no_adapt
#print axioms PCNPStep2.reasoning4_le_U
#print axioms PCNPStep2.reasoning5_not_instant
#print axioms PCNPStep2.reasoning6_two_rules
#print axioms PCNPStep2.five_rings_on_delivered
