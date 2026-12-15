import PCNPStep2.Steps221

/-!
  2.2.2–2.2.4、2.3–2.3.3、命题 A、C、D、E（原稿顺序；命题 B 在 L749，命题 F 之后，不在这一段）。
  主语仍是交出那一步交出的这台 M（8.2 L823），M、k 由 steps221_one_M 从同一个交出那一步取出。
  无 sorry、无新 def/abbrev/编码，不引用 archive-detours，不用已经给出的机器作检验。
  引擎一半不写成“run 永不停机”（L623、L829；fcda932）。层 (2) 是任务本身（W_{i+1}=|C(W_i)|，没有
  最后一次），这台 M 必须完成它，但 M 不是它。这里不陈述也不推出 P_C_NP_Core、Bounce_8_2、Bounce_8_3。
  命题 F（L590–611）不在本文件：Lean 停点见 checks/propF_segments.lean.txt。
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 2.2.2（L236–250）：第三、第四所说的过程对上 1.1–1.3。过程就是这台 M 从开始格局出发的 run（1.2）；没停机时每一步就是一个 step，不能把一步换成零步而仍去做（1.1）；这一整段的步数 t_M(w) ≤ U（1.3）。 -/
theorem sec222_process :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ w : List Bool, run M w 0 = init M w) ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          ∀ w : List Bool, tM M w ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, fun _ ↦ rfl, h3a, h1⟩

/-- 2.2.3（L252–262）：第五步的式子不是迁移函数。M 固定（1.1），同一台 M、同一个 k 对一切输入；迁移函数里不写 n，但压缩与 n 的关系已经包含 n：U 的右端只随 n 走，T_M(n) ≤ n^k+k。 -/
theorem sec223_relation :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ (w : List Bool), run M w 0 = init M w) ∧
          ∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat) := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, fun _ ↦ rfl, h5⟩

/-- 2.2.4（L264–286）：最大的一位。第一（L270）取出的一位 N 仍是具体的 n；第二（L272）没有最大的自然数；第三（L274）对这一位 n^k+k 有限，长度为 N 的每个输入都在 ≤ U 步内停机（不是已经交出最后的 T_M）；第四（L276）不能拿这一位代替一切 n：任给 N 有更长的实例；第五（L278）k 不随 n（∃ k 在 ∀ n 前）；第六（L280）两层同时在；第七、第八（L282–284）是两层不合并的写法纪律，不另写成命题。 -/
theorem sec224_max_digit :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
          (∀ N : ℕ, U k N < ⊤ ∧
            ∀ w : List Bool, w.length = N →
              ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k N) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) ∧
          ∀ n : ℕ, TM M n ≤ U k n := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, ?_, fun N ↦ ⟨h7a N, fun w hw ↦ hw ▸ h7b w⟩, hcol, hk⟩
  rintro ⟨N, hN⟩
  exact absurd (hN (N + 1)) (by omega)

/-- 2.3（L289–299）：每一次计算量都要落在 U 之内（ℛ）。在这台 M 的同一次运行里，从任一步 j 到这次计算的终点，这一段的步数 c 在（1.2），并且 c ≤ U（1.3）。 -/
theorem sec23_each_amount :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ (w : List Bool) (j : ℕ), (j : ENat) ≤ tM M w →
            ∃ c : ℕ, ((j + c : ℕ) : ENat) = tM M w ∧ (c : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun w j hj ↦ ?_⟩
  obtain ⟨m, -, -, heq, -, hmU⟩ := h4 w
  rw [heq] at hj
  have hjm : j ≤ m := by exact_mod_cast hj
  refine ⟨m - j, by rw [heq]; congr 1; omega, le_trans ?_ hmU⟩
  exact_mod_cast Nat.sub_le m j

/-- 2.3.1（L301–311）：已经给出的 T_M 的界是它自己的性质，不是再压一遍的要求；不把 k 锁成某一个具体数：对任何 k' ≥ k，同一个 T_M 也满足 Delivered M k'。 -/
theorem sec231_k_not_locked :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ k' : ℕ, k ≤ k' → Delivered M k' := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun k' hkk n ↦ (hk n).trans ?_⟩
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

/-- 2.3.2 第一到第四步（L321–327）：第一步，做那件事的计算 ≤ U；第二步，做成它的过程是这一格局序列的一段，一步一格，计算量就是步数；第三步，这一段的步数在运行时间里；第四步，一次压缩自己的计算量 |C(X)|（这台 M 运行里的一段）也 ≤ U，写成 C(X) ≤ U。 -/
theorem sec232_steps1to4 :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h1, h3a, fun w a b _ hb ↦ ?_⟩
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))

/-- 2.3.2 第五步（L329）：去执行 C(X) 是一次真正去做的计算，过程不省去（1.2），其计算量又在同一个要求下（1.3）。在这台 M 的同一次运行上：轮次是 M 自己那一次运行的一段一段，每段至少一格，不是另一台机器 C，也不是整次运行再跑一遍）：对每一个已经写下的 i，第 i 段 W_{i+1} = s(i+1) − s(i) 落在 U 之内。这里只写“对每一个已经写下的 i”（L603），“没有最后一次”属于命题 F。 -/
theorem sec232_step5 :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ (w : List Bool) (s : ℕ → ℕ) (i : ℕ), s i < s (i + 1) →
            ((s (i + 1) : ℕ) : ENat) ≤ tM M w →
            1 ≤ s (i + 1) - s i ∧ ((s (i + 1) - s i : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun w s i hlt hb ↦ ⟨by omega, ?_⟩⟩
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (hb.trans (h1 w))

/-- 2.3.3（L333–335）：2.3 第二、第三步仍是 2.2 后面那一截；压缩由第五、六、七跟下来，执行它仍是一次计算，|C(W_i)| 在并且 ≤ U；最大的一位上逻辑上必然算得出来，不改写成已经交出最后的 T_M。 -/
theorem sec233_same_tail :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length) ∧
          (∀ N : ℕ, U k N < ⊤) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, fun w a b _ hb ↦ ?_, h7a, hcol⟩
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))

/-- 命题 A（L536–538；由引理 1–5，L516–534）：交出的 M 逃不过这一条：n 出现在 U 里、没有最大的 n、U 不随 n 自适应，必须对着 n 压到 ≤ U；随着 n 的数值越大，这一压缩趋近于无限压缩（同 2.2.1 第八；原稿第八步未展开，推导取自）。 -/
theorem propA_on_delivered :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          (∀ n : ℕ, U k n < ⊤) ∧
          ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, h5, h7a, h8⟩

/-- 命题 C（L560–574）、命题 D（L578–580）：读已经写出的有限写法，存在 k，对一切 n，读的步数 ≤ n^k+k。在交出的 M 上：读是这台 M 运行里的一段，一步一格（1.1）；从开始格局读到任一步 b（b 不超过这次计算的终点），步数 ≤ U。读不是去执行压缩。 -/
theorem propC_reading :
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          ∀ (w : List Bool) (b : ℕ), (b : ENat) ≤ tM M w → (b : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  exact ⟨M, k, hdec, hk, fun w b hb ↦ hb.trans (h1 w)⟩

/-- 命题 E（L582–584）：去执行 C₂ 仍是 1 bit 一格一步（1.1，step）；公式要求 C₂ ≤ U（1.3，ℛ）；它是这次运行里的一段，不并进后面计算环节的 W_i；不写成已经进入或已经不进入多项式时间。 -/
theorem propE_execute :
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
          ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length := by
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  refine ⟨M, k, hdec, hk, h3a, fun w a b _ hb ↦ ?_⟩
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))

end PCNPStep2

#print axioms PCNPStep2.sec222_process
#print axioms PCNPStep2.sec223_relation
#print axioms PCNPStep2.sec224_max_digit
#print axioms PCNPStep2.sec23_each_amount
#print axioms PCNPStep2.sec231_k_not_locked
#print axioms PCNPStep2.sec232_steps1to4
#print axioms PCNPStep2.sec232_step5
#print axioms PCNPStep2.sec233_same_tail
#print axioms PCNPStep2.propA_on_delivered
#print axioms PCNPStep2.propC_reading
#print axioms PCNPStep2.propE_execute
