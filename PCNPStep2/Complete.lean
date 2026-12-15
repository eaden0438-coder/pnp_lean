import PCNPStep2.Steps24R
import PCNPStep2.StuckAtDelivery

/-!
  完整版：按原稿顺序把核对过的各条放进一条定理，每个合取项注明原稿行。
  前一半：交出那一步交出的同一台 M、同一个 k 上（steps221_one_M 取一次）。后一半：stuck_at_delivery
  （8.1–8.3，命题 F/G 与各循环项停在这里）。
  只拼装已证的引理与它们的证明，无 sorry、无新 def/abbrev/编码，不引用 archive-detours。
  目标是最强结论 P_C_NP_Core（经 Bounce_8_2 ∧ Bounce_8_3）；stuck_at_delivery 是通往它的已证一步，余下一步正在形式化。
  2.2.3、推理 2–4、引理 1–5、命题 A、五环在 M 上的部分，内容与下面已列的合取项相同，注释里指明对应哪一项，不重复写。
-/

namespace PCNPStep2

open Env
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem pcnp_lean_complete (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    (
    ∀ p : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
        (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄), ∃¹ ψ = Rewriting.emb φ_Clay →
        StepOf (LK.Derivation.exs d) p.derivation →
        ∃ (M : TuringMachine Bool) (k : ℕ),
          (∀ φ : Cslib.Logic.PL.CNF ℕ,
            Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
          Delivered M k ∧
          -- 2.2.1 第一（L192）
          (∀ w : List Bool, tM M w ≤ U k w.length) ∧
          -- 2.2.1 第二（L194）
          RunsInPolynomialTime M ∧
          -- 2.2.1 第三（L196）；五环第二环（L673）
          (∀ (w : List Bool) (m : ℕ) (h : ¬ (run M w m).IsHalting),
            run M w (m + 1) = step M (run M w m) h) ∧
          (∀ (w : List Bool) (m j : ℕ), (run M w m).IsHalting →
            (run M w (m + j)).IsHalting) ∧
          -- 2.2.1 第四（L198）；五环第二环（L673）
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧
            (∀ j < m, ¬ (run M w j).IsHalting) ∧
            tM M w = (m : ENat) ∧ tM M w ≤ TM M w.length ∧ (m : ENat) ≤ U k w.length) ∧
          -- 2.2.1 第五（L200）；2.2.3（L252–262）；推理 2、4（L379、L429）
          (∀ n : ℕ, TM M n ≤ ((n ^ k + k : ℕ) : ENat)) ∧
          -- 2.2.1 第六（L202）；2.2.4 第二（L272）；推理 2、3（L415–419）
          (¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N) ∧
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            tM M (Cslib.Complexity.encCNF φ) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- 2.2.1 第七（L204–214）；推理 3（L407）；五环第三环的数学一半（L675）
          (∀ n : ℕ, U k n < ⊤) ∧
          (∀ w : List Bool, ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
          -- 2.2.1 第八（L216；原稿此处未展开，推导取自）；
          -- 命题 A（L536）；五环第一环（L671）
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length ∧
            ∃ m : ℕ, (run M (Cslib.Complexity.encCNF φ) m).IsHalting ∧
              (m : ENat) ≤ U k (Cslib.Complexity.encCNF φ).length) ∧
          -- 碰撞（L220–234），数学本身一边
          (∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length) ∧
          -- 2.2.2（L236–250）；2.4（L339）：先有 n，开始格局，状态 q0
          (∀ w : List Bool, run M w 0 = init M w ∧ (run M w 0).state = M.q0) ∧
          -- 2.2.4 第三（L274）
          (∀ N : ℕ, ∀ w : List Bool, w.length = N →
            ∃ m : ℕ, (run M w m).IsHalting ∧ (m : ENat) ≤ U k N) ∧
          -- 2.3（L289–299）
          (∀ (w : List Bool) (j : ℕ), (j : ENat) ≤ tM M w →
            ∃ c : ℕ, ((j + c : ℕ) : ENat) = tM M w ∧ (c : ENat) ≤ U k w.length) ∧
          -- 2.3.1（L301–311）；推理 4（L437）
          (∀ k' : ℕ, k ≤ k' → Delivered M k') ∧
          -- 2.3.2 第一到第四步（L321–327）；2.3.3（L333）；2.4 C₁、C₂（L341–357）；命题 E（L582）；
          -- 推理 6 的 ℛ(R₁)（L473）
          (∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length) ∧
          -- 2.3.2 第五步（L329），只到已经写下的 i（L603）；“没有最后一次”在 stuck_at_delivery
          (∀ (w : List Bool) (s : ℕ → ℕ) (i : ℕ), s i < s (i + 1) →
            ((s (i + 1) : ℕ) : ENat) ≤ tM M w →
            1 ≤ s (i + 1) - s i ∧ ((s (i + 1) - s i : ℕ) : ENat) ≤ U k w.length) ∧
          -- 推理 1（L375）；引理 1（L516）
          ((𝗭𝗙𝗖 ⊢ φ_Clay) ∧ Millennium.ClayPVersusNP) ∧
          -- 推理 5（L441–457，L487–508）：不是已经瞬间
          (¬ M.IsHaltingState M.q0 ∧ ∀ w : List Bool, 1 ≤ tM M w ∧ tM M w ≤ U k w.length) ∧
          -- 命题 C、D（L560–580）
          (∀ (w : List Bool) (b : ℕ), (b : ENat) ≤ tM M w → (b : ENat) ≤ U k w.length)
    ) ∧ (
    -- 8.1–8.3（L817–829）：stuck_at_delivery；命题 F（L590–611）、命题 G（L617–623）、命题 H、命题 I 的循环、
    -- 五环第三环“没有最后一次”至第五环、命题 K、命题 B 停在这里
    (
    -- （= 端）
    (∀ p : 𝗭𝗙𝗖.Proof φ_Clay,
      -- 8.1 L817–819：有一个不含切的证明（exists_cutFree_proof），
      ∃ q : 𝗭𝗙𝗖.Proof φ_Clay, LK.Derivation.IsCutFree q.derivation ∧
        -- 8.2 L821–823：里面有一步 exs 交出项 t（delivery_8_2）
        ∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1) (t : SyntacticTerm ℒₛₑₜ)
          (d : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄),
          (∃¹ ψ = Rewriting.emb φ_Clay) ∧ StepOf (LK.Derivation.exs d) q.derivation ∧
          -- 由这一步（delivery_two_halves）：L823“给出它就是给出神奇捷径”
          ∃ (M : TuringMachine Bool) (k : ℕ),
            (∀ φ : Cslib.Logic.PL.CNF ℕ,
              Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
            -- L823“交出最后的 T_M，满足 U”
            Delivered M k ∧
            -- 数学一半
            (∀ w : List Bool, ∃ m : ℕ,
              (run M w m).IsHalting ∧ (m : ENat) ≤ U k w.length) ∧
            -- 引擎一半落不到 run 上（L623“不是计算永不终止”、L829“不是把循环改写成机器不停机”；
            -- 停点即所求）
            (∀ φ : Cslib.Logic.PL.CNF ℕ, φ ∈ Cslib.Complexity.SAT →
              ∃ n : ℕ, (run M (Cslib.Complexity.encCNF φ) n).IsHalting)) ∧
    -- （≠ 端）
    (∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay),
      -- 8.1 L817–819：有一个不含切的证明（exists_cutFree_proof），
      ∃ q : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree q.derivation ∧
        -- 8.3 L825–827：里面有一步 all，对任意机器作“没有这样的 k”的最后判定（delivery_8_3）
        (∃ (Γ : LK.Sequent ℒₛₑₜ) (ψ : Semiproposition ℒₛₑₜ 1)
          (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free ψ⦄),
          (∀¹ ψ = Rewriting.emb (∼φ_Clay)) ∧ StepOf (LK.Derivation.all s) q.derivation) ∧
        -- 这一判定的内容是 Clay P=NP 陈述不成立（delivery_ne_is_judgement；L827“最后判定”，
        -- L829“不是改写成已经证明不存在这样的机器”——这里只写出交出的内容，不声称它成立）
        (𝗭𝗙𝗖 ⊢ ∼φ_Clay → ¬ Millennium.ClayPVersusNP))
    )) := by
  refine ⟨?_, stuck_at_delivery hCon⟩
  intro p hp Γ ψ t d hψ hs
  obtain ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, h6a, h6b, h7a, h7b, h8, hcol⟩ :=
    steps221_one_M p hp Γ ψ t d hψ hs
  have hnomax : ¬ ∃ N : ℕ, ∀ n : ℕ, n ≤ N := by
    rintro ⟨N, hN⟩; exact absurd (hN (N + 1)) (by omega)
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
  have hpos : ∀ w : List Bool, 1 ≤ tM M w := by
    intro w
    obtain ⟨m, hm, -, heq, -, -⟩ := h4 w
    rw [heq]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exfalso; apply hq
      have : (run M w 0).state = M.q0 := by
        show (init M w).state = M.q0
        unfold init; split <;> rfl
      rw [← this]; exact hm
    · exact_mod_cast hm0
  have hkmono : ∀ k' : ℕ, k ≤ k' → Delivered M k' := by
    intro k' hkk n
    refine (hk n).trans ?_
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
  have hseg : ∀ (w : List Bool) (a b : ℕ), a ≤ b → (b : ENat) ≤ tM M w →
            ((b - a : ℕ) : ENat) ≤ U k w.length :=
    fun w a b _ hb ↦ le_trans (Nat.cast_le.mpr (Nat.sub_le b a)) (hb.trans (h1 w))
  refine ⟨M, k, hdec, hk, h1, hP, h3a, h3b, h4, h5, hnomax, h6b, h7a, h7b, h8, hcol,
    fun w ↦ ⟨rfl, ?_⟩, fun N w hw ↦ hw ▸ h7b w, fun w j hj ↦ ?_, hkmono, hseg,
    fun w s i hlt hb ↦ ⟨by omega, ?_⟩, ⟨⟨p⟩, delivery_is_shortcut ⟨p⟩⟩,
    ⟨hq, fun w ↦ ⟨hpos w, h1 w⟩⟩, fun w b hb ↦ hb.trans (h1 w)⟩
  · show (init M w).state = M.q0
    unfold init; split <;> rfl
  · obtain ⟨m, -, -, heq, -, hmU⟩ := h4 w
    rw [heq] at hj
    have hjm : j ≤ m := by exact_mod_cast hj
    refine ⟨m - j, by rw [heq]; congr 1; omega, le_trans ?_ hmU⟩
    exact_mod_cast Nat.sub_le m j
  · exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (hb.trans (h1 w))

end PCNPStep2

#print axioms PCNPStep2.pcnp_lean_complete
