/-
   我们式子的这一步 t 就是规则推出的目标(草稿里已证的内容引理，原样移入 build）。
  只关于任务公式 σ_SAT_matrix 的子句内容与两端判断步前提的字面形状；不取机器、不用模型、不改 φ_Clay / acceptsWithin。
-/
import PCNPStep2.TaskFact
import PCNPStep2.PropA
import PCNPStep2.BounceSymbols
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2
theorem formula_step_t_is_target (t x k e : ℕ) :
    σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x) := by
  rw [σ_SAT_matrix_spec]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

/-- (2) 命题 F 第二层在这同一个 t 上：这一步 t 要求的工作，在任何一个读到的位置 j 切开
  （读取、压缩、读取压缩时间，都是这同一次 t 里一格一格走的，P72），
  读过的一段和剩下的一段都又落在同一个 ≤ U 的要求里，并且合起来仍是这一个 t = U（只记一次 t，P200）。 -/
theorem step_t_work_same_requirement (t x k e : ℕ)
    (h : σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim)) :
    ∀ j ≤ t, j ≤ polyBound x k ∧ t - j ≤ polyBound x k ∧ j + (t - j) = polyBound x k := by
  obtain ⟨rfl, -⟩ := (formula_step_t_is_target t x k e).1 h
  intro j hj
  exact ⟨hj, Nat.sub_le _ _, Nat.add_sub_cancel' hj⟩

/-- (3) “这一个 t 永远加载一半”（P200）写在同一个 t 上：k ≥ 1 时，没有一个已经写完的数 T
  装得下所有 n 上的这一步 t（每个 n 上 t = U 有限，n 再大又超出）。 -/
theorem step_t_half_loaded (k : ℕ) (hk : 1 ≤ k) (T : ℕ) :
    ∃ x, T < polyBound x k := by
  obtain ⟨x, hx⟩ := inputLen_unbounded (T + 1)
  refine ⟨x, ?_⟩
  unfold polyBound
  have h1 : T + 1 ≤ inputLen x ^ k := hx.trans (Nat.le_self_pow (by omega) _)
  omega


/-- (4) 在同一步 t 上——交出时 k 只定一次（∃k 在 ∀x 外），
  对一切 x 这一步 t 都是同一个 k 下的 U = |x|^k+k；n 没有最大，k ≥ 1 时没有一个写完的数装下所有 n 上的 t；
  而这一个 t 里任何还没读完的那一段（j < t），1 bit 剩下的读数工作不为 0，并且又落在同一个定死的 k 的 U 之内。 -/
theorem step_t_k_fixed_residual (k e : ℕ)
    (h : ∀ x, ∃ t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim)) :
    (∀ x t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) → t = polyBound x k) ∧
    (∀ x, ∃ t, t = polyBound x k ∧ 0 < t) ∧
    (∀ x j, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k) ∧
    (1 ≤ k → ∀ T : ℕ, ∃ x, T < polyBound x k) := by
  refine ⟨fun x t ht => ((formula_step_t_is_target t x k e).1 ht).1,
    fun x => ⟨polyBound x k, rfl, polyBound_pos x k⟩,
    fun x j hj => ⟨Nat.sub_pos_of_lt hj, Nat.sub_le _ _⟩,
    fun hk T => step_t_half_loaded k hk T⟩

/-- (2) 写不完(的内容，原样收在这一步 t 上）。 -/
theorem step_t_not_written_out (k e : ℕ) :
    (∀ x t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) → t = polyBound x k) ∧
    (∀ x j, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k
        ∧ j + (polyBound x k - j) = polyBound x k) ∧
    (1 ≤ k → ∀ T : ℕ, ∃ x, T < polyBound x k) := by
  refine ⟨fun x t ht => ((formula_step_t_is_target t x k e).1 ht).1,
    fun x j hj => ⟨Nat.sub_pos_of_lt hj, Nat.sub_le _ _, Nat.add_sub_of_le hj.le⟩, ?_⟩
  intro hk T
  obtain ⟨x, hx⟩ := inputLen_unbounded (T + 1)
  refine ⟨x, ?_⟩
  unfold polyBound
  have h1 : T + 1 ≤ inputLen x ^ k := hx.trans (Nat.le_self_pow (by omega) _)
  omega

/-- (3) 8.2（L823）：交出步前提 ψ[t] 的硬指标判断点就是我们式子的这一步 t：
  字面上它是 isNat(t) ⋏ ∃k∀x∃t σ_SAT_matrix，最里面一截 σ_SAT_matrix 的第一合取支逐字是 PolyBound(t,x,k)，
  而这一截在 (t,x,k,e) 上成立恰好是 t = U 且在同一个 t 上做完 3-SAT。 -/
theorem endpoint_8_2_is_step_t (u : SyntacticTerm ℒₛₑₜ) :
    ((Rewriting.emb (isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1)/[u] =
      (Rewriting.emb (isNatOp.operator ![#0] : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[u] ⋏
      (Rewriting.emb ((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
          ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1) :
        Semiproposition ℒₛₑₜ 1)/[u]) ∧
    σ_SAT_matrix = polyBoundGraph /[#0, #1, #2] ⋏
      ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1])) ∧
    (∀ t x k e, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) :=
  ⟨delivered_content u, rfl, formula_step_t_is_target⟩

/-- (3) 8.3（L827）对称：判定步前提的硬指标判断点也是同一个 σ_SAT_matrix 的这一步 t。 -/
theorem endpoint_8_3_is_step_t :
    Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏ toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix)) :
        SetTheorySemiformula Empty 1) : Semiproposition ℒₛₑₜ 1) =
      Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] : SetTheorySemiformula Empty 1)) :
        Semiproposition ℒₛₑₜ 1) ⋎
      Rewriting.free (Rewriting.emb (∼((∃¹[isNatOp.operator ![#0]] ∀¹[isNatOp.operator ![#0]]
          ∃¹[isNatOp.operator ![#0]] toSet σ_SAT_matrix) : SetTheorySemiformula Empty 1)) :
        Semiproposition ℒₛₑₜ 1) ∧
    σ_SAT_matrix = polyBoundGraph /[#0, #1, #2] ⋏
      ((acceptsWithinFormula /[#3, #1, #0]) 🡘 (satFormula /[#1])) ∧
    (∀ t x k e, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔
      t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) :=
  ⟨judged_content, rfl, formula_step_t_is_target⟩

/-- 反推（归谬）在内容上的那一半：假如这一步 t 先写完（先不管规则），它的内部内容就是：
  交出一个 e、一个定死的 k，对一切 x 都有这一步 t；这一步 t 逐个 x 都 = U(x,k)，
  其中任何还没读完的 j，剩下的 1bit 读数 U−j > 0 又在同一个 U 之内；k ≥ 1 时没有一个写完的数装下所有 n。 -/
theorem written_out_t_internal (e k : ℕ)
    (hw : ∀ x, ∃ t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim)) :
    (∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) ∧
    (∀ x t, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) → t = polyBound x k) ∧
    (∀ x j, j < polyBound x k → 0 < polyBound x k - j ∧ polyBound x k - j ≤ polyBound x k) ∧
    (1 ≤ k → ∀ T : ℕ, ∃ x, T < polyBound x k) := by
  obtain ⟨h1, h2, h3⟩ := step_t_not_written_out k e
  refine ⟨fun x => ?_, h1, fun x j hj => ⟨(h2 x j hj).1, (h2 x j hj).2.1⟩, h3⟩
  obtain ⟨t, ht⟩ := hw x
  exact ((formula_step_t_is_target t x k e).1 ht).2

/-- 集合论语言里每个项都是自由变元。 -/
theorem setTerm_is_fvar (t : SyntacticTerm ℒₛₑₜ) : ∃ n : ℕ, t = &n := by
  cases t with
  | bvar i => exact i.elim0
  | fvar n => exact ⟨n, rfl⟩
  | func f _ => exact f.elim

/-- 推导里任何一步 exs 交出的项都是一个变元 &n，不是写出来的数；
  8.2 交出步的前提于是逐字是 isNat(&n) ⋏ ∃k∀x∃t σ_SAT_matrix(…,&n)（我们式子的这一步 t，见 endpoint_8_2_is_step_t）。 -/
theorem exs_witness_is_variable {Γ : LK.Sequent ℒₛₑₜ} {ψ : Semiproposition ℒₛₑₜ 1}
    {t : SyntacticTerm ℒₛₑₜ} (_s : ⊢ᴸᴷ¹ Γ + ⦃ψ/[t]⦄) : ∃ n : ℕ, ψ/[t] = ψ/[&n] := by
  obtain ⟨n, rfl⟩ := setTerm_is_fvar t
  exact ⟨n, rfl⟩

open Semiformula in
/-- What the judged premise of s says, read under the Clay clauses (σ_SAT_matrix_spec = 1.1–1.3 inside acceptsWithin/polyBound):
  the inner part ∃k∀x∃t σ_SAT_matrix at a machine code e is exactly the target ∃k∀x (acceptsWithin e x U ↔ SAT x). -/
theorem target_reads (e : ℕ) :
    (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1).Evalb ![e] ↔
      ∃ k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x := by
  simp only [eval_ex, eval_all]
  refine exists_congr fun k => forall_congr' fun x => ?_
  constructor
  · rintro ⟨t, ht⟩
    have h := (σ_SAT_matrix_spec t x k e).mp (by simpa [Matrix.comp_vecCons'] using ht)
    exact h.1 ▸ h.2
  · intro h
    exact ⟨polyBound x k, by simpa [Matrix.comp_vecCons'] using
      (σ_SAT_matrix_spec (polyBound x k) x k e).mpr ⟨rfl, h⟩⟩

/-- 在被判定的式子这一层(命题 H把“一旦超出”写死为仍要求不超过 U）：
  式子里的时钟子句 PolyBound(t,x,k) 对一切 e、k、x 都在 t = U 处成立——这个要求本身在规则里永远站得住。 -/
theorem target_requirement_holds (k x : ℕ) :
    ∃ t, t = polyBound x k ∧ polyBoundGraph.Evalb (t :> ![x, k]) :=
  ⟨polyBound x k, rfl, by rw [polyBoundGraph_spec, polyBoundChar_ofFn]⟩

/-- s 所判定的（式子里层取反）在 Clay 子句下读出来，落在哪一个子句上：
  时钟子句恒成立（target_requirement_holds），所以取反只能落在 acceptsWithin ↔ SatNat 那一支。 -/
theorem judged_negation_lands (e : ℕ) :
    ¬ (∃¹ ∀¹ ∃¹ σ_SAT_matrix : ArithmeticSemisentence 1).Evalb ![e] ↔
      ∀ k, ∃ x, ¬ (acceptsWithin e x (polyBound x k) ↔ SatNat x) := by
  rw [target_reads]; push_neg; rfl

/-- s 所判定的取反，经 1.2（acceptsWithin_encode：在 t 步内接受 = 通用机恰好跑 t 步的结果）展开：
  跑的步数仍恰好是 U = polyBound（时钟子句原样在），取反只落在这次 U 步运行的输出与 SatNat 是否一致上。 -/
theorem judged_negation_unfolded (d : Turing.MultiTapeTM.Universal.Desc) (w : List Bool) (k : ℕ) :
    ¬ (acceptsWithin (Encodable.encode d) (Encodable.encode w) (polyBound (Encodable.encode w) k) ↔
        SatNat (Encodable.encode w)) ↔
      ¬ (Turing.MultiTapeTM.Universal.universal
            (d, w.map Turing.MultiTapeTM.Universal.eBit, polyBound (Encodable.encode w) k) =
          ([Turing.MultiTapeTM.Universal.eBit true], true) ↔ SatNat (Encodable.encode w)) := by
  rw [acceptsWithin_encode]

end PCNPStep2
#print axioms PCNPStep2.formula_step_t_is_target
#print axioms PCNPStep2.step_t_work_same_requirement
#print axioms PCNPStep2.step_t_half_loaded
#print axioms PCNPStep2.step_t_k_fixed_residual
#print axioms PCNPStep2.step_t_not_written_out
#print axioms PCNPStep2.endpoint_8_2_is_step_t
#print axioms PCNPStep2.endpoint_8_3_is_step_t
#print axioms PCNPStep2.written_out_t_internal
#print axioms PCNPStep2.setTerm_is_fvar
#print axioms PCNPStep2.exs_witness_is_variable
#print axioms PCNPStep2.target_reads
#print axioms PCNPStep2.target_requirement_holds
#print axioms PCNPStep2.judged_negation_lands
#print axioms PCNPStep2.judged_negation_unfolded
