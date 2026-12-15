/-
  Cook 1.3 的界与 Clay 陈述之间已证的几条（自 attic/step2 移来，证明原文未改）。
  U、Delivered 逐字就是 Cook 1.3 `RunsInPolynomialTime` 里的 n^k + k 与“k 取定后”的那一句（Iff.rfl）。
  其余只用 Env（Cook 1.1–1.3、P、NP、PeqNP）、Millennium.ClayPVersusNP、cslib 的 SAT/encCNF/P。
-/
import PCNPStep2.Forcing
import PCNPBridge.EncodingTransfer
import PCNPBridge.EncodeSimP
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

namespace PCNPStep2

open Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- U = n^k + k（Cook 1.3，`RunsInPolynomialTime` 里的右端）。 -/
abbrev U (k n : ℕ) : ENat := ((n ^ k + k : ℕ) : ENat)

/-- Cook 1.3 取定 k 后的那一句：对一切 n，T_M(n) ≤ n^k + k。 -/
abbrev Delivered (M : TuringMachine σ) (k : ℕ) : Prop := ∀ n : ℕ, TM M n ≤ U k n

/-- `Delivered` 就是 E 的 `RunsInPolynomialTime`（rfl）。 -/
theorem runsInPolynomialTime_iff_delivered (M : TuringMachine σ) :
    RunsInPolynomialTime M ↔ ∃ k, Delivered M k := Iff.rfl

/-- ClayPVersusNP 给出：对每个 NP 里的语言 L，一台 M 与 k，Delivered M k，M 接受的就是 L。 -/
theorem delivered_of_clay (hC : Millennium.ClayPVersusNP) (hσ : 1 < Fintype.card σ)
    (L : Env.Language σ) (hL : L ∈ Env.NP σ) :
    ∃ (M : TuringMachine σ) (k : ℕ), Delivered M k ∧ acceptedLanguage M = L := by
  have h : Env.P σ = Env.NP σ := (Env.PeqNP_iff_ClayPVersusNP.mpr hC) σ hσ
  have hLP : L ∈ Env.P σ := h ▸ hL
  obtain ⟨M, ⟨k, hk⟩, hM⟩ := hLP
  exact ⟨M, k, hk, hM⟩

/-- ClayPVersusNP 给出 Env（Bool 字母表）里一台判定 SAT 的 M 与 k，Delivered M k。
  （原 `satDeciderOfClay : SATDeciderOfClay`；陈述把那个 abbrev 名字逐字展开，命题不变。） -/
theorem satDeciderOfClay :
    Millennium.ClayPVersusNP →
      ∃ (M : TuringMachine Bool) (k : ℕ),
        (∀ φ : Cslib.Logic.PL.CNF ℕ,
          Accepts M (Cslib.Complexity.encCNF φ) ↔ φ ∈ Cslib.Complexity.SAT) ∧
        Delivered M k := by
  intro hC
  obtain ⟨f, hf, hA⟩ := PCNPStep2.SAT_mem_P_iff_ClayPVersusNP.mpr hC
  let L : Set (List Bool) := {x | f (Cslib.Complexity.cnfDecoder.decode x) = true}
  have hLb : L ∈ Cslib.Complexity.P (Turing.MultiTapeTM.encBits : List Bool ↪ List Bool) :=
    ⟨fun x => f (Cslib.Complexity.cnfDecoder.decode x),
      hf.comp Cslib.Complexity.cnfDecoder.computableInPolyTime, fun _ => Iff.rfl⟩
  have hLw : L ∈ Cslib.Complexity.P (Env.encWord Bool) := Env.P_encBits_eq_P_encWord_bool ▸ hLb
  have hLe : L ∈ Env.P Bool := Env.mem_P_iff_mem_cslibP.mpr hLw
  obtain ⟨M, ⟨k, hk⟩, hM⟩ := hLe
  refine ⟨M, k, fun φ => ?_, hk⟩
  have h1 : Accepts M (Cslib.Complexity.encCNF φ) ↔
      Cslib.Complexity.encCNF φ ∈ acceptedLanguage M := Iff.rfl
  rw [h1, hM, hA]
  change f (Cslib.Complexity.cnfDecoder.decode (Cslib.Complexity.encCNF φ)) = true ↔ _
  rw [Cslib.Complexity.cnfDecoder.decode_enc]


/-! 自 SegmentsAssembly.lean / DeliveryClash.lean 移来（archive-detours，证明原文未改）。 -/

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

/-- 引理 2–3（L520–526）、推理 3（L415–427）：SAT 实例长度没有最大的。 -/
theorem encCNF_length_unbounded :
    ∀ N : ℕ, ∃ φ : Cslib.Logic.PL.CNF ℕ, N < (Cslib.Complexity.encCNF φ).length := by
  intro N
  by_contra h
  push Not at h
  have hfin : {x : List Bool | x.length ≤ N}.Finite := List.finite_length_le Bool N
  have hinj : Set.InjOn (Cslib.Complexity.encCNF : Cslib.Logic.PL.CNF ℕ → List Bool) Set.univ :=
    fun a _ b _ hab => Cslib.Complexity.encCNF.injective hab
  have : (Set.univ : Set (Cslib.Logic.PL.CNF ℕ)).Finite :=
    Set.Finite.of_finite_image (hfin.subset (by rintro _ ⟨φ, -, rfl⟩; exact h φ)) hinj
  exact Set.infinite_univ (α := Cslib.Logic.PL.CNF ℕ) this

end PCNPStep2

#print axioms PCNPStep2.runsInPolynomialTime_iff_delivered
#print axioms PCNPStep2.delivered_of_clay
#print axioms PCNPStep2.satDeciderOfClay
#print axioms PCNPStep2.propA_run
#print axioms PCNPStep2.encCNF_length_unbounded
