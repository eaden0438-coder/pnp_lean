/-
  RoundsSeg / RoundsDelivery 陈述按计划顺序的证明（陈述一字不动；无 sorry、无新定义、无新前提）。
  1. bounceRounds_8_2 : BounceRounds_8_2
  2. satDeciderOfClay : SATDeciderOfClay（桥）
-/
import PCNPStep2.RoundsDelivery
import PCNPBridge.EncodingTransfer
import PCNPBridge.EncodeSimP
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

namespace PCNPStep2.Compression

open Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- 1. 撞回的轮次形式：Delivered M k、Rounds s、PropF_own M w s 不能同时成立。
  s 严格递增给出 s i ≥ i；一旦停机就保持停机（Cook 1.2，`run` 的定义）；
  故每一步都不停机，t_M(w) = ⊤，与 T_M(|w|) ≤ |w|^k + k 冲突。 -/
theorem bounceRounds_8_2 : BounceRounds_8_2 (σ := σ) := by
  intro M k hd w s ⟨hmono, _⟩ hF
  -- 停机保持
  have persist : ∀ m j, (run M w m).IsHalting → (run M w (m + j)).IsHalting := by
    intro m j hm
    induction j with
    | zero => simpa using hm
    | succ j ih =>
      have e : run M w (m + (j + 1)) = run M w (m + j) := by
        change run M w ((m + j) + 1) = _
        simp only [run, ih, dite_true]
      rw [e]; exact ih
  -- 每一步都不停机
  have never : ∀ m, ¬ (run M w m).IsHalting := by
    intro m hm
    have hle : m ≤ s m := hmono.id_le m
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    exact hF m (hj ▸ persist m j hm)
  -- t_M(w) = ⊤
  have htop : tM M w = ⊤ := by
    unfold tM
    have : {n : ℕ | (run M w n).IsHalting} = ∅ := by
      ext n; simp [never n]
    rw [this, Set.image_empty, sInf_empty]
  -- t_M(w) ≤ T_M(|w|) ≤ U
  have hle : tM M w ≤ TM M w.length := le_sSup ⟨w, rfl, rfl⟩
  have hU := (hd w.length)
  rw [htop] at hle
  exact absurd (lt_of_le_of_lt (hle.trans hU) (ENat.natCast_lt_top _)) (lt_irrefl _)

/-- 2. 桥：ClayPVersusNP 给出 Env（Bool 字母表）里一台判定 SAT 的 M 与 k，`Delivered M k`。
  路线：ClayPVersusNP ⇒ SAT ∈ P encCNF（已证 `SAT_mem_P_iff_ClayPVersusNP`）；
  取 cslib 的总解码器 `cnfDecoder`（多项式时间，decode (encCNF φ) = φ），
  L := {x | f (decode x) = true} ∈ P encBits ⇒ ∈ P (encWord Bool)（`P_encBits_eq_P_encWord_bool`）
  ⇒ ∈ Env.P Bool（`mem_P_iff_mem_cslibP`）⇒ M、k。 -/
theorem satDeciderOfClay : SATDeciderOfClay := by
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

end PCNPStep2.Compression

#print axioms PCNPStep2.Compression.bounceRounds_8_2
#print axioms PCNPStep2.Compression.satDeciderOfClay
