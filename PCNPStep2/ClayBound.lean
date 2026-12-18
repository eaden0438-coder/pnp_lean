/-
  Proved links between the Cook 1.3 bound and the Clay statement (moved here with proofs unchanged).
  U and Delivered are literally n^k + k and the fixed-k clause from Cook 1.3 `RunsInPolynomialTime` (Iff.rfl).
  Everything else uses only Env (Cook 1.1-1.3, P, NP, PeqNP), Millennium.ClayPVersusNP, and cslib SAT/encCNF/P.
-/
import PCNPStep2.Forcing
import PCNPBridge.EncodingTransfer
import PCNPBridge.EncodeSimP
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

namespace PCNPStep2

open Env

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- U = n^k + k (Cook 1.3, right-hand side of `RunsInPolynomialTime`). -/
abbrev U (k n : ℕ) : ENat := ((n ^ k + k : ℕ) : ENat)

/-- The fixed-k clause of Cook 1.3: for all n, T_M(n) ≤ n^k + k. -/
abbrev Delivered (M : TuringMachine σ) (k : ℕ) : Prop := ∀ n : ℕ, TM M n ≤ U k n

/-- `Delivered` is definitionally E's `RunsInPolynomialTime` (rfl). -/
theorem runsInPolynomialTime_iff_delivered (M : TuringMachine σ) :
    RunsInPolynomialTime M ↔ ∃ k, Delivered M k := Iff.rfl

/-- ClayPVersusNP yields: for every language L in NP, a machine M and k with Delivered M k such that M accepts L. -/
theorem delivered_of_clay (hC : Millennium.ClayPVersusNP) (hσ : 1 < Fintype.card σ)
    (L : Env.Language σ) (hL : L ∈ Env.NP σ) :
    ∃ (M : TuringMachine σ) (k : ℕ), Delivered M k ∧ acceptedLanguage M = L := by
  have h : Env.P σ = Env.NP σ := (Env.PeqNP_iff_ClayPVersusNP.mpr hC) σ hσ
  have hLP : L ∈ Env.P σ := h ▸ hL
  obtain ⟨M, ⟨k, hk⟩, hM⟩ := hLP
  exact ⟨M, k, hk, hM⟩

/-- ClayPVersusNP yields a machine M and k in Env (Bool alphabet) deciding SAT with Delivered M k.
  (Unfolds the former `SATDeciderOfClay` abbreviation verbatim; proposition unchanged.) -/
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


/-! Moved from earlier exploratory files (proofs unchanged). -/

/-- Proposition A (Cook 1.2/1.3): for the delivered M on each input, its configuration sequence halts in some m ≤ U steps. -/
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

/-- Lemmas 2-3 / Inference 3: there is no maximum length for SAT instances. -/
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
