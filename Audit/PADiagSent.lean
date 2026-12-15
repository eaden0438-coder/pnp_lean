import Audit.PADiag
import Audit.PATH

/-! # `𝗣𝗔 ⊢ diagSent ρDiagTH`, hence `𝗣𝗔 ⊢ ∼σOfTH`; purely syntactic (LK2 `Hyp` derivations, built from
`PA_exEnc` (the encoded list code `x` of `trueᵉ falseᵏ`) and the internal evaluation `PA_diag_core`).
No soundness, completeness or models are used. -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)

namespace PCNPStep2.CU
open PCNPStep2.Pin

lemma embSubsts_subst2_code {k m l : ℕ} (c : Code k) (τ : Fin m → SyntacticTerm ℒₒᵣ)
    (w : Fin l → Semiterm ℒₒᵣ Empty m) (v : Fin (k + 1) → Semiterm ℒₒᵣ Empty l) :
    (Rew.embSubsts τ ▹ (Rew.subst w ▹ (Rew.subst v ▹ Arithmetic.code c)) : Proposition ℒₒᵣ) =
      Rew.embSubsts (fun i => Rew.embSubsts τ (Rew.subst w (v i))) ▹ Arithmetic.code c := by
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  have hc : ((Rew.embSubsts τ).comp (Rew.subst w)).comp (Rew.subst v) =
      Rew.embSubsts (fun i => Rew.embSubsts τ (Rew.subst w (v i))) :=
    Rew.ext _ _ (fun i => by simp [Rew.comp_app]) (fun i : Empty => i.elim)
  rw [hc]

/-- the instance of the diagonal matrix at `τ = (t, x, k, e)`, in `EvF` form. -/
lemma diagMat_inst (τ : Fin 4 → SyntacticTerm ℒₒᵣ) :
    (Rew.embSubsts τ ▹ diagMat ρDiagTH : Proposition ℒₒᵣ) =
      (EvF c_poly (τ 0) (τ 1 :> ![τ 2]) 🡒 (EvF c_diagTH ‘1’ ![τ 1] 🡘 ∼EvF c_acc ‘1’ ![τ 3, τ 1, τ 0])) := by
  unfold diagMat ρDiagTH acceptsWithinFormulaPinned polyBoundGraphPinned acceptsWithinGraphPinned
  simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff,
    LogicalConnective.HomClass.map_neg, embSubsts_substs_code, embSubsts_subst2_code, ← EvF_code]
  repeat' (first | rfl | (funext j; fin_cases j <;> simp) | congr 1)

/-- **`𝗣𝗔 ⊢ diagSent ρDiagTH`**: `∀e ∀k ∃x ∀t (PB(t,x,k) → (ρDiagTH(x) ↔ ¬Acc(e,x,t)))`, with `x` the
encoded list code of `trueᵉ falseᵏ` (`PA_exEnc`) and the matrix from `PA_diag_core`. -/
theorem PA_diagSent_TH : 𝗣𝗔 ⊢ diagSent ρDiagTH := by
  refine Thm.provable (Hyp.thm_iff.mp ?_)
  rw [← embSubsts_nil]
  unfold diagSent
  rw [Rewriting.app_all]; refine Hyp.allI ?_; rw [embSubsts_q_free]
  rw [Rewriting.app_all]; refine Hyp.allI ?_; rw [embSubsts_q_free]
  have hE := PA_exEnc (H := ((∅ : Finset (Proposition ℒₒᵣ)).image Rewriting.shift).image Rewriting.shift) &1 &0
  unfold exEnc at hE
  refine Hyp.exK hE (fun {H1} s1 hx => ?_)
  rw [shift_embSubsts, Rewriting.app_exs]
  refine Hyp.exI &0 ?_
  rw [embSubsts_q_subst]
  have hx' : Hyp 𝗣𝗔 H1 (encF &0 &2 &1) := Hyp.conv (by simp) hx
  have hf : Hyp 𝗣𝗔 H1 (factsS &0 &2 &1) := by unfold encF at hx'; exact hx'.andL
  rw [Rewriting.app_all]; refine Hyp.allI ?_; rw [embSubsts_q_free]
  have hf1 : Hyp 𝗣𝗔 (H1.image Rewriting.shift) (factsS &1 &3 &2) := Hyp.conv (by simp) (Hyp.shift hf)
  rw [diagMat_inst]
  refine Hyp.conv ?_ (PA_diag_core (t := &0) hf1)
  simp

/-- **`𝗣𝗔 ⊢ ∼σOfTH`** (pinned components). -/
theorem PA_not_σOfTH : 𝗣𝗔 ⊢ (∼σOfTH : ArithmeticSentence) := PA_not_σOfTH_of_diag PA_diagSent_TH

end PCNPStep2.CU
