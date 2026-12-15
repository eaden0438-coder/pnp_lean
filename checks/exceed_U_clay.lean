/- draft (not in build).:
   the occurrence lemma for with the Clay clauses already inside φ_Clay's acceptsWithin as its premises
   (no new definitions; φ_Clay / acceptsWithin unchanged). Clause map:
   1.3 U fixed  : polyBoundGraph_spec / σ_SAT_matrix_spec (the clock clause of σ_SAT_matrix is t = |x|^k+k, k fixed before ∀x)
   1.2 process not skipped : acceptsWithin_encode (accepting within t = the universal simulation run for exactly t steps)
   1.1 one cell per step   : stmtF_task_holds (iii) (run M w (m+1) = step M (run M w m))
   Conclusion: about the all-step s occurring in p.derivation. -/
import PCNPStep2.StepT
import PCNPStep2.CutFreeConsistency
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PCNPStep2

theorem exceed_U_not_completed_clay
    -- Clay 1.3 (inside σ_SAT_matrix): the clock clause
    (h13 : ∀ t x k, polyBoundGraph.Evalb (t :> ![x, k]) ↔ t = polyBoundChar (List.Vector.ofFn ![x, k]))
    -- Clay 1.2 (inside acceptsWithin): acceptance within t is the universal run for exactly t steps
    (h12 : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (w : List Bool) (t : ℕ),
      acceptsWithin (Encodable.encode d) (Encodable.encode w) t ↔
        Turing.MultiTapeTM.Universal.universal (d, w.map Turing.MultiTapeTM.Universal.eBit, t) =
          ([Turing.MultiTapeTM.Universal.eBit true], true))
    -- Clay 1.1: one step per configuration
    (h11 : ∀ (M : Env.TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (Env.run M w m).IsHalting),
      Env.run M w (m + 1) = Env.step M (Env.run M w m) h)
    -- the problem's own rules are legitimate (route A)
    (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    ∀ p : 𝗭𝗙𝗖.Proof (∼φ_Clay), LK.Derivation.IsCutFree p.derivation →
      ∀ (Γ : LK.Sequent ℒₛₑₜ)
        (s : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free (Rewriting.emb (∼(isNatOp.operator ![#0] ⋏
            toSet (∃¹ ∀¹ ∃¹ σ_SAT_matrix))))⦄),
        ¬ StepOf (LK.Derivation.all s) p.derivation := by
  intro p hp Γ s hs
  -- the judged premise is ∼(our formula), whose matrix is these three clauses at step t
  obtain ⟨hJ, hMat, hTgt⟩ := endpoint_8_3_is_step_t
  -- / Prop H: 把“一旦超出”写死为仍要求不超过 U — on the same clauses, t = U, residual > 0 under fixed k
  have hH := step_t_not_written_out
  have hsub : LK.Derivation.IsCutFree (LK.Derivation.all s) := isCutFree_of_stepOf hs hp
  trace_state
  sorry

/-- The three clause premises are exactly the existing proved clauses (nothing assumed beyond hCon). -/
example : (∀ t x k, polyBoundGraph.Evalb (t :> ![x, k]) ↔ t = polyBoundChar (List.Vector.ofFn ![x, k])) ∧
    (∀ (d : Turing.MultiTapeTM.Universal.Desc) (w : List Bool) (t : ℕ),
      acceptsWithin (Encodable.encode d) (Encodable.encode w) t ↔
        Turing.MultiTapeTM.Universal.universal (d, w.map Turing.MultiTapeTM.Universal.eBit, t) =
          ([Turing.MultiTapeTM.Universal.eBit true], true)) ∧
    (∀ (M : Env.TuringMachine Bool) (w : List Bool) (m : ℕ) (h : ¬ (Env.run M w m).IsHalting),
      Env.run M w (m + 1) = Env.step M (Env.run M w m) h) :=
  ⟨polyBoundGraph_spec, acceptsWithin_encode, (stmtF_task_holds 0).2.2⟩

end PCNPStep2
