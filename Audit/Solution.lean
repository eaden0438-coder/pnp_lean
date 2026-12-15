import Audit.Sigma1Syn
import Audit.PinnedCode
import Audit.PinnedGraph
import Audit.PinnedNat
import Audit.PinnedTH
import Audit.PATH
import Audit.PinnedUniqPA
import Audit.PABeta
import Audit.PAEuclid
import Audit.PALeib
import Audit.PABetaEx
import Audit.PADiag
import Audit.PADiagSent
import Audit.PAOff
import Audit.PALen
import Audit.PACur
import Audit.PARec2
import Audit.PARec
import Audit.PAPrec
import Audit.PAPair
import Audit.PABetaRd
import Audit.CompositeChain
import Audit.CandidateObstacle
import Audit.SettlingSetMinimum
import Audit.ReadingOne
import Audit.ComponentTheorems
import Audit.TaskLoop
import Audit.AttachedSlot
import Audit.LossCount
import Audit.FoldDerived
import Audit.ReadStepCount
import Audit.LossTheorem
import Audit.DatumSettles
import Audit.SettlesPerInstance
import Audit.RequiredTask
import Audit.SearchFromDecision
import Audit.ReadSetTheorem
import Audit.NoLastRound
import Audit.NeverEmptyBridge
import Audit.NeverEmptyEnds
import Audit.StepsRuleIff
import Audit.SearchMachine
import Audit.RulesM
import Audit.Adequacy
import Audit.RunPremiseRemoved
import Audit.Wiring
import Audit.CellsOnMachine
import Audit.CandidateCells
import Audit.OfficialMatch
import Audit.DeriveShared
import Audit.SelectionTask
import Audit.OfficialK
open FFL FFL.FirstOrder PCNPStep2 Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace Audit

theorem step1_official : ℕ↓[ℒₒᵣ] ⊧ σ_SAT ↔ Millennium.ClayPVersusNP :=
  PCNPStep2.nat_models_σ_SAT_iff

theorem sat_P_clay : SAT ∈ P encCNF ↔ Millennium.ClayPVersusNP :=
  PCNPStep2.SAT_mem_P_iff_ClayPVersusNP

theorem sat_P_acceptsWithin : SAT ∈ P encCNF ↔ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x :=
  PCNPStep2.SAT_mem_P_iff_exists_acceptsWithin_polyBound

theorem polyBound_official : ∀ (φ : CNF ℕ) (k : ℕ), polyBound (encode (encCNF φ)) k = (encCNF φ).length ^ k + k :=
  PCNPStep2.polyBound_encCNF

theorem satNat_official : ∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.Satisfiable :=
  PCNPStep2.SatNat_encCNF

theorem satFormula_official : ∀ x : ℕ, satFormula.Evalb ![x] ↔ SatNat x :=
  PCNPStep2.satFormula_spec

theorem envOfSat_pol : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool), ClosedS envOfSat f ↔ ClosedS cnfLangS f :=
  PCNPStep2.envOfSat_pol_eq

theorem envOfSat_only : OnlyProjectionsS envOfSat :=
  PCNPStep2.envOfSat_only

theorem chain : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) :=
  chainM

theorem verum : ClayDerivesRuleM ⊤ :=
  verumM

theorem fit_whitebox : ∀ (x k t : ℕ), FitRuleM envOfSat (fun _ => x) (fun _ => k) (fun _ => t) ↔ t ≤ polyBound x k ∧ (varCount x + 1) * 2 ^ varCount x ≤ polyBound x k :=
  fitRuleM_envOfSat_const_iff

theorem fit_n_one : ∀ k : ℕ, FitRuleM envOfSat (fun _ => encode [false]) (fun _ => k) (fun _ => polyBound (encode [false]) k) :=
  fun _ => fitRuleM_small_input envOfSat _ _ _ (fun _ => by rw [inputLen_encode]; simp) (fun _ => le_refl _)

theorem fit_free_none : ∀ (k : ℕ) (c : (ℕ → ℕ) → ℕ), ¬ FitRuleM envOfSat (fun f => f 0) (fun _ => k) c :=
  threeSAT_blockedM

theorem nae_free_none : ∀ (k : ℕ) (c : (ℕ → ℕ) → ℕ), ¬ FitRuleM naeLangS (fun f => f 0) (fun _ => k) c :=
  nae_blockedM

theorem six_free : ∃ k₀, ∀ k, k₀ ≤ k → ∀ (c : (ℕ → ℕ) → ℕ), meets (fun f => f 0) (fun _ => k) c → FitRuleM twoLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM hornLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM dualHornLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM xorLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM onesLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM zerosLangS (fun f => f 0) (fun _ => k) c :=
  six_freeM

theorem twoSAT_formula_free : ∃ k₀, ∀ k, k₀ ≤ k → ∀ (c : (ℕ → ℕ) → ℕ), meets (fun f => f 0) (fun _ => k) c → FitRuleM envOf2Sat (fun f => f 0) (fun _ => k) c :=
  twoSAT_freeM

theorem nonconst_clayDerivesRule : ClayDerivesRuleM ⊤ ∧ (Entailment.Consistent 𝗣𝗔 → ¬ ClayDerivesRuleM σ_SAT) :=
  ⟨verumM, fun h => (chainM h).1⟩

theorem nonconst_fitRule : FitRuleM envOfSat (fun _ => encode [false]) (fun _ => 0) (fun _ => polyBound (encode [false]) 0) ∧ ¬ FitRuleM envOfSat (fun f => f 0) (fun _ => 0) (fun _ => 0) :=
  ⟨fitRuleM_small_input envOfSat _ _ _ (fun _ => by rw [inputLen_encode]; simp) (fun _ => le_refl _), threeSAT_blockedM 0 _⟩

theorem diag_models : ℕ↓[ℒₒᵣ] ⊧ σOf ρDiag ↔ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ ¬ acceptsWithin x x (polyBound x x) :=
  by rw [models_σOf]; simp only [ρDiag_spec]

theorem sigmaOf_sat_models : ℕ↓[ℒₒᵣ] ⊧ σOf satFormula ↔ Millennium.ClayPVersusNP :=
  nat_models_σ_SAT_iff

theorem diag_unpresented : ∀ Γ : LangS, ¬ ∀ x, ρDiag.Evalb ![x] ↔ SATΓ Γ x :=
  ρDiag_unpresented

theorem gen_faithful : ∀ φ : Sentence ℒₒᵣ, ClayDerivesOf envOfFormula satFormula φ ↔ ClayDerivesRuleM φ :=
  clayDerivesOf_sat

theorem gap_general : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (ρ : ArithmeticSemisentence 1), (∀ Γ : LangS, ¬ ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) → ¬ ClayDerivesOf envOfFormula ρ (∼σOf ρ) :=
  fun hCon _ h => ne_blocked_unpresented hCon h

theorem gap_diag : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesOf envOfFormula ρDiag (∼σOf ρDiag) :=
  diag_blocked_gap

theorem fix_sat : envOfFormulaP satFormula = envOfSat :=
  envOfFormulaP_sat

theorem fix_faithful : ∀ φ : Sentence ℒₒᵣ, ClayDerivesOf envOfFormulaP satFormula φ ↔ ClayDerivesRuleM φ :=
  clayDerivesOfP_sat

theorem chain_fixed : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesOf envOfFormulaP satFormula σ_SAT ∧ ¬ ClayDerivesOf envOfFormulaP satFormula (∼σ_SAT) :=
  PCNPStep2.chain_fixed

theorem fix_diag_empty : envOfFormulaP ρDiag = ∅ :=
  envOfFormulaP_unpresented ρDiag_unpresented

theorem diag_env_not_only : ¬ OnlyProjectionsS (envOfFormulaP ρDiag) :=
  PCNPStep2.diag_env_not_only

theorem shape_vs_env : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesOf envOfFormulaP satFormula (∼σOf satFormula) ∧ ¬ OnlyProjectionsS (envOfFormulaP ρDiag) ∧ OnlyProjectionsS (envOfFormulaP satFormula) :=
  PCNPStep2.shape_vs_env

theorem neg_sigma_SAT_models : ℕ↓[ℒₒᵣ] ⊧ ∼σ_SAT ↔ ¬ Millennium.ClayPVersusNP :=
  nat_models_neg_σ_SAT_iff

theorem op_six_fold : ∀ {Γ : LangS}, (ClosedS Γ op0 → FoldsLoss Γ) ∧ (ClosedS Γ op1 → FoldsLoss Γ) ∧ (ClosedS Γ opAnd → FoldsLoss Γ) ∧ (ClosedS Γ opOr → FoldsLoss Γ) ∧ (ClosedS Γ opMaj → FoldsLoss Γ) ∧ (ClosedS Γ opMin → FoldsLoss Γ) :=
  six_fold

theorem op_absorbs_folds : ∀ {Γ : LangS}, AbsorbsLoss Γ → FoldsLoss Γ :=
  absorbs_folds

theorem op_only_not_folds : ∀ {Γ : LangS}, OnlyProjectionsS Γ → ¬ FoldsLoss Γ :=
  only_not_folds

theorem op_every_shortcut_is_projection : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS envOfSat f → ∃ i : Fin m, f = fun t => t i :=
  envOfSat_structure_only_projections

theorem op_envOfSat_not_folds : ¬ FoldsLoss envOfSat :=
  envOfSat_not_folds

theorem cl_lemma : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool), ((∃ b, f = fun _ => b) ∨ ¬ ∃ (i : Fin m) (g : Bool → Bool), f = fun t => g (t i)) → Pres f op0 ∨ Pres f op1 ∨ Pres f opAnd ∨ Pres f opOr ∨ Pres f opMaj ∨ Pres f opMin :=
  fun f h => clone_lemma f h

theorem cl_tern_classify : ∀ {g : (Fin 3 → Bool) → Bool}, SelfDual g → Idem g → g = (fun t => t 0) ∨ g = (fun t => t 1) ∨ g = (fun t => t 2) ∨ g = opMaj ∨ g = opMin ∨ g = gNx ∨ g = gNy ∨ g = gNz :=
  fun hs hi => tern_classify hs hi

theorem cl_proj_of_minors : ∀ {m : ℕ} {f : (Fin m → Bool) → Bool}, SelfDual f → Idem f → (∀ c : Fin m → Fin 3, ∃ j : Fin 3, minorOf f c = fun t => t j) → ∃ i, f = fun t => t i :=
  fun hs hi hp => proj_of_minors hs hi hp

theorem cl_folds_iff_absorbs : ∀ (Γ : LangS), FoldsLoss Γ ↔ AbsorbsLoss Γ :=
  foldsLoss_iff_absorbsLoss

theorem cl_opNeg_single : ¬ ((∃ b, opNeg = fun _ => b) ∨ ¬ ∃ (i : Fin 1) (g : Bool → Bool), opNeg = fun t => g (t i)) :=
  opNeg_not_folding

theorem nae_pol_exact : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool), ClosedS naeLangS f ↔ ∃ i : Fin m, f = (fun t => t i) ∨ f = (fun t => !t i) :=
  fun f => nae_pol f

theorem nae_not_folds_op : ¬ FoldsLoss naeLangS :=
  nae_not_folds

theorem nae_chain97_op : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerives97 naeLangS σ_SAT ∧ ¬ ClayDerives97 naeLangS (∼σ_SAT) :=
  nae_chain_op97

theorem hacc_subformula : ∀ {L : Language} {F : Proposition L → Prop}, SubClosed F → ∀ {Θ : LK.Sequent L} {s : ⊢ᴸᴷ¹ Θ} {Γ : LK.Sequent L} {d : ⊢ᴸᴷ¹ Γ}, StepOf s d → LK.Derivation.IsCutFree d → (∀ φ ∈ Γ, F φ) → ∀ φ ∈ Θ, F φ :=
  fun {_ _} hF {_ _ _ _} h hc hΓ => stepOf_subClosed hF h hc hΓ

theorem hacc_marked_sub : Tm ⊆ 𝗣𝗔 :=
  Tm_sub

theorem hacc_marked_proves : ∀ {φ : ArithmeticSentence}, 𝗣𝗔 ⊢ φ → Tm ⊢ φ :=
  fun h => Tm_proves h

theorem hacc_marked_ind : ∀ ψ : Semiformula ℒₒᵣ ℕ 1, Tm ⊢ Semiformula.univCl (FFL.FirstOrder.Arithmetic.succInd ψ) :=
  Tm_ind

theorem hacc_PA_syn : Tm ⊢* 𝗣𝗔 :=
  Tm_PA

theorem hacc_access_excluded : ∀ (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1) {n : ℕ} (ω : Rew ℒₒᵣ Empty 4 ℕ (n + 1)), ¬ NoBad (accessMatrix P A S).complexity (∃¹ (ω ▹ accessMatrix P A S) : Semiformula ℒₒᵣ ℕ n) :=
  fun P A S {_} ω => not_noBad_access P A S ω

theorem hacc_transfer_free : ∀ {ρ : ArithmeticSemisentence 1}, (∀ Γ : LangS, ¬ ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) → 𝗣𝗔 ⊢ ∼σOf ρ → ClayDerivesOf envOfFormulaP ρ (∼σOf ρ) :=
  fun h hp => transfer_free h hp

theorem hacc_diag_transfer_free : 𝗣𝗔 ⊢ ∼σOf ρDiag → ClayDerivesOf envOfFormulaP ρDiag (∼σOf ρDiag) :=
  diag_transfer_free

section Syn
open FFL.FirstOrder.Arithmetic

theorem syn_provable : ∀ {σ : ArithmeticSentence}, Thm 𝗣𝗔⁻ (σ : Proposition ℒₒᵣ) → 𝗣𝗔⁻ ⊢ σ :=
  fun h => Thm.provable h

theorem syn_mp : ∀ {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {φ ψ : Proposition ℒₒᵣ}, Hyp T H (φ 🡒 ψ) → Hyp T H φ → Hyp T H ψ :=
  fun h1 h2 => Hyp.mp h1 h2

theorem syn_add_comm : ∀ (H : Finset (Proposition ℒₒᵣ)) (t u : SyntacticTerm ℒₒᵣ), Hyp PAm H “!!t + !!u = !!u + !!t” :=
  fun _ t u => PA_add_comm_syn t u

theorem syn_add_assoc : ∀ (H : Finset (Proposition ℒₒᵣ)) (t u v : SyntacticTerm ℒₒᵣ), Hyp PAm H “(!!t + !!u) + !!v = !!t + (!!u + !!v)” :=
  fun _ t u v => PA_add_assoc_syn t u v

theorem syn_mul_comm : ∀ (H : Finset (Proposition ℒₒᵣ)) (t u : SyntacticTerm ℒₒᵣ), Hyp PAm H “!!t * !!u = !!u * !!t” :=
  fun _ t u => PA_mul_comm_syn t u

theorem syn_mul_assoc : ∀ (H : Finset (Proposition ℒₒᵣ)) (t u v : SyntacticTerm ℒₒᵣ), Hyp PAm H “(!!t * !!u) * !!v = !!t * (!!u * !!v)” :=
  fun _ t u v => PA_mul_assoc_syn t u v

theorem syn_lt_trans : ∀ {H : Finset (Proposition ℒₒᵣ)} {t u v : SyntacticTerm ℒₒᵣ}, Hyp PAm H “!!t < !!u” → Hyp PAm H “!!u < !!v” → Hyp PAm H “!!t < !!v” :=
  fun l1 l2 => PA_lt_trans_syn l1 l2

theorem syn_num_add : ∀ (H : Finset (Proposition ℒₒᵣ)) (n m : ℕ), Hyp PAm H “!!(nm n) + !!(nm m) = !!(nm (n+m))” :=
  fun _ n m => PA_num_add_syn n m

theorem syn_num_mul : ∀ (H : Finset (Proposition ℒₒᵣ)) (n m : ℕ), Hyp PAm H “!!(nm n) * !!(nm m) = !!(nm (n*m))” :=
  fun _ n m => PA_num_mul_syn n m

theorem syn_num_lt : ∀ (H : Finset (Proposition ℒₒᵣ)) {n m : ℕ}, n < m → Hyp PAm H “!!(nm n) < !!(nm m)” :=
  fun _ _ _ h => PA_num_lt_syn h

theorem syn_num_ne : ∀ (H : Finset (Proposition ℒₒᵣ)) {n m : ℕ}, n ≠ m → Hyp PAm H (∼“!!(nm n) = !!(nm m)”) :=
  fun _ _ _ h => PA_num_ne_syn h

theorem syn_num_nlt : ∀ (H : Finset (Proposition ℒₒᵣ)) {n m : ℕ}, ¬ n < m → Hyp PAm H (∼“!!(nm n) < !!(nm m)”) :=
  fun _ _ _ h => PA_num_nlt_syn h

theorem syn_term_eval : ∀ (H : Finset (Proposition ℒₒᵣ)) {n : ℕ} (t : Semiterm ℒₒᵣ Empty n) (v : Fin n → ℕ), Hyp PAm H “!!(Rew.embSubsts (fun i => nm (v i)) t) = !!(nm (t.valb (M := ℕ) v))” :=
  fun _ _ t v => PA_term_eval_syn t v

theorem syn_sigma1_complete : ∀ (H : Finset (Proposition ℒₒᵣ)) {n : ℕ} {φ : ArithmeticSemisentence n}, SigLit φ → ∀ (v : Fin n → ℕ), φ.Evalb (M := ℕ) v → Hyp PAm H (nmSubst v ▹ φ) :=
  fun _ _ _ hφ v h => PA_sigma1_complete_syn hφ v h

theorem syn_sigma1_sentence : ∀ {σ : ArithmeticSentence}, SigLit σ → σ.Evalb (M := ℕ) ![] → 𝗣𝗔⁻ ⊢ σ :=
  fun hσ h => PA_sigma1_complete_sentence hσ h

theorem syn_hyp_allI : ∀ {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {ψ : Semiproposition ℒₒᵣ 1}, Hyp T (H.image Rewriting.shift) (Rewriting.free ψ) → Hyp T H (∀¹ ψ) :=
  fun h => Hyp.allI h

theorem syn_hyp_exE : ∀ {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {φ : Semiproposition ℒₒᵣ 1} {χ : Proposition ℒₒᵣ}, Hyp T H (∃¹ φ) → Hyp T (insert (Rewriting.free φ) (H.image Rewriting.shift)) (Rewriting.shift χ) → Hyp T H χ :=
  fun h k => Hyp.exE h k

theorem syn_lt_succ : ∀ {H : Finset (Proposition ℒₒᵣ)} {u : SyntacticTerm ℒₒᵣ} (N : ℕ), Hyp PAm H “!!u < !!(nm (N+1))” → Hyp PAm H (“!!u < !!(nm N)” ⋎ “!!u = !!(nm N)”) :=
  fun N h => PA_lt_succ_syn N h

theorem syn_lt_num_cases : ∀ {u : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (N : ℕ) {H : Finset (Proposition ℒₒᵣ)}, Hyp PAm H “!!u < !!(nm N)” → (∀ i < N, Hyp PAm (insert “!!u = !!(nm i)” H) χ) → Hyp PAm H χ :=
  fun N _ h k => PA_lt_num_cases_syn N h k

theorem syn_sigma1_ctx : ∀ {n : ℕ} {φ : ArithmeticSemisentence n}, SigLit φ → ∀ (v : Fin n → ℕ) (H : Finset (Proposition ℒₒᵣ)) (τ : Fin n → SyntacticTerm ℒₒᵣ), (∀ i, Hyp PAm H “!!(τ i) = !!(nm (v i))”) → φ.Evalb (M := ℕ) v → Hyp PAm H (Rew.embSubsts τ ▹ φ) :=
  fun hφ v H τ hτ h => PA_sigma1_complete_ctx hφ v H τ hτ h

theorem syn_siglit_ball : ∀ {n : ℕ} (t : Semiterm ℒₒᵣ Empty n) {φ : ArithmeticSemisentence (n + 1)}, SigLit φ → SigLit (Semiformula.ballLT t φ) :=
  by intro n t φ h; exact SigLit.ball (φ := φ) t h

end Syn

section Pin
open FFL.FirstOrder.Arithmetic

theorem pin_tot_cPrec : ∀ {n : ℕ} {cf : Nat.ArithPart₁.Code n} {cg : Nat.ArithPart₁.Code (n + 2)} {f : (Fin n → ℕ) → ℕ} {g : (Fin (n + 2) → ℕ) → ℕ}, Pin.Tot cf f → Pin.Tot cg g → Pin.Tot (Pin.cPrec cf cg) (fun v => Pin.recF f g (v 0) (Matrix.vecTail v)) :=
  fun hf hg => Pin.tot_cPrec hf hg

theorem pin_tot_cBeta : ∀ {n : ℕ} {z i : Nat.ArithPart₁.Code n} {fz fi : (Fin n → ℕ) → ℕ}, Pin.Tot z fz → Pin.Tot i fi → Pin.Tot (Pin.cBeta z i) (fun v => Nat.beta (fz v) (fi v)) :=
  fun hz hi => Pin.tot_cBeta hz hi

theorem pin_tot_cInputLen : Pin.Tot Pin.cInputLen (fun v => inputLen (v 0)) :=
  Pin.tot_cInputLen

theorem pin_inputLen_eq : ∀ x : ℕ, inputLen x = if Pin.okP x then Pin.Lf x else 0 :=
  Pin.inputLen_eq

theorem pin_c_poly_eval : Nat.ArithPart₁.Code.eval Pin.c_poly (fun v => Part.some (polyBoundChar v)) :=
  Pin.c_poly_eval

theorem pin_polyBoundGraph_sigma1 : FFL.FirstOrder.Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 Pin.polyBoundGraphPinned :=
  Pin.polyBoundGraphPinned_sigma1

theorem pin_polyBoundGraph_spec : ∀ t x k : ℕ, Pin.polyBoundGraphPinned.Evalb (t :> ![x, k]) ↔ t = polyBound x k :=
  Pin.polyBoundGraphPinned_spec

theorem pin_polyBoundGraph_agree : ∀ t x k : ℕ, Pin.polyBoundGraphPinned.Evalb (t :> ![x, k]) ↔ polyBoundGraph.Evalb (t :> ![x, k]) :=
  Pin.polyBoundGraphPinned_agree

end Pin

section Pin
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem pin_SimE_eval : ∀ (t : ℕ) (d : Turing.MultiTapeTM.Universal.Desc) (xs : List ℕ), Pin.Ex.SimE.eval ![t, encode d, encode xs] = Nat.pair (encode ((Turing.MultiTapeTM.Universal.stepOut d xs)^[t] (Turing.MultiTapeTM.Universal.init d, [])).1) (encode ((Turing.MultiTapeTM.Universal.stepOut d xs)^[t] (Turing.MultiTapeTM.Universal.init d, [])).2.reverse) :=
  fun t d xs => Pin.Ex.SimE_eval t d xs

theorem pin_AccE_eval : ∀ e x t : ℕ, Pin.Ex.AccE.eval ![e, x, t] = acceptsChar (List.Vector.ofFn ![e, x, t]) :=
  fun e x t => Pin.Ex.AccE_eval e x t

theorem pin_tot_c_acc : Pin.Tot Pin.c_acc (fun v => acceptsChar (List.Vector.ofFn v)) :=
  Pin.tot_c_acc

theorem pin_c_acc_eval : Nat.ArithPart₁.Code.eval Pin.c_acc (fun v => Part.some (acceptsChar v)) :=
  Pin.c_acc_eval

theorem pin_acceptsWithinGraph_sigma1 : FFL.FirstOrder.Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 Pin.acceptsWithinGraphPinned :=
  Pin.acceptsWithinGraphPinned_sigma1

theorem pin_acceptsWithinGraph_spec : ∀ y e x t : ℕ, Pin.acceptsWithinGraphPinned.Evalb (y :> ![e, x, t]) ↔ y = acceptsChar (List.Vector.ofFn ![e, x, t]) :=
  Pin.acceptsWithinGraphPinned_spec

theorem pin_acceptsWithinGraph_agree : ∀ y e x t : ℕ, Pin.acceptsWithinGraphPinned.Evalb (y :> ![e, x, t]) ↔ acceptsWithinGraph.Evalb (y :> ![e, x, t]) :=
  Pin.acceptsWithinGraphPinned_agree

theorem pin_acceptsWithinFormula_spec : ∀ e x t : ℕ, Pin.acceptsWithinFormulaPinned.Evalb ![e, x, t] ↔ acceptsWithin e x t :=
  Pin.acceptsWithinFormulaPinned_spec

theorem pin_acceptsWithinFormula_agree : ∀ e x t : ℕ, Pin.acceptsWithinFormulaPinned.Evalb ![e, x, t] ↔ acceptsWithinFormula.Evalb ![e, x, t] :=
  Pin.acceptsWithinFormulaPinned_agree

theorem pin_matOf_access : ∀ ρ : ArithmeticSemisentence 1, Pin.matOfPinned ρ = accessMatrix Pin.polyBoundGraphPinned Pin.acceptsWithinFormulaPinned ρ :=
  Pin.matOfPinned_access

theorem pin_σOf_def : ∀ ρ : ArithmeticSemisentence 1, Pin.σOfPinned ρ = ∃¹ ∃¹ ∀¹ ∃¹ Pin.matOfPinned ρ :=
  fun _ => rfl

theorem pin_ρDiag_def : Pin.ρDiagPinned = ∃¹ (Pin.polyBoundGraphPinned /[#0, #1, #1] ⋏ ∼(Pin.acceptsWithinFormulaPinned /[#1, #1, #0])) :=
  rfl

theorem pin_ρDiag_spec : ∀ x : ℕ, Pin.ρDiagPinned.Evalb ![x] ↔ ¬ acceptsWithin x x (polyBound x x) :=
  Pin.ρDiagPinned_spec

theorem pin_ρDiag_agree : ∀ x : ℕ, Pin.ρDiagPinned.Evalb ![x] ↔ ρDiag.Evalb ![x] :=
  Pin.ρDiagPinned_agree

theorem pin_models_σOf : ∀ ρ : ArithmeticSemisentence 1, ℕ↓[ℒₒᵣ] ⊧ Pin.σOfPinned ρ ↔ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ ρ.Evalb ![x] :=
  Pin.models_σOfPinned

theorem pin_σOf_agree : ∀ ρ : ArithmeticSemisentence 1, ℕ↓[ℒₒᵣ] ⊧ Pin.σOfPinned ρ ↔ ℕ↓[ℒₒᵣ] ⊧ σOf ρ :=
  Pin.σOfPinned_agree

theorem pin_σOf_diag_agree : ℕ↓[ℒₒᵣ] ⊧ Pin.σOfPinned Pin.ρDiagPinned ↔ ℕ↓[ℒₒᵣ] ⊧ σOf ρDiag :=
  Pin.σOfPinned_diag_agree

theorem pin_diag_models : ℕ↓[ℒₒᵣ] ⊧ Pin.σOfPinned Pin.ρDiagPinned ↔ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ ¬ acceptsWithin x x (polyBound x x) :=
  Pin.diagPinned_models

end Pin

section Pin
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem pin_not_acceptsWithin_seven : ∀ e t : ℕ, ¬ acceptsWithin e 7 t :=
  Pin.not_acceptsWithin_seven

theorem pin_ρDiag_seven : Pin.ρDiagPinned.Evalb ![7] :=
  Pin.ρDiagPinned_seven

theorem pin_not_decides_ρDiag : ¬ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ Pin.ρDiagPinned.Evalb ![x] :=
  Pin.not_decides_ρDiagPinned

theorem pin_nat_not_models_σOf_ρDiag : ¬ ℕ↓[ℒₒᵣ] ⊧ Pin.σOfPinned Pin.ρDiagPinned :=
  Pin.nat_not_models_σOfPinned_ρDiagPinned

theorem pin_nat_models_not_σOf_ρDiag : ℕ↓[ℒₒᵣ] ⊧ ∼Pin.σOfPinned Pin.ρDiagPinned :=
  Pin.nat_models_not_σOfPinned_ρDiagPinned

theorem nat_models_not_σOf_ρDiag : ℕ↓[ℒₒᵣ] ⊧ ∼σOf ρDiag :=
  Pin.nat_models_not_σOf_ρDiag

end Pin

section TH
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem th_DiagE_eval : ∀ x : ℕ, Pin.Ex.DiagE.eval ![x] = (open Classical in if Pin.DiagTHP x then 1 else 0) :=
  Pin.Ex.DiagE_eval

theorem th_c_diagTH_eval : Nat.ArithPart₁.Code.eval Pin.c_diagTH (fun v => Part.some (Pin.diagTHChar v)) :=
  Pin.c_diagTH_eval

theorem th_ρDiagTH_def : Pin.ρDiagTH = (code Pin.c_diagTH : ArithmeticSemisentence 2) /[‘1’, #0] :=
  rfl

theorem th_σOfTH_def : Pin.σOfTH = Pin.σOfPinned Pin.ρDiagTH :=
  rfl

theorem th_DiagTHP_def : ∀ x : ℕ, Pin.DiagTHP x ↔ ∃ w : List Bool, decode (α := List Bool) x = some w ∧ ¬ acceptsWithin (w.count true) x (polyBound x (w.count false)) :=
  fun _ => Iff.rfl

theorem th_ρDiagTH_spec : ∀ x : ℕ, Pin.ρDiagTH.Evalb ![x] ↔ Pin.DiagTHP x :=
  Pin.ρDiagTH_spec

theorem th_illformed_agree : ∀ x : ℕ, decode (α := List Bool) x = none → ∀ e t : ℕ, (acceptsWithin e x t ↔ Pin.ρDiagTH.Evalb ![x]) :=
  Pin.illformed_agree

theorem th_counterexample_wellformed : ∀ e k x : ℕ, ¬ (acceptsWithin e x (polyBound x k) ↔ Pin.ρDiagTH.Evalb ![x]) → (decode (α := List Bool) x).isSome :=
  Pin.counterexample_wellformed

theorem th_diagInput_wellformed : ∀ e k : ℕ, decode (α := List Bool) (encode (Pin.diagInput e k)) = some (Pin.diagInput e k) :=
  Pin.diagInput_wellformed

theorem th_ρDiagTH_diagInput : ∀ e k : ℕ, Pin.ρDiagTH.Evalb ![encode (Pin.diagInput e k)] ↔ ¬ acceptsWithin e (encode (Pin.diagInput e k)) (polyBound (encode (Pin.diagInput e k)) k) :=
  Pin.ρDiagTH_diagInput

theorem th_not_decides_ρDiagTH : ¬ ∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ Pin.ρDiagTH.Evalb ![x] :=
  Pin.not_decides_ρDiagTH

theorem th_nat_models_not_σOfTH : ℕ↓[ℒₒᵣ] ⊧ ∼Pin.σOfTH :=
  Pin.nat_models_not_σOfTH

end TH

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem pa_uimp_diagMat : ∀ (T : ArithmeticTheory) (ρ : ArithmeticSemisentence 1), Pin.UImp T (Pin.diagMat ρ) (∼Pin.matOfPinned ρ) :=
  fun _ ρ => Pin.uimp_diagMat ρ

theorem pa_diagSent_def : ∀ ρ : ArithmeticSemisentence 1, Pin.diagSent ρ = ∀¹ ∀¹ ∃¹ ∀¹ Pin.diagMat ρ :=
  fun _ => rfl

theorem pa_diagMat_def : ∀ ρ : ArithmeticSemisentence 1, Pin.diagMat ρ = (Pin.polyBoundGraphPinned /[#0, #1, #2] 🡒 ((ρ /[#1]) 🡘 ∼(Pin.acceptsWithinFormulaPinned /[#3, #1, #0]))) :=
  fun _ => rfl

theorem pa_provable_not_σOfPinned_of_diag : ∀ (T : ArithmeticTheory) (ρ : ArithmeticSemisentence 1), T ⊢ Pin.diagSent ρ → T ⊢ (∼Pin.σOfPinned ρ : ArithmeticSentence) :=
  fun _ ρ h => Pin.provable_not_σOfPinned_of_diag ρ h

theorem pa_not_σOfTH_of_diag : 𝗣𝗔 ⊢ Pin.diagSent Pin.ρDiagTH → 𝗣𝗔 ⊢ (∼Pin.σOfTH : ArithmeticSentence) :=
  Pin.PA_not_σOfTH_of_diag

theorem pa_nat_models_diagSent_TH : ℕ↓[ℒₒᵣ] ⊧ Pin.diagSent Pin.ρDiagTH :=
  Pin.nat_models_diagSent_TH

theorem pa_diagMatOff_def : ∀ ρ : ArithmeticSemisentence 1, Pin.diagMatOff ρ = (polyBoundGraph /[#0, #1, #2] 🡒 ((ρ /[#1]) 🡘 ∼(acceptsWithinFormula /[#3, #1, #0]))) :=
  fun _ => rfl

theorem pa_provable_not_σOf_of_diag : ∀ (T : ArithmeticTheory) (ρ : ArithmeticSemisentence 1), T ⊢ Pin.diagSentOff ρ → T ⊢ (∼σOf ρ : ArithmeticSentence) :=
  fun _ ρ h => Pin.provable_not_σOf_of_diag ρ h

theorem pa_not_acceptsWithin_one : ∀ x t : ℕ, ¬ acceptsWithin 1 x t :=
  Pin.not_acceptsWithin_one

theorem pa_ρDiagTH_unpresented : ∀ Γ : LangS, ¬ ∀ x, Pin.ρDiagTH.Evalb ![x] ↔ SATΓ Γ x :=
  Pin.ρDiagTH_unpresented

theorem pa_diagTH_transfer_free : 𝗣𝗔 ⊢ ∼σOf Pin.ρDiagTH → ClayDerivesOf envOfFormulaP Pin.ρDiagTH (∼σOf Pin.ρDiagTH) :=
  Pin.diagTH_transfer_free

theorem pa_diagTH_transfer_of_diag : 𝗣𝗔 ⊢ Pin.diagSentOff Pin.ρDiagTH → ClayDerivesOf envOfFormulaP Pin.ρDiagTH (∼σOf Pin.ρDiagTH) :=
  Pin.diagTH_transfer_of_diag

theorem pa_nat_not_models_σOf_ρDiagTH : ¬ ℕ↓[ℒₒᵣ] ⊧ σOf Pin.ρDiagTH :=
  Pin.nat_models_not_σOf_ρDiagTH

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem pa_uniq_codeAux : ∀ {k : ℕ} (c : Nat.ArithPart₁.Code k), CU.UniqC c :=
  fun c => CU.uniq_codeAux c

theorem pa_UniqC_def : ∀ {k : ℕ} (c : Nat.ArithPart₁.Code k), CU.UniqC c ↔ ∀ (H : Finset (Proposition ℒₒᵣ)) (τ1 τ2 : Fin (k + 1) → SyntacticTerm ℒₒᵣ), (∀ j : Fin k, Hyp PAm H “!!(τ1 j.succ) = !!(τ2 j.succ)”) → Hyp PAm H (Rew.bind ![] τ1 ▹ codeAux c) → Hyp PAm H (Rew.bind ![] τ2 ▹ codeAux c) → Hyp PAm H “!!(τ1 0) = !!(τ2 0)” :=
  fun _ => Iff.rfl

theorem pa_code_uniq_syn : ∀ {k : ℕ} (c : Nat.ArithPart₁.Code k) {H : Finset (Proposition ℒₒᵣ)} (y1 y2 : SyntacticTerm ℒₒᵣ) (x1 x2 : Fin k → SyntacticTerm ℒₒᵣ), (∀ j, Hyp PAm H “!!(x1 j) = !!(x2 j)”) → Hyp PAm H (Rew.embSubsts (y1 :> x1) ▹ FFL.FirstOrder.Arithmetic.code c) → Hyp PAm H (Rew.embSubsts (y2 :> x2) ▹ FFL.FirstOrder.Arithmetic.code c) → Hyp PAm H “!!y1 = !!y2” :=
  CU.code_uniq_syn

theorem pa_codeUniqMat_def : ∀ {k : ℕ} (c : Nat.ArithPart₁.Code k), CU.codeUniqMat c = ((Rew.subst (#1 :> fun j => #(j.addNat 2)) ▹ FFL.FirstOrder.Arithmetic.code c) 🡒 (Rew.subst (#0 :> fun j => #(j.addNat 2)) ▹ FFL.FirstOrder.Arithmetic.code c) 🡒 “#1 = #0”) :=
  fun _ => rfl

theorem pa_codeUniqSent_def : ∀ {k : ℕ} (c : Nat.ArithPart₁.Code k), CU.codeUniqSent c = ∀¹* CU.codeUniqMat c :=
  fun _ => rfl

theorem pa_codeUniqSent_provable : ∀ {k : ℕ} (c : Nat.ArithPart₁.Code k), 𝗣𝗔⁻ ⊢ CU.codeUniqSent c :=
  fun c => CU.codeUniqSent_provable c

theorem pa_codeUniqSent_PA : ∀ {k : ℕ} (c : Nat.ArithPart₁.Code k), 𝗣𝗔 ⊢ CU.codeUniqSent c :=
  fun c => CU.codeUniqSent_PA c

theorem pa_uniq_c_diagTH : 𝗣𝗔 ⊢ CU.codeUniqSent Pin.c_diagTH :=
  CU.uniq_c_diagTH

theorem pa_uniq_c_acc : 𝗣𝗔 ⊢ CU.codeUniqSent Pin.c_acc :=
  CU.uniq_c_acc

theorem pa_uniq_c_poly : 𝗣𝗔 ⊢ CU.codeUniqSent Pin.c_poly :=
  CU.uniq_c_poly

theorem pa_hyp_mono : ∀ {T U : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {φ : Proposition ℒₒᵣ}, T ⊆ U → Hyp T H φ → Hyp U H φ :=
  fun h d => Hyp.mono h d

theorem pa_hyp_exsClosure_elim : ∀ {T : ArithmeticTheory} {X : Type} {n : ℕ} (φ : Semiformula ℒₒᵣ X n) (τ : X → SyntacticTerm ℒₒᵣ) (H : Finset (Proposition ℒₒᵣ)) (χ : Proposition ℒₒᵣ), Hyp T H (Rew.bind ![] τ ▹ (∃¹* φ : Semiformula ℒₒᵣ X 0)) → (∀ (j : ℕ) (w : Fin n → SyntacticTerm ℒₒᵣ), Hyp T (insert (Rew.bind w (fun x => CU.shN j (τ x)) ▹ φ) (H.image (Rewriting.shift)^[j])) ((Rewriting.shift)^[j] χ)) → Hyp T H χ :=
  fun φ τ H χ h k => CU.hyp_exsClosure_elim φ τ H χ h k

theorem pa_PA_succInd_syn : ∀ (φ : Semiformula ℒₒᵣ ℕ 1) {H : Finset (Proposition ℒₒᵣ)}, Hyp 𝗣𝗔 H (succInd φ) :=
  fun φ => CU.PA_succInd_syn φ

theorem pa_PA_ind_syn : ∀ (φ : Semiformula ℒₒᵣ ℕ 1) {H : Finset (Proposition ℒₒᵣ)}, Hyp 𝗣𝗔 H (φ/[‘0’]) → Hyp 𝗣𝗔 H (∀¹ (φ 🡒 φ/[‘(#0 + 1)’])) → Hyp 𝗣𝗔 H (∀¹ φ) :=
  CU.PA_ind_syn

theorem pa_PA_succ_le_syn : ∀ {H : Finset (Proposition ℒₒᵣ)} {t u : SyntacticTerm ℒₒᵣ}, Hyp PAm H “!!t < !!u” → Hyp PAm H (“!!t + 1 = !!u” ⋎ “!!t + 1 < !!u”) :=
  fun l => CU.PA_succ_le_syn l

theorem pa_divφ_def : CU.divφ = ∃¹ ∃¹ (“#2 = #1 * &0 + #0” ⋏ “#0 < &0”) :=
  rfl

theorem pa_PA_div_syn : Hyp 𝗣𝗔 {“0 < &0”} (∀¹ CU.divφ) :=
  CU.PA_div_syn

theorem pa_divSent_def : CU.divSent = “∀ d, 0 < d → ∀ a, ∃ q, ∃ r, a = q * d + r ∧ r < d” :=
  rfl

theorem pa_PA_divSent : 𝗣𝗔 ⊢ CU.divSent :=
  CU.PA_divSent

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem pa_PA_mul_lt_mul_syn {H : Finset (Proposition ℒₒᵣ)} {t u v : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!t < !!u”) (p : Hyp PAm H “0 < !!v”) : Hyp PAm H “!!t * !!v < !!u * !!v” :=
  CU.PA_mul_lt_mul_syn l p

theorem pa_PA_add_cancel_syn {H : Finset (Proposition ℒₒᵣ)} {t u v : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!t + !!v = !!u + !!v”) : Hyp PAm H “!!t = !!u” :=
  CU.PA_add_cancel_syn e

theorem pa_PA_add_cancel_left_syn {H : Finset (Proposition ℒₒᵣ)} {t u v : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!v + !!t = !!v + !!u”) : Hyp PAm H “!!t = !!u” :=
  CU.PA_add_cancel_left_syn e

theorem pa_PA_lt_add_pos_syn {H : Finset (Proposition ℒₒᵣ)} {t r : SyntacticTerm ℒₒᵣ} (p : Hyp PAm H “0 < !!r”) : Hyp PAm H “!!t < !!t + !!r” :=
  CU.PA_lt_add_pos_syn p

theorem pa_PA_le_add_syn {H : Finset (Proposition ℒₒᵣ)} (t r : SyntacticTerm ℒₒᵣ) : Hyp PAm H (CU.le t ‘!!t + !!r’) :=
  CU.PA_le_add_syn t r

theorem pa_PA_lt_of_lt_of_le_syn {H : Finset (Proposition ℒₒᵣ)} {a b c : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!a < !!b”) (h : Hyp PAm H (CU.le b c)) : Hyp PAm H “!!a < !!c” :=
  CU.PA_lt_of_lt_of_le_syn l h

theorem pa_PA_le_trans_syn {H : Finset (Proposition ℒₒᵣ)} {a b c : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (CU.le a b)) (h2 : Hyp PAm H (CU.le b c)) : Hyp PAm H (CU.le a c) :=
  CU.PA_le_trans_syn h1 h2

theorem pa_PA_mul_le_mul_syn {H : Finset (Proposition ℒₒᵣ)} {t u : SyntacticTerm ℒₒᵣ} (d : SyntacticTerm ℒₒᵣ) (h : Hyp PAm H (CU.le t u)) : Hyp PAm H (CU.le ‘!!t * !!d’ ‘!!u * !!d’) :=
  CU.PA_mul_le_mul_syn d h

theorem pa_PA_succ_mul_syn {H : Finset (Proposition ℒₒᵣ)} (q d : SyntacticTerm ℒₒᵣ) : Hyp PAm H “(!!q + 1) * !!d = !!q * !!d + !!d” :=
  CU.PA_succ_mul_syn q d

theorem pa_PA_lt_succ_le_syn {H : Finset (Proposition ℒₒᵣ)} {x n : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!x < !!n + 1”) : Hyp PAm H (CU.le x n) :=
  CU.PA_lt_succ_le_syn l

theorem pa_PA_divmod_lt_absurd {H : Finset (Proposition ℒₒᵣ)} {q1 q2 r1 r2 d : SyntacticTerm ℒₒᵣ} (lq : Hyp PAm H “!!q1 < !!q2”)
    (lr : Hyp PAm H “!!r1 < !!d”) (e : Hyp PAm H “!!q1 * !!d + !!r1 = !!q2 * !!d + !!r2”)
    {χ : Proposition ℒₒᵣ} : Hyp PAm H χ :=
  CU.PA_divmod_lt_absurd lq lr e

theorem pa_PA_divmod_unique_syn {H : Finset (Proposition ℒₒᵣ)} {q1 q2 r1 r2 d : SyntacticTerm ℒₒᵣ}
    (lr1 : Hyp PAm H “!!r1 < !!d”) (lr2 : Hyp PAm H “!!r2 < !!d”)
    (e : Hyp PAm H “!!q1 * !!d + !!r1 = !!q2 * !!d + !!r2”) : Hyp PAm H (“!!q1 = !!q2” ⋏ “!!r1 = !!r2”) :=
  CU.PA_divmod_unique_syn lr1 lr2 e

theorem pa_PA_dvd_intro {H : Finset (Proposition ℒₒᵣ)} {d a : SyntacticTerm ℒₒᵣ} (q : SyntacticTerm ℒₒᵣ) (e : Hyp PAm H “!!a = !!q * !!d”) : Hyp PAm H (CU.dvdF d a) :=
  CU.PA_dvd_intro q e

theorem pa_PA_dvd_elim {H : Finset (Proposition ℒₒᵣ)} {d a : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (h : Hyp PAm H (CU.dvdF d a))
    (k : Hyp PAm (insert “!!(Rew.shift a) = &0 * !!(Rew.shift d)” (H.image Rewriting.shift))
          “!!(Rew.shift a) = &0 * !!(Rew.shift d)” →
        (∀ {ψ}, Hyp PAm H ψ → Hyp PAm (insert “!!(Rew.shift a) = &0 * !!(Rew.shift d)” (H.image Rewriting.shift))
          (Rewriting.shift ψ)) →
        Hyp PAm (insert “!!(Rew.shift a) = &0 * !!(Rew.shift d)” (H.image Rewriting.shift)) (Rewriting.shift χ)) : Hyp PAm H χ :=
  CU.PA_dvd_elim h k

theorem pa_PA_dvd_refl_syn {H : Finset (Proposition ℒₒᵣ)} (d : SyntacticTerm ℒₒᵣ) : Hyp PAm H (CU.dvdF d d) :=
  CU.PA_dvd_refl_syn d

theorem pa_PA_dvd_mul_left_syn {H : Finset (Proposition ℒₒᵣ)} {d a : SyntacticTerm ℒₒᵣ} (c : SyntacticTerm ℒₒᵣ) (h : Hyp PAm H (CU.dvdF d a)) : Hyp PAm H (CU.dvdF d ‘!!c * !!a’) :=
  CU.PA_dvd_mul_left_syn c h

theorem pa_PA_dvd_trans_syn {H : Finset (Proposition ℒₒᵣ)} {d e f : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (CU.dvdF d e)) (h2 : Hyp PAm H (CU.dvdF e f)) : Hyp PAm H (CU.dvdF d f) :=
  CU.PA_dvd_trans_syn h1 h2

theorem pa_PA_dvd_cancel_core {H : Finset (Proposition ℒₒᵣ)} {a b d q1 q2 : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!a = !!q1 * !!d”)
    (e2 : Hyp PAm H “!!a + !!b = !!q2 * !!d”) : Hyp PAm H (CU.dvdF d b) :=
  CU.PA_dvd_cancel_core e1 e2

theorem pa_PA_dvd_cancel_syn {H : Finset (Proposition ℒₒᵣ)} {d a b : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (CU.dvdF d a)) (h2 : Hyp PAm H (CU.dvdF d ‘!!a + !!b’)) : Hyp PAm H (CU.dvdF d b) :=
  CU.PA_dvd_cancel_syn h1 h2

theorem pa_PA_dvd_congr_syn {H : Finset (Proposition ℒₒᵣ)} {d a a' : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!a = !!a'”) (h : Hyp PAm H (CU.dvdF d a)) : Hyp PAm H (CU.dvdF d a') :=
  CU.PA_dvd_congr_syn e h

theorem pa_PA_eq_one_of_mul_syn {H : Finset (Proposition ℒₒᵣ)} {q d : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “1 = !!q * !!d”) : Hyp PAm H “!!d = 1” :=
  CU.PA_eq_one_of_mul_syn e

theorem pa_PA_dvd_one_syn {H : Finset (Proposition ℒₒᵣ)} {d : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.dvdF d ‘1’)) : Hyp PAm H “!!d = 1” :=
  CU.PA_dvd_one_syn h

theorem pa_PA_moduli_ident_syn {H : Finset (Proposition ℒₒᵣ)} (P k m : SyntacticTerm ℒₒᵣ) : Hyp PAm H “(!!P + !!k) * (!!P * !!m + 1) = !!P * ((!!P + !!k) * !!m + 1) + !!k” :=
  CU.PA_moduli_ident_syn P k m

theorem pa_PA_moduli_coprime_syn {H : Finset (Proposition ℒₒᵣ)} {x m P k : SyntacticTerm ℒₒᵣ} (hk : Hyp PAm H (CU.dvdF k m))
    (hA : Hyp PAm H (CU.dvdF x ‘!!P * !!m + 1’)) (hB : Hyp PAm H (CU.dvdF x ‘(!!P + !!k) * !!m + 1’)) : Hyp PAm H “!!x = 1” :=
  CU.PA_moduli_coprime_syn hk hA hB

theorem pa_PA_cm_step_core {H : Finset (Proposition ℒₒᵣ)} {n m k : SyntacticTerm ℒₒᵣ}
    (ih : Hyp PAm H (∀¹ (“#0 < !!(Rew.bShift n) + 1” 🡒 (“#0 = 0” ⋎ CU.dvdS #0 (Rew.bShift m)))))
    (hk : Hyp PAm H “!!k < (!!n + 1) + 1”) : Hyp PAm H (“!!k = 0” ⋎ CU.dvdF k ‘(!!n + 1) * !!m’) :=
  CU.PA_cm_step_core ih hk

theorem pa_PA_common_multiple_syn {H : Finset (Proposition ℒₒᵣ)} : Hyp 𝗣𝗔 H (∀¹ CU.cmφ) :=
  CU.PA_common_multiple_syn 

theorem pa_lnp_step_core (φ : Semiformula ℒₒᵣ ℕ 1) {Γ : Finset (Proposition ℒₒᵣ)} {x n : SyntacticTerm ℒₒᵣ}
    (hN : Hyp 𝗣𝗔 Γ (∀¹ (∼φ ⋎ (∃¹ ∼(“#0 < #1” 🡒 ∼CU.atX φ)))))
    (hIH : Hyp 𝗣𝗔 Γ (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∼φ)))
    (hx : Hyp 𝗣𝗔 Γ “!!x < !!n + 1”) : Hyp 𝗣𝗔 Γ (∼φ/[x]) :=
  CU.lnp_step_core φ hN hIH hx

theorem pa_PA_LNP_syn (φ : Semiformula ℒₒᵣ ℕ 1) {H : Finset (Proposition ℒₒᵣ)} (t : SyntacticTerm ℒₒᵣ)
    (h : Hyp 𝗣𝗔 H (φ/[t])) : Hyp 𝗣𝗔 H (CU.leastSent φ) :=
  CU.PA_LNP_syn φ t h

theorem pa_le_def : ∀ (t u : SyntacticTerm ℒₒᵣ), CU.le t u = (“!!t = !!u” ⋎ “!!t < !!u”) := by
  intros; rfl

theorem pa_dvdS_def : ∀ {n : ℕ} (d a : Semiterm ℒₒᵣ ℕ n), CU.dvdS d a = ∃¹ “!!(Rew.bShift a) = #0 * !!(Rew.bShift d)” := by
  intros; rfl

theorem pa_dvdF_def : ∀ (d a : SyntacticTerm ℒₒᵣ), CU.dvdF d a = CU.dvdS d a := by
  intros; rfl

theorem pa_atX_def : ∀ (φ : Semiformula ℒₒᵣ ℕ 1), CU.atX φ = Rew.subst ![#0] ▹ φ := by
  intros; rfl

theorem pa_belowNot_def : ∀ (φ : Semiformula ℒₒᵣ ℕ 1), CU.belowNot φ = ∀¹ (“#0 < #1” 🡒 ∼CU.atX φ) := by
  intros; rfl

theorem pa_leastSent_def : ∀ (φ : Semiformula ℒₒᵣ ℕ 1), CU.leastSent φ = ∃¹ (φ ⋏ CU.belowNot φ) := by
  intros; rfl

theorem pa_cmφ_def : CU.cmφ = ∃¹ (“0 < #0” ⋏ (∀¹ (“#0 < #2 + 1” 🡒 (“#0 = 0” ⋎ CU.dvdS (#0) (#1))))) := rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem pa_PA_div_ex {G : Finset (Proposition ℒₒᵣ)} {d : SyntacticTerm ℒₒᵣ} (hd : Hyp 𝗣𝗔 G “0 < !!d”) (s : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 G (∃¹ ∃¹ (“!!(Rew.bShift (Rew.bShift s)) = #1 * !!(Rew.bShift (Rew.bShift d)) + #0” ⋏
      “#0 < !!(Rew.bShift (Rew.bShift d))”)) :=
  CU.PA_div_ex hd s

theorem pa_PA_ident_qdrc (q d r c : SyntacticTerm ℒₒᵣ) {H : Finset (Proposition ℒₒᵣ)} : Hyp PAm H “(!!q * !!d + !!r) * !!c = !!q * (!!d * !!c) + !!r * !!c” :=
  CU.PA_ident_qdrc q d r c

theorem pa_PA_min_div_core {G : Finset (Proposition ℒₒᵣ)} {A c d s q r : SyntacticTerm ℒₒᵣ}
    (e : Hyp 𝗣𝗔 G “!!s = !!q * !!d + !!r”) (lr : Hyp 𝗣𝗔 G “!!r < !!d”)
    (hdA : Hyp 𝗣𝗔 G (CU.dvdF A ‘!!d * !!c’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ CU.dvdS (Rew.bShift A) ‘#0 * !!(Rew.bShift c)’))))
    (hsA : Hyp 𝗣𝗔 G (CU.dvdF A ‘!!s * !!c’)) : Hyp 𝗣𝗔 G (CU.dvdF d s) :=
  CU.PA_min_div_core e lr hdA hmin hsA

theorem pa_PA_min_div {G : Finset (Proposition ℒₒᵣ)} {A c d s : SyntacticTerm ℒₒᵣ} (hd : Hyp 𝗣𝗔 G “0 < !!d”)
    (hdA : Hyp 𝗣𝗔 G (CU.dvdF A ‘!!d * !!c’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ CU.dvdS (Rew.bShift A) ‘#0 * !!(Rew.bShift c)’))))
    (hsA : Hyp 𝗣𝗔 G (CU.dvdF A ‘!!s * !!c’)) : Hyp 𝗣𝗔 G (CU.dvdF d s) :=
  CU.PA_min_div hd hdA hmin hsA

theorem pa_PA_copr_elim {G : Finset (Proposition ℒₒᵣ)} {A B x : SyntacticTerm ℒₒᵣ} (h : Hyp 𝗣𝗔 G (CU.coprF A B)) (hA : Hyp 𝗣𝗔 G (CU.dvdF x A))
    (hB : Hyp 𝗣𝗔 G (CU.dvdF x B)) : Hyp 𝗣𝗔 G “!!x = 1” :=
  CU.PA_copr_elim h hA hB

theorem pa_PA_euclid_syn {G : Finset (Proposition ℒₒᵣ)} {A B c : SyntacticTerm ℒₒᵣ} (hB : Hyp 𝗣𝗔 G “0 < !!B”)
    (hcop : Hyp 𝗣𝗔 G (CU.coprF A B)) (hdiv : Hyp 𝗣𝗔 G (CU.dvdF A ‘!!B * !!c’)) : Hyp 𝗣𝗔 G (CU.dvdF A c) :=
  CU.PA_euclid_syn hB hcop hdiv

theorem pa_PA_copr_of_dvd {G : Finset (Proposition ℒₒᵣ)} {A B x : SyntacticTerm ℒₒᵣ} (hAB : Hyp 𝗣𝗔 G (CU.coprF A B)) (hx : Hyp 𝗣𝗔 G (CU.dvdF x A)) : Hyp 𝗣𝗔 G (CU.coprF x B) :=
  CU.PA_copr_of_dvd hAB hx

theorem pa_PA_pos_of_dvd_syn {x A : SyntacticTerm ℒₒᵣ} {H : Finset (Proposition ℒₒᵣ)} (hA : Hyp PAm H “0 < !!A”)
    (hx : Hyp PAm H (CU.dvdF x A)) : Hyp PAm H “0 < !!x” :=
  CU.PA_pos_of_dvd_syn hA hx

theorem pa_PA_copr_mul_syn {G : Finset (Proposition ℒₒᵣ)} {A B C : SyntacticTerm ℒₒᵣ} (hA : Hyp 𝗣𝗔 G “0 < !!A”) (hB : Hyp 𝗣𝗔 G “0 < !!B”)
    (hAB : Hyp 𝗣𝗔 G (CU.coprF A B)) (hAC : Hyp 𝗣𝗔 G (CU.coprF A C)) : Hyp 𝗣𝗔 G (CU.coprF A ‘!!B * !!C’) :=
  CU.PA_copr_mul_syn hA hB hAB hAC

theorem pa_PA_moduli_copr_syn {G : Finset (Proposition ℒₒᵣ)} {m P k : SyntacticTerm ℒₒᵣ} (hk : Hyp 𝗣𝗔 G (CU.dvdF k m)) : Hyp 𝗣𝗔 G (CU.coprF ‘!!P * !!m + 1’ ‘(!!P + !!k) * !!m + 1’) :=
  CU.PA_moduli_copr_syn hk

theorem pa_PA_add_shuffle_syn {H : Finset (Proposition ℒₒᵣ)} (a b c d : SyntacticTerm ℒₒᵣ) : Hyp PAm H “(!!a + !!b) + (!!c + !!d) = (!!a + !!c) + (!!b + !!d)” :=
  CU.PA_add_shuffle_syn a b c d

theorem pa_PA_mul_succ_syn {H : Finset (Proposition ℒₒᵣ)} (K w : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!K * (!!w + 1) = !!K * !!w + !!K” :=
  CU.PA_mul_succ_syn K w

theorem pa_PA_bez_identB {H : Finset (Proposition ℒₒᵣ)} {w q u M d r B : SyntacticTerm ℒₒᵣ} (eB : Hyp PAm H “!!w + 1 = !!B”)
    (eqB : Hyp PAm H “!!B = !!q * !!d + !!r”) : Hyp PAm H “!!q * (!!u * !!M + !!d) + ((!!w * (!!q * !!u)) * !!M + !!r) = (!!q * (!!u * !!M) + 1) * !!B” :=
  CU.PA_bez_identB eB eqB

theorem pa_PA_bez_identM {H : Finset (Proposition ℒₒᵣ)} {w q u M d r B : SyntacticTerm ℒₒᵣ} (eB : Hyp PAm H “!!w + 1 = !!B”)
    (eqM : Hyp PAm H “!!M = !!q * !!d + !!r”) : Hyp PAm H “!!q * (!!u * !!M + !!d) + ((!!w * (!!q * !!u + 1)) * !!M + !!r) = ((!!q * !!u + 1) * !!M) * !!B” :=
  CU.PA_bez_identM eB eqM

theorem pa_PA_crt_ident {H : Finset (Proposition ℒₒᵣ)} {a c u v M B m' : SyntacticTerm ℒₒᵣ} (eM : Hyp PAm H “!!m' + 1 = !!M”)
    (ev : Hyp PAm H “!!u * !!M + 1 = !!v * !!B”) : Hyp PAm H “(!!v * (!!c + !!a * !!m')) * !!B + !!a = (!!a + !!u * (!!c + !!a * !!m')) * !!M + !!c” :=
  CU.PA_crt_ident eM ev

theorem pa_PA_pred_ex_syn {H : Finset (Proposition ℒₒᵣ)} {B : SyntacticTerm ℒₒᵣ} (hB : Hyp PAm H “0 < !!B”) : Hyp PAm H (∃¹ “#0 + 1 = !!(Rew.bShift B)”) :=
  CU.PA_pred_ex_syn hB

theorem pa_PA_bez_core {G : Finset (Proposition ℒₒᵣ)} {B M d u s q r u' K : SyntacticTerm ℒₒᵣ}
    (e : Hyp 𝗣𝗔 G “!!s = !!q * !!d + !!r”) (lr : Hyp 𝗣𝗔 G “!!r < !!d”)
    (hdu : Hyp 𝗣𝗔 G (CU.dvdF B ‘!!u * !!M + !!d’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ CU.bezBody B M))))
    (hid : Hyp 𝗣𝗔 G “!!q * (!!u * !!M + !!d) + (!!u' * !!M + !!r) = !!K * !!B”) : Hyp 𝗣𝗔 G (CU.dvdF d s) :=
  CU.PA_bez_core e lr hdu hmin hid

theorem pa_PA_bez_divB {G : Finset (Proposition ℒₒᵣ)} {B M d u w : SyntacticTerm ℒₒᵣ} (hd : Hyp 𝗣𝗔 G “0 < !!d”) (eB : Hyp 𝗣𝗔 G “!!w + 1 = !!B”)
    (hdu : Hyp 𝗣𝗔 G (CU.dvdF B ‘!!u * !!M + !!d’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ CU.bezBody B M)))) : Hyp 𝗣𝗔 G (CU.dvdF d B) :=
  CU.PA_bez_divB hd eB hdu hmin

theorem pa_PA_bez_divM {G : Finset (Proposition ℒₒᵣ)} {B M d u w : SyntacticTerm ℒₒᵣ} (hd : Hyp 𝗣𝗔 G “0 < !!d”) (eB : Hyp 𝗣𝗔 G “!!w + 1 = !!B”)
    (hdu : Hyp 𝗣𝗔 G (CU.dvdF B ‘!!u * !!M + !!d’))
    (hmin : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift d)” 🡒 ∼(“0 < #0” ⋏ CU.bezBody B M)))) : Hyp 𝗣𝗔 G (CU.dvdF d M) :=
  CU.PA_bez_divM hd eB hdu hmin

theorem pa_PA_bezout_syn {G : Finset (Proposition ℒₒᵣ)} {B M : SyntacticTerm ℒₒᵣ} (hB : Hyp 𝗣𝗔 G “0 < !!B”) (hM : Hyp 𝗣𝗔 G “0 < !!M”)
    (hcop : Hyp 𝗣𝗔 G (CU.coprF B M)) : Hyp 𝗣𝗔 G (∃¹ CU.dvdS (Rew.bShift B) ‘#0 * !!(Rew.bShift M) + 1’) :=
  CU.PA_bezout_syn hB hM hcop

theorem pa_PA_modeq_intro {G : Finset (Proposition ℒₒᵣ)} {x B a : SyntacticTerm ℒₒᵣ} (k : SyntacticTerm ℒₒᵣ) (e : Hyp 𝗣𝗔 G “!!x = !!k * !!B + !!a”) : Hyp 𝗣𝗔 G (CU.modeqS x B a) :=
  CU.PA_modeq_intro k e

theorem pa_PA_crt_step_syn {G : Finset (Proposition ℒₒᵣ)} {B M : SyntacticTerm ℒₒᵣ} (a c : SyntacticTerm ℒₒᵣ) (hB : Hyp 𝗣𝗔 G “0 < !!B”)
    (hM : Hyp 𝗣𝗔 G “0 < !!M”) (hcop : Hyp 𝗣𝗔 G (CU.coprF B M)) : Hyp 𝗣𝗔 G (CU.crtF B a M c) :=
  CU.PA_crt_step_syn a c hB hM hcop

theorem pa_PA_modeq_dvd_eq {H : Finset (Proposition ℒₒᵣ)} {x k P z j D : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!x = !!k * !!P + !!z”)
    (e2 : Hyp PAm H “!!P = !!j * !!D”) : Hyp PAm H “!!x = (!!k * !!j) * !!D + !!z” :=
  CU.PA_modeq_dvd_eq e1 e2

theorem pa_PA_modeq_trans_eq {H : Finset (Proposition ℒₒᵣ)} {x k D z j y : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!x = !!k * !!D + !!z”)
    (e2 : Hyp PAm H “!!z = !!j * !!D + !!y”) : Hyp PAm H “!!x = (!!k + !!j) * !!D + !!y” :=
  CU.PA_modeq_trans_eq e1 e2

theorem pa_coprS_def : ∀ {n : ℕ} (A B : Semiterm ℒₒᵣ ℕ n), CU.coprS A B = ∀¹ (CU.dvdS (#0) (Rew.bShift A) 🡒 (CU.dvdS (#0) (Rew.bShift B) 🡒 “#0 = 1”)) := by
  intros; rfl

theorem pa_coprF_def : ∀ (A B : SyntacticTerm ℒₒᵣ), CU.coprF A B = CU.coprS A B := by
  intros; rfl

theorem pa_modeqS_def : ∀ {n : ℕ} (x B a : Semiterm ℒₒᵣ ℕ n), CU.modeqS x B a = ∃¹ “!!(Rew.bShift x) = #0 * !!(Rew.bShift B) + !!(Rew.bShift a)” := by
  intros; rfl

theorem pa_crtF_def : ∀ (B a M c : SyntacticTerm ℒₒᵣ), CU.crtF B a M c = ∃¹ (CU.modeqS (#0) (Rew.bShift B) (Rew.bShift a) ⋏ CU.modeqS (#0) (Rew.bShift M) (Rew.bShift c)) := by
  intros; rfl

theorem pa_bezBody_def : ∀ (B M : SyntacticTerm ℒₒᵣ), CU.bezBody B M = ∃¹ CU.dvdS (Rew.bShift (Rew.bShift B)) ‘#0 * !!(Rew.bShift (Rew.bShift M)) + #1’ := by
  intros; rfl

theorem pa_remS_def : ∀ {n : ℕ} (z B y : Semiterm ℒₒᵣ ℕ n), CU.remS z B y = ∃¹ (“!!(Rew.bShift z) = #0 * !!(Rew.bShift B) + !!(Rew.bShift y)” ⋏ “!!(Rew.bShift y) < !!(Rew.bShift B)”) := by
  intros; rfl

theorem pa_βmod_def : ∀ {n : ℕ} (m i : Semiterm ℒₒᵣ ℕ n), CU.βmod m i = ‘(!!i + 1) * !!m + 1’ := by
  intros; rfl

theorem pa_seqCodeF_def : ∀ (θ : Semiformula ℒₒᵣ ℕ 2) (N m z : SyntacticTerm ℒₒᵣ), CU.seqCodeF θ N m z = ∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ ((Rew.subst ![#1, #0] ▹ θ) ⋏ CU.remS (Rew.bShift (Rew.bShift z)) (CU.βmod (Rew.bShift (Rew.bShift m)) #1) #0)) := by
  intros; rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem pa_liftT1 {T : ArithmeticTheory} (hT : PAm ⊆ T) {H : Finset (Proposition ℒₒᵣ)} {a b : Proposition ℒₒᵣ}
    (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp PAm G a → Hyp PAm G b) (h : Hyp T H a) : Hyp T H b :=
  CU.liftT1 hT f h

theorem pa_liftT2 {T : ArithmeticTheory} (hT : PAm ⊆ T) {H : Finset (Proposition ℒₒᵣ)} {a b c : Proposition ℒₒᵣ}
    (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp PAm G a → Hyp PAm G b → Hyp PAm G c)
    (ha : Hyp T H a) (hb : Hyp T H b) : Hyp T H c :=
  CU.liftT2 hT f ha hb

theorem pa_term_leib {T : ArithmeticTheory} (hT : PAm ⊆ T) {m : ℕ} (s : Semiterm ℒₒᵣ ℕ m) {H : Finset (Proposition ℒₒᵣ)}
    (w1 w2 : Fin m → SyntacticTerm ℒₒᵣ) (τ : ℕ → SyntacticTerm ℒₒᵣ)
    (he : ∀ i, Hyp T H “!!(w1 i) = !!(w2 i)”) : Hyp T H “!!(Rew.bind w1 τ s) = !!(Rew.bind w2 τ s)” :=
  CU.term_leib hT s w1 w2 τ he

theorem pa_bind_rel2 {n : ℕ} (r : Language.ORing.Rel 2) (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : ℕ → SyntacticTerm ℒₒᵣ)
    (v : Fin 2 → Semiterm ℒₒᵣ ℕ n) : (Rew.bind w τ ▹ (Semiformula.rel r v) : Proposition ℒₒᵣ) = Semiformula.rel r ![Rew.bind w τ (v 0), Rew.bind w τ (v 1)] :=
  CU.bind_rel2 r w τ v

theorem pa_bind_nrel2 {n : ℕ} (r : Language.ORing.Rel 2) (w : Fin n → SyntacticTerm ℒₒᵣ) (τ : ℕ → SyntacticTerm ℒₒᵣ)
    (v : Fin 2 → Semiterm ℒₒᵣ ℕ n) : (Rew.bind w τ ▹ (Semiformula.nrel r v) : Proposition ℒₒᵣ) = Semiformula.nrel r ![Rew.bind w τ (v 0), Rew.bind w τ (v 1)] :=
  CU.bind_nrel2 r w τ v

theorem pa_hyp_leib {T : ArithmeticTheory} (hT : PAm ⊆ T) {m : ℕ} (φ : Semiformula ℒₒᵣ ℕ m) : ∀ {H : Finset (Proposition ℒₒᵣ)}
    (w1 w2 : Fin m → SyntacticTerm ℒₒᵣ) (τ : ℕ → SyntacticTerm ℒₒᵣ), (∀ i, Hyp T H “!!(w1 i) = !!(w2 i)”) →
    Hyp T H (Rew.bind w1 τ ▹ φ) → Hyp T H (Rew.bind w2 τ ▹ φ) :=
  CU.hyp_leib hT φ

theorem pa_hyp_leib_subst {T : ArithmeticTheory} (hT : PAm ⊆ T) {m : ℕ} (θ : Semiformula ℒₒᵣ ℕ m) {H : Finset (Proposition ℒₒᵣ)}
    (w1 w2 : Fin m → SyntacticTerm ℒₒᵣ) (he : ∀ i, Hyp T H “!!(w1 i) = !!(w2 i)”)
    (h : Hyp T H (Rew.subst w1 ▹ θ)) : Hyp T H (Rew.subst w2 ▹ θ) :=
  CU.hyp_leib_subst hT θ w1 w2 he h

theorem pa_hyp_leib2 {T : ArithmeticTheory} (hT : PAm ⊆ T) (θ : Semiformula ℒₒᵣ ℕ 2) {H : Finset (Proposition ℒₒᵣ)} {i i' : SyntacticTerm ℒₒᵣ}
    (y : SyntacticTerm ℒₒᵣ) (e : Hyp T H “!!i = !!i'”) (h : Hyp T H (Rew.subst ![i, y] ▹ θ)) : Hyp T H (Rew.subst ![i', y] ▹ θ) :=
  CU.hyp_leib2 hT θ y e h

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

theorem pa_PA_copr_symm {G : Finset (Proposition ℒₒᵣ)} {A B : SyntacticTerm ℒₒᵣ} (h : Hyp 𝗣𝗔 G (CU.coprF A B)) : Hyp 𝗣𝗔 G (CU.coprF B A) :=
  CU.PA_copr_symm h

theorem pa_PA_lt_βmod_syn {y m : SyntacticTerm ℒₒᵣ} (i : SyntacticTerm ℒₒᵣ) {H : Finset (Proposition ℒₒᵣ)}
    (h : Hyp PAm H (CU.le y m)) : Hyp PAm H “!!y < (!!i + 1) * !!m + 1” :=
  CU.PA_lt_βmod_syn i h

theorem pa_Hyp_exK {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {φ : Semiproposition ℒₒᵣ 1}
    {χ : Proposition ℒₒᵣ} (h : Hyp T H (∃¹ φ))
    (k : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) →
      Hyp T H' (Rewriting.free φ) → Hyp T H' (Rewriting.shift χ)) : Hyp T H χ :=
  CU.Hyp.exK h k

theorem pa_PA_rem_intro {H : Finset (Proposition ℒₒᵣ)} {z B y : SyntacticTerm ℒₒᵣ} (q : SyntacticTerm ℒₒᵣ) (e : Hyp PAm H “!!z = !!q * !!B + !!y”)
    (l : Hyp PAm H “!!y < !!B”) : Hyp PAm H (CU.remS z B y) :=
  CU.PA_rem_intro q e l

theorem pa_PA_rem_transfer {H : Finset (Proposition ℒₒᵣ)} {x k P z D y : SyntacticTerm ℒₒᵣ} (e1 : Hyp PAm H “!!x = !!k * !!P + !!z”)
    (hD : Hyp PAm H (CU.dvdF D P)) (hz : Hyp PAm H (CU.remS z D y)) : Hyp PAm H (CU.remS x D y) :=
  CU.PA_rem_transfer e1 hD hz

theorem pa_PA_rem_of_modeq {H : Finset (Proposition ℒₒᵣ)} {x k M c : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!x = !!k * !!M + !!c”)
    (l : Hyp PAm H “!!c < !!M”) : Hyp PAm H (CU.remS x M c) :=
  CU.PA_rem_of_modeq e l

theorem pa_PA_copr_congr_right {G : Finset (Proposition ℒₒᵣ)} {A B B' : SyntacticTerm ℒₒᵣ} (e : Hyp 𝗣𝗔 G “!!B = !!B'”) (h : Hyp 𝗣𝗔 G (CU.coprF A B)) : Hyp 𝗣𝗔 G (CU.coprF A B') :=
  CU.PA_copr_congr_right e h

theorem pa_PA_copr_new {G : Finset (Proposition ℒₒᵣ)} {m n e j : SyntacticTerm ℒₒᵣ} (hj : Hyp 𝗣𝗔 G “!!j = !!n + !!e”) (he : Hyp 𝗣𝗔 G (CU.dvdF e m)) : Hyp 𝗣𝗔 G (CU.coprF (CU.βmod m n) (CU.βmod m j)) :=
  CU.PA_copr_new hj he

theorem pa_leS_zero {G : Finset (Proposition ℒₒᵣ)} (t u : SyntacticTerm ℒₒᵣ) : CU.leS t u = CU.le t u :=
  CU.leS_zero t u

theorem pa_PA_βmod_congr (m : SyntacticTerm ℒₒᵣ) {i i' : SyntacticTerm ℒₒᵣ} {H : Finset (Proposition ℒₒᵣ)}
    (e : Hyp PAm H “!!i = !!i'”) : Hyp PAm H “!!(CU.βmod m i) = !!(CU.βmod m i')” :=
  CU.PA_βmod_congr m e

theorem pa_PA_step_dvd {G : Finset (Proposition ℒₒᵣ)} {m n P : SyntacticTerm ℒₒᵣ}
    (h : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 CU.dvdS (CU.βmod (Rew.bShift m) #0) (Rew.bShift P)))) : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift ‘!!n + 1’)” 🡒 CU.dvdS (CU.βmod (Rew.bShift m) #0) (Rew.bShift ‘!!P * !!(CU.βmod m n)’))) :=
  CU.PA_step_dvd h

theorem pa_up3 {H : Finset (Proposition ℒₒᵣ)} {a b c d : Proposition ℒₒᵣ}
    (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp PAm G a → Hyp PAm G b → Hyp PAm G c → Hyp PAm G d)
    (ha : Hyp 𝗣𝗔 H a) (hb : Hyp 𝗣𝗔 H b) (hc : Hyp 𝗣𝗔 H c) : Hyp 𝗣𝗔 H d :=
  CU.up3 f ha hb hc

theorem pa_Hyp_wkAs' {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {p q φ : Proposition ℒₒᵣ}
    (h : Hyp T H φ) (hq : Hyp T (insert p H) q) : Hyp T (insert p H) φ :=
  CU.Hyp.wkAs' h hq

theorem pa_PA_lt_of_le_of_lt_syn {H : Finset (Proposition ℒₒᵣ)} {a b c : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.le a b)) (l : Hyp PAm H “!!b < !!c”) : Hyp PAm H “!!a < !!c” :=
  CU.PA_lt_of_le_of_lt_syn h l

theorem pa_PA_lt_of_succ_le_syn {H : Finset (Proposition ℒₒᵣ)} {t u : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.le ‘!!t + 1’ u)) : Hyp PAm H “!!t < !!u” :=
  CU.PA_lt_of_succ_le_syn h

theorem pa_PA_pos_of_add_eq_lt_syn {H : Finset (Proposition ℒₒᵣ)} {n e j : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H “!!n + !!e = !!j”) (l : Hyp PAm H “!!n < !!j”) : Hyp PAm H “0 < !!e” :=
  CU.PA_pos_of_add_eq_lt_syn h l

theorem pa_PA_lt_succ_of_lt_syn {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!a < !!b”) : Hyp PAm H “!!a < !!b + 1” :=
  CU.PA_lt_succ_of_lt_syn l

theorem pa_PA_βmod_pos_syn {H : Finset (Proposition ℒₒᵣ)} (m i : SyntacticTerm ℒₒᵣ) : Hyp PAm H “0 < !!(CU.βmod m i)” :=
  CU.PA_βmod_pos_syn m i

theorem pa_PA_step_copr {H : Finset (Proposition ℒₒᵣ)} {N m n P : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ CU.dvdS #0 (Rew.bShift m)))))
    (hP : Hyp 𝗣𝗔 G “0 < !!P”)
    (hC : Hyp 𝗣𝗔 G (∀¹ (CU.leS (Rew.bShift n) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒
      CU.coprS (Rew.bShift P) (CU.βmod (Rew.bShift m) #0))))) : Hyp 𝗣𝗔 G (∀¹ (CU.leS (Rew.bShift ‘!!n + 1’) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒
      CU.coprS (Rew.bShift ‘!!P * !!(CU.βmod m n)’) (CU.βmod (Rew.bShift m) #0)))) :=
  CU.PA_step_copr hM hP hC

theorem pa_PA_step_rem {H : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {m n P z x k k2 yn : SyntacticTerm ℒₒᵣ}
    (hx1 : Hyp 𝗣𝗔 G “!!x = !!k * !!P + !!z”) (hx2 : Hyp 𝗣𝗔 G “!!x = !!k2 * !!(CU.βmod m n) + !!yn”)
    (hyl : Hyp 𝗣𝗔 G “!!yn < !!(CU.βmod m n)”) (hyθ : Hyp 𝗣𝗔 G (CU.θF θ n yn))
    (hD : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 CU.dvdS (CU.βmod (Rew.bShift m) #0) (Rew.bShift P))))
    (hR : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (CU.θF θ #1 #0 ⋏
      CU.remS (Rew.bShift (Rew.bShift z)) (CU.βmod (Rew.bShift (Rew.bShift m)) #1) #0)))) : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift ‘!!n + 1’)” 🡒 ∃¹ (CU.θF θ #1 #0 ⋏
      CU.remS (Rew.bShift (Rew.bShift x)) (CU.βmod (Rew.bShift (Rew.bShift m)) #1) #0))) :=
  CU.PA_step_rem θ hx1 hx2 hyl hyθ hD hR

theorem pa_PA_beta_step_core {H : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {N m n P z x k k2 yn : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ CU.dvdS #0 (Rew.bShift m)))))
    (hI : Hyp 𝗣𝗔 G (CU.ivS θ N m n P z))
    (e1 : Hyp 𝗣𝗔 G “!!x = !!k * !!P + !!z”) (e2 : Hyp 𝗣𝗔 G “!!x = !!k2 * !!(CU.βmod m n) + !!yn”)
    (hyl : Hyp 𝗣𝗔 G (CU.le yn m)) (hyθ : Hyp 𝗣𝗔 G (CU.θF θ n yn)) : Hyp 𝗣𝗔 G (CU.ivS θ N m ‘!!n + 1’ ‘!!P * !!(CU.βmod m n)’ x) :=
  CU.PA_beta_step_core θ hM hI e1 e2 hyl hyθ

theorem pa_PA_beta_step {H : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {N m n : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ CU.dvdS #0 (Rew.bShift m)))))
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (CU.θF θ #1 #0 ⋏ CU.leS #0 (Rew.bShift (Rew.bShift m))))))
    (hn : Hyp 𝗣𝗔 G “!!n < !!N”)
    (hI : Hyp 𝗣𝗔 G (∃¹ ∃¹ CU.ivS θ (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m)) (Rew.bShift (Rew.bShift n)) #1 #0)) : Hyp 𝗣𝗔 G (∃¹ ∃¹ CU.ivS θ (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m))
      (Rew.bShift (Rew.bShift ‘!!n + 1’)) #1 #0) :=
  CU.PA_beta_step θ hM hθ hn hI

theorem pa_PA_beta_base {H : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) (N m : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 G (CU.ivS θ N m ‘0’ ‘1’ ‘0’) :=
  CU.PA_beta_base θ N m

theorem pa_PA_beta_ind {G : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {N m : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ CU.dvdS #0 (Rew.bShift m)))))
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (CU.θF θ #1 #0 ⋏ CU.leS #0 (Rew.bShift (Rew.bShift m)))))) : Hyp 𝗣𝗔 G (∀¹ CU.indF θ N m) :=
  CU.PA_beta_ind θ hM hθ

theorem pa_seqS_eq_seqCodeF {G : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) (N m z : SyntacticTerm ℒₒᵣ) : CU.seqS θ N m z = CU.seqCodeF (Rewriting.emb θ) N m z :=
  CU.seqS_eq_seqCodeF θ N m z

theorem pa_PA_le_bound_syn {H : Finset (Proposition ℒₒᵣ)} {y b L : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.le y b)) (hL : Hyp PAm H “0 < !!L”) : Hyp PAm H (CU.le y ‘!!L * (!!b + 1)’) :=
  CU.PA_le_bound_syn h hL

theorem pa_PA_beta_code_exists {G : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {N b : SyntacticTerm ℒₒᵣ}
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (CU.θF θ #1 #0 ⋏ CU.leS #0 (Rew.bShift (Rew.bShift b)))))) : Hyp 𝗣𝗔 G (∃¹ ∃¹ CU.seqS θ (Rew.bShift (Rew.bShift N)) #1 #0) :=
  CU.PA_beta_code_exists θ hθ

theorem pa_θF_def : ∀ (θ : Semisentence ℒₒᵣ 2) {k : ℕ} (i y : Semiterm ℒₒᵣ ℕ k), CU.θF θ i y = Rew.subst ![i, y] ▹ (Rewriting.emb θ : Semiformula ℒₒᵣ ℕ 2) := by
  intros; rfl

theorem pa_leS_def : ∀ {k : ℕ} (t u : Semiterm ℒₒᵣ ℕ k), CU.leS t u = “!!t = !!u” ⋎ “!!t < !!u” := by
  intros; rfl

theorem pa_ivS_def : ∀ (θ : Semisentence ℒₒᵣ 2) {k : ℕ} (N m n P z : Semiterm ℒₒᵣ ℕ k), CU.ivS θ N m n P z = “0 < !!P” ⋏ ((∀¹ (“#0 < !!(Rew.bShift n)” 🡒 CU.dvdS (CU.βmod (Rew.bShift m) #0) (Rew.bShift P))) ⋏ ((∀¹ (CU.leS (Rew.bShift n) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒 CU.coprS (Rew.bShift P) (CU.βmod (Rew.bShift m) #0)))) ⋏ (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (CU.θF θ #1 #0 ⋏ CU.remS (Rew.bShift (Rew.bShift z)) (CU.βmod (Rew.bShift (Rew.bShift m)) #1) #0))))) := by
  intros; rfl

theorem pa_indF_def : ∀ (θ : Semisentence ℒₒᵣ 2) (N m : SyntacticTerm ℒₒᵣ), CU.indF θ N m = (CU.leS #0 (Rew.bShift N) 🡒 ∃¹ ∃¹ CU.ivS θ (Rew.bShift (Rew.bShift (Rew.bShift N))) (Rew.bShift (Rew.bShift (Rew.bShift m))) #2 #1 #0) := by
  intros; rfl

theorem pa_seqS_def : ∀ (θ : Semisentence ℒₒᵣ 2) {k : ℕ} (N m z : Semiterm ℒₒᵣ ℕ k), CU.seqS θ N m z = ∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (CU.θF θ #1 #0 ⋏ CU.remS (Rew.bShift (Rew.bShift z)) (CU.βmod (Rew.bShift (Rew.bShift m)) #1) #0)) := by
  intros; rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_PA_rem_unique {H : Finset (Proposition ℒₒᵣ)} {z B y1 y2 : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (CU.remS z B y1)) (h2 : Hyp PAm H (CU.remS z B y2)) : Hyp PAm H “!!y1 = !!y2” :=
  CU.PA_rem_unique h1 h2

theorem pa_PA_rem_congr {H : Finset (Proposition ℒₒᵣ)} {z B y y' : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!y = !!y'”) (h : Hyp PAm H (CU.remS z B y)) : Hyp PAm H (CU.remS z B y') :=
  CU.PA_rem_congr e h

theorem pa_PA_seqS_at {G : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {N m z i : SyntacticTerm ℒₒᵣ} (hs : Hyp 𝗣𝗔 G (CU.seqS θ N m z))
    (hi : Hyp 𝗣𝗔 G “!!i < !!N”) : Hyp 𝗣𝗔 G (∃¹ (CU.θF θ (Rew.bShift i) #0 ⋏ CU.remS (Rew.bShift z) (CU.βmod (Rew.bShift m) (Rew.bShift i)) #0)) :=
  CU.PA_seqS_at θ hs hi

theorem pa_PA_beta_decode {G : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {N m z i y : SyntacticTerm ℒₒᵣ} (hs : Hyp 𝗣𝗔 G (CU.seqS θ N m z))
    (hi : Hyp 𝗣𝗔 G “!!i < !!N”) (hr : Hyp 𝗣𝗔 G (CU.remS z (CU.βmod m i) y)) : Hyp 𝗣𝗔 G (CU.θF θ i y) :=
  CU.PA_beta_decode θ hs hi hr

theorem pa_PA_beta_decode_rem {G : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {N m z i y : SyntacticTerm ℒₒᵣ}
    (hfun : Hyp 𝗣𝗔 G (∀¹ ∀¹ (CU.θF θ (Rew.bShift (Rew.bShift i)) #1 🡒 (CU.θF θ (Rew.bShift (Rew.bShift i)) #0 🡒 “#1 = #0”))))
    (hs : Hyp 𝗣𝗔 G (CU.seqS θ N m z)) (hi : Hyp 𝗣𝗔 G “!!i < !!N”) (hy : Hyp 𝗣𝗔 G (CU.θF θ i y)) : Hyp 𝗣𝗔 G (CU.remS z (CU.βmod m i) y) :=
  CU.PA_beta_decode_rem θ hfun hs hi hy

theorem pa_PA_beta_decode_unique {G : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {N m z i y1 y2 : SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 G (CU.seqS θ N m z)) (hi : Hyp 𝗣𝗔 G “!!i < !!N”)
    (h1 : Hyp 𝗣𝗔 G (CU.remS z (CU.βmod m i) y1)) (h2 : Hyp 𝗣𝗔 G (CU.remS z (CU.βmod m i) y2)) : Hyp 𝗣𝗔 G (“!!y1 = !!y2” ⋏ (CU.θF θ i y1 ⋏ CU.θF θ i y2)) :=
  CU.PA_beta_decode_unique θ hs hi h1 h2

theorem pa_PA_beta_decode_iff {G : Finset (Proposition ℒₒᵣ)} (θ : Semisentence ℒₒᵣ 2) {N m z i y : SyntacticTerm ℒₒᵣ}
    (hfun : Hyp 𝗣𝗔 G (∀¹ ∀¹ (CU.θF θ (Rew.bShift (Rew.bShift i)) #1 🡒 (CU.θF θ (Rew.bShift (Rew.bShift i)) #0 🡒 “#1 = #0”))))
    (hs : Hyp 𝗣𝗔 G (CU.seqS θ N m z)) (hi : Hyp 𝗣𝗔 G “!!i < !!N”) : Hyp 𝗣𝗔 G ((CU.θF θ i y 🡒 CU.remS z (CU.βmod m i) y) ⋏ (CU.remS z (CU.βmod m i) y 🡒 CU.θF θ i y)) :=
  CU.PA_beta_decode_iff θ hfun hs hi

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_EvF_code {G : Finset (Proposition ℒₒᵣ)} {k : ℕ} (c : Code k) (y : SyntacticTerm ℒₒᵣ) (v : Fin k → SyntacticTerm ℒₒᵣ) : (Rew.embSubsts (y :> v) ▹ Arithmetic.code c : Proposition ℒₒᵣ) = CU.EvF c y v :=
  CU.EvF_code c y v

theorem pa_hyp_exsClosure_intro {T : ArithmeticTheory} {X : Type*} {H : Finset (Proposition ℒₒᵣ)} :
    ∀ {n : ℕ} (φ : Semiformula ℒₒᵣ X n) (τ : X → SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ),
    Hyp T H (Rew.bind w τ ▹ φ) → Hyp T H (Rew.bind ![] τ ▹ (∃¹* φ : Semiformula ℒₒᵣ X 0)) :=
  CU.hyp_exsClosure_intro

theorem pa_Hyp_conjI {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} : ∀ {n : ℕ} (ψ : Fin n → Proposition ℒₒᵣ),
    (∀ i, Hyp T H (ψ i)) → Hyp T H (Matrix.conj ψ) :=
  CU.Hyp.conjI

theorem pa_ev_zero {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} (v : Fin k → SyntacticTerm ℒₒᵣ) : Hyp PAm H (CU.EvF (Code.zero k) ‘0’ v) :=
  CU.ev_zero v

theorem pa_ev_one {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} (v : Fin k → SyntacticTerm ℒₒᵣ) : Hyp PAm H (CU.EvF (Code.one k) ‘1’ v) :=
  CU.ev_one v

theorem pa_ev_proj {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} (v : Fin k → SyntacticTerm ℒₒᵣ) (i : Fin k) : Hyp PAm H (CU.EvF (Code.proj i) (v i) v) :=
  CU.ev_proj v i

theorem pa_ev_add {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ} (i j : Fin k)
    (e : Hyp PAm H “!!y = !!(v i) + !!(v j)”) : Hyp PAm H (CU.EvF (Code.add i j) y v) :=
  CU.ev_add i j e

theorem pa_ev_mul {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ} (i j : Fin k)
    (e : Hyp PAm H “!!y = !!(v i) * !!(v j)”) : Hyp PAm H (CU.EvF (Code.mul i j) y v) :=
  CU.ev_mul i j e

theorem pa_ev_lt_t {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {v : Fin k → SyntacticTerm ℒₒᵣ} (i j : Fin k) (h : Hyp PAm H “!!(v i) < !!(v j)”) : Hyp PAm H (CU.EvF (Code.lt i j) ‘1’ v) :=
  CU.ev_lt_t i j h

theorem pa_ev_lt_f {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {v : Fin k → SyntacticTerm ℒₒᵣ} (i j : Fin k) (h : Hyp PAm H (∼“!!(v i) < !!(v j)”)) : Hyp PAm H (CU.EvF (Code.lt i j) ‘0’ v) :=
  CU.ev_lt_f i j h

theorem pa_ev_eq_t {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {v : Fin k → SyntacticTerm ℒₒᵣ} (i j : Fin k) (h : Hyp PAm H “!!(v i) = !!(v j)”) : Hyp PAm H (CU.EvF (Code.equal i j) ‘1’ v) :=
  CU.ev_eq_t i j h

theorem pa_ev_eq_f {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {v : Fin k → SyntacticTerm ℒₒᵣ} (i j : Fin k) (h : Hyp PAm H (∼“!!(v i) = !!(v j)”)) : Hyp PAm H (CU.EvF (Code.equal i j) ‘0’ v) :=
  CU.ev_eq_f i j h

theorem pa_ev_comp {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {n : ℕ} (c : Code n) (d : Fin n → Code k) {v : Fin k → SyntacticTerm ℒₒᵣ}
    {y : SyntacticTerm ℒₒᵣ} (u : Fin n → SyntacticTerm ℒₒᵣ)
    (hd : ∀ i, Hyp PAm H (CU.EvF (d i) (u i) v)) (hc : Hyp PAm H (CU.EvF c y u)) : Hyp PAm H (CU.EvF (Code.comp c d) y v) :=
  CU.ev_comp c d u hd hc

theorem pa_ev_comp2 {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} (c : Code 2) (d e : Code k) {v : Fin k → SyntacticTerm ℒₒᵣ} {y a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (CU.EvF d a v)) (he : Hyp PAm H (CU.EvF e b v)) (hc : Hyp PAm H (CU.EvF c y ![a, b])) : Hyp PAm H (CU.EvF (comp2 c d e) y v) :=
  CU.ev_comp2 c d e hd he hc

theorem pa_ev_cAdd {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {y a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (CU.EvF d a v)) (he : Hyp PAm H (CU.EvF e b v)) (q : Hyp PAm H “!!y = !!a + !!b”) : Hyp PAm H (CU.EvF (cAdd d e) y v) :=
  CU.ev_cAdd hd he q

theorem pa_ev_cMul {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {y a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (CU.EvF d a v)) (he : Hyp PAm H (CU.EvF e b v)) (q : Hyp PAm H “!!y = !!a * !!b”) : Hyp PAm H (CU.EvF (cMul d e) y v) :=
  CU.ev_cMul hd he q

theorem pa_ev_cLt_t {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (CU.EvF d a v)) (he : Hyp PAm H (CU.EvF e b v)) (h : Hyp PAm H “!!a < !!b”) : Hyp PAm H (CU.EvF (cLt d e) ‘1’ v) :=
  CU.ev_cLt_t hd he h

theorem pa_ev_cLt_f {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (CU.EvF d a v)) (he : Hyp PAm H (CU.EvF e b v)) (h : Hyp PAm H (∼“!!a < !!b”)) : Hyp PAm H (CU.EvF (cLt d e) ‘0’ v) :=
  CU.ev_cLt_f hd he h

theorem pa_ev_cEq_t {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (CU.EvF d a v)) (he : Hyp PAm H (CU.EvF e b v)) (h : Hyp PAm H “!!a = !!b”) : Hyp PAm H (CU.EvF (cEq d e) ‘1’ v) :=
  CU.ev_cEq_t hd he h

theorem pa_ev_cEq_f {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {d e : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hd : Hyp PAm H (CU.EvF d a v)) (he : Hyp PAm H (CU.EvF e b v)) (h : Hyp PAm H (∼“!!a = !!b”)) : Hyp PAm H (CU.EvF (cEq d e) ‘0’ v) :=
  CU.ev_cEq_f hd he h

theorem pa_ev_cIfz_z {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a b c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {yb yc : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (CU.EvF a ‘0’ v)) (hb : Hyp PAm H (CU.EvF b yb v)) (hc : Hyp PAm H (CU.EvF c yc v)) : Hyp PAm H (CU.EvF (cIfz a b c) yb v) :=
  CU.ev_cIfz_z ha hb hc

theorem pa_ev_cIfz_p {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a b c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {t yb yc : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (CU.EvF a t v)) (hp : Hyp PAm H “0 < !!t”) (hb : Hyp PAm H (CU.EvF b yb v)) (hc : Hyp PAm H (CU.EvF c yc v)) : Hyp PAm H (CU.EvF (cIfz a b c) yc v) :=
  CU.ev_cIfz_p ha hp hb hc

theorem pa_ev_rfind {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} (c : Code (k + 1)) {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ}
    (h0 : Hyp CU.PAm H (CU.EvF c ‘0’ (y :> v)))
    (hall : Hyp CU.PAm (H.image Rewriting.shift) (“&0 < !!(Rew.shift y)” 🡒
      CU.EvF c ‘1’ (&0 :> fun i => Rew.shift (v i)))) :
    Hyp CU.PAm H (CU.EvF (Code.rfind c) y v) :=
  CU.ev_rfind c h0 hall

theorem pa_bind_codeAux_eq {k : ℕ} (c : Code k) (τ : Fin (k + 1) → SyntacticTerm ℒₒᵣ) :
    (Rew.bind τ (fun x => &x) ▹ (Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (k + 1)) ![] (fun i => (#i : Semiterm ℒₒᵣ ℕ (k + 1))) ▹
      codeAux c) : Proposition ℒₒᵣ) = Rew.bind ![] τ ▹ codeAux c :=
  CU.bind_codeAux_eq c τ

theorem pa_ev_congr_all {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} (c : Code k) {τ1 τ2 : Fin (k + 1) → SyntacticTerm ℒₒᵣ} (he : ∀ i, Hyp PAm H “!!(τ1 i) = !!(τ2 i)”)
    (h : Hyp PAm H (Rew.bind ![] τ1 ▹ codeAux c)) : Hyp PAm H (Rew.bind ![] τ2 ▹ codeAux c) :=
  CU.ev_congr_all c he h

theorem pa_ev_congr {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} (c : Code k) {y y' : SyntacticTerm ℒₒᵣ} {v v' : Fin k → SyntacticTerm ℒₒᵣ}
    (ey : Hyp PAm H “!!y = !!y'”) (ev : ∀ i, Hyp PAm H “!!(v i) = !!(v' i)”) (h : Hyp PAm H (CU.EvF c y v)) : Hyp PAm H (CU.EvF c y' v') :=
  CU.ev_congr c ey ev h

theorem pa_shift_EvF {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} (c : Code k) (y : SyntacticTerm ℒₒᵣ) (v : Fin k → SyntacticTerm ℒₒᵣ) : Rewriting.shift (CU.EvF c y v) = CU.EvF c (Rew.shift y) (fun i => Rew.shift (v i)) :=
  CU.shift_EvF c y v

theorem pa_ev_shift {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {c : Code k} {y : SyntacticTerm ℒₒᵣ} {v : Fin k → SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.EvF c y v)) : Hyp PAm (H.image Rewriting.shift) (CU.EvF c (Rew.shift y) (fun i => Rew.shift (v i))) :=
  CU.ev_shift h

theorem pa_ev_lift {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {d : Code k} {y z : SyntacticTerm ℒₒᵣ} {v : Fin k → SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.EvF d y v)) : Hyp PAm H (CU.EvF (lift d) y (z :> v)) :=
  CU.ev_lift h

theorem pa_ev_cSub {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a b : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A B D : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (CU.EvF a A v)) (hb : Hyp PAm H (CU.EvF b B v)) (e : Hyp PAm H “!!A = !!D + !!B”) : Hyp PAm H (CU.EvF (cSub a b) D v) :=
  CU.ev_cSub ha hb e

theorem pa_PA_ne_one_zero {H : Finset (Proposition ℒₒᵣ)} {k : ℕ}  : Hyp PAm H (∼“1 = 0”) :=
  CU.PA_ne_one_zero 

theorem pa_ev_cSqrt {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A s : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (CU.EvF a A v)) (h1 : Hyp PAm H (CU.le ‘!!s * !!s’ A)) (h2 : Hyp PAm H “!!A < (!!s + 1) * (!!s + 1)”) : Hyp PAm H (CU.EvF (cSqrt a) s v) :=
  CU.ev_cSqrt ha h1 h2

theorem pa_ev_cSub_zero {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a b : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A B : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (CU.EvF a A v)) (hb : Hyp PAm H (CU.EvF b B v)) (h : Hyp PAm H (CU.le A B)) : Hyp PAm H (CU.EvF (cSub a b) ‘0’ v) :=
  CU.ev_cSub_zero ha hb h

theorem pa_PA_add_lt_add_left_syn {H : Finset (Proposition ℒₒᵣ)} {t u : SyntacticTerm ℒₒᵣ} (v : SyntacticTerm ℒₒᵣ) (l : Hyp PAm H “!!t < !!u”) : Hyp PAm H “!!v + !!t < !!v + !!u” :=
  CU.PA_add_lt_add_left_syn v l

theorem pa_PA_sq_succ_syn {H : Finset (Proposition ℒₒᵣ)} (b : SyntacticTerm ℒₒᵣ) : Hyp PAm H “(!!b + 1) * (!!b + 1) = (!!b * !!b + !!b) + (!!b + 1)” :=
  CU.PA_sq_succ_syn b

theorem pa_PA_le_of_not_lt_syn {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (∼“!!a < !!b”)) : Hyp PAm H (CU.le b a) :=
  CU.PA_le_of_not_lt_syn h

theorem pa_U1E_code {H : Finset (Proposition ℒₒᵣ)}  : Ex.U1E.code = cIfz (cLt CU.dC CU.sqC) CU.sqC CU.dC :=
  CU.U1E_code 

theorem pa_U2E_code {H : Finset (Proposition ℒₒᵣ)}  : Ex.U2E.code = cIfz (cLt CU.dC CU.sqC) (cSub CU.dC CU.sqC) CU.sqC :=
  CU.U2E_code 

theorem pa_ev_unpair_parts {H : Finset (Proposition ℒₒᵣ)} {z s D : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (CU.le ‘!!s * !!s’ z))
    (h2 : Hyp PAm H “!!z < (!!s + 1) * (!!s + 1)”) (e : Hyp PAm H “!!z = !!D + !!s * !!s”) : Hyp PAm H (CU.EvF CU.sqC s ![z]) ∧ Hyp PAm H (CU.EvF CU.dC D ![z]) :=
  CU.ev_unpair_parts h1 h2 e

theorem pa_PA_unpair_lt {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H “!!a < !!b”) : Hyp PAm H (CU.EvF Ex.U1E.code a ![‘!!b * !!b + !!a’]) ∧ Hyp PAm H (CU.EvF Ex.U2E.code b ![‘!!b * !!b + !!a’]) :=
  CU.PA_unpair_lt h

theorem pa_PA_unpair_ge {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (∼“!!a < !!b”)) : Hyp PAm H (CU.EvF Ex.U1E.code a ![‘(!!a * !!a + !!a) + !!b’]) ∧
    Hyp PAm H (CU.EvF Ex.U2E.code b ![‘(!!a * !!a + !!a) + !!b’]) :=
  CU.PA_unpair_ge h

theorem pa_PA_pair_lt {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H “!!a < !!b”) : Hyp PAm H (CU.EvF Ex.PairE.code ‘!!b * !!b + !!a’ ![a, b]) :=
  CU.PA_pair_lt h

theorem pa_PA_pair_ge {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (∼“!!a < !!b”)) : Hyp PAm H (CU.EvF Ex.PairE.code ‘(!!a * !!a + !!a) + !!b’ ![a, b]) :=
  CU.PA_pair_ge h

theorem pa_PA_pair_graph {H : Finset (Proposition ℒₒᵣ)} {a b y : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.EvF Ex.PairE.code y ![a, b])) : Hyp PAm H ((“!!a < !!b” ⋏ “!!y = !!b * !!b + !!a”) ⋎ (∼“!!a < !!b” ⋏ “!!y = (!!a * !!a + !!a) + !!b”)) :=
  CU.PA_pair_graph h

theorem pa_PA_pair_total {H : Finset (Proposition ℒₒᵣ)} (a b : SyntacticTerm ℒₒᵣ) : Hyp PAm H ((“!!a < !!b” ⋏ CU.EvF Ex.PairE.code ‘!!b * !!b + !!a’ ![a, b]) ⋎
      (∼“!!a < !!b” ⋏ CU.EvF Ex.PairE.code ‘(!!a * !!a + !!a) + !!b’ ![a, b])) :=
  CU.PA_pair_total a b

theorem pa_PA_unpair_pair {H : Finset (Proposition ℒₒᵣ)} {a b y : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.EvF Ex.PairE.code y ![a, b])) : Hyp PAm H (CU.EvF Ex.U1E.code a ![y] ⋏ CU.EvF Ex.U2E.code b ![y]) :=
  CU.PA_unpair_pair h

theorem pa_EvF_def : ∀ {k : ℕ} (c : Code k) (y : SyntacticTerm ℒₒᵣ) (v : Fin k → SyntacticTerm ℒₒᵣ), CU.EvF c y v = Rew.bind ![] (y :> v) ▹ codeAux c := by
  intros; rfl

theorem pa_sqC_def : CU.sqC = cSqrt (Code.proj 0) := by
  intros; rfl

theorem pa_dC_def : CU.dC = cSub (Code.proj 0) (cMul (cSqrt (Code.proj 0)) (cSqrt (Code.proj 0))) := by
  intros; rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_ev_cUnpair_lt {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {Z a b : SyntacticTerm ℒₒᵣ}
    (hc : Hyp PAm H (CU.EvF c Z v)) (eZ : Hyp PAm H “!!Z = !!b * !!b + !!a”) (h : Hyp PAm H “!!a < !!b”) : Hyp PAm H (CU.EvF (cUnpair1 c) a v) ∧ Hyp PAm H (CU.EvF (cUnpair2 c) b v) :=
  CU.ev_cUnpair_lt hc eZ h

theorem pa_ev_cUnpair_ge {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {Z a b : SyntacticTerm ℒₒᵣ}
    (hc : Hyp PAm H (CU.EvF c Z v)) (eZ : Hyp PAm H “!!Z = (!!a * !!a + !!a) + !!b”) (h : Hyp PAm H (∼“!!a < !!b”)) : Hyp PAm H (CU.EvF (cUnpair1 c) a v) ∧ Hyp PAm H (CU.EvF (cUnpair2 c) b v) :=
  CU.ev_cUnpair_ge hc eZ h

theorem pa_ev_cDivS {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a d : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A D q : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (CU.EvF a A v)) (hd : Hyp PAm H (CU.EvF d D v))
    (h1 : Hyp PAm H (CU.le ‘!!q * (!!D + 1)’ A)) (h2 : Hyp PAm H “!!A < (!!q + 1) * (!!D + 1)”) : Hyp PAm H (CU.EvF (cDivS a d) q v) :=
  CU.ev_cDivS ha hd h1 h2

theorem pa_ev_cModS {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a d : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A D q r : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (CU.EvF a A v)) (hd : Hyp PAm H (CU.EvF d D v))
    (e : Hyp PAm H “!!A = !!q * (!!D + 1) + !!r”) (lr : Hyp PAm H “!!r < !!D + 1”) : Hyp PAm H (CU.EvF (cModS a d) r v) :=
  CU.ev_cModS ha hd e lr

theorem pa_ev_cBeta {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {z i : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {U1 U2 I q r : SyntacticTerm ℒₒᵣ}
    (hz1 : Hyp PAm H (CU.EvF (cUnpair1 z) U1 v)) (hz2 : Hyp PAm H (CU.EvF (cUnpair2 z) U2 v)) (hi : Hyp PAm H (CU.EvF i I v))
    (e : Hyp PAm H “!!U1 = !!q * ((!!I + 1) * !!U2 + 1) + !!r”) (lr : Hyp PAm H “!!r < (!!I + 1) * !!U2 + 1”) : Hyp PAm H (CU.EvF (cBeta z i) r v) :=
  CU.ev_cBeta hz1 hz2 hi e lr

theorem pa_ev_cBeta_rem {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {z i : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {U1 U2 I r : SyntacticTerm ℒₒᵣ}
    (hz1 : Hyp PAm H (CU.EvF (cUnpair1 z) U1 v)) (hz2 : Hyp PAm H (CU.EvF (cUnpair2 z) U2 v)) (hi : Hyp PAm H (CU.EvF i I v))
    (hr : Hyp PAm H (CU.remS U1 (CU.βmod U2 I) r)) : Hyp PAm H (CU.EvF (cBeta z i) r v) :=
  CU.ev_cBeta_rem hz1 hz2 hi hr

theorem pa_evB_subst {k : ℕ} (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) (t : SyntacticTerm ℒₒᵣ) : ((CU.evB c v)/[t] : Proposition ℒₒᵣ) = CU.EvF c t v :=
  CU.evB_subst c v t

theorem pa_evB_free {k : ℕ} (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) : Rewriting.free (CU.evB c v) = CU.EvF c &0 (fun i => Rew.shift (v i)) :=
  CU.evB_free c v

theorem pa_evB_shift {k : ℕ} (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) : Rewriting.shift (∃¹ CU.evB c v : Proposition ℒₒᵣ) = ∃¹ CU.evB c (fun i => Rew.shift (v i)) :=
  CU.evB_shift c v

theorem pa_totP_of {k : ℕ} {c : Code k} (h : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin k → SyntacticTerm ℒₒᵣ),
    ∃ y : SyntacticTerm ℒₒᵣ, Nonempty (Hyp 𝗣𝗔 H (CU.EvF c y v))) : CU.TotP c :=
  CU.totP_of h

theorem pa_rew_bind0 {X Y : Type*} {n m : ℕ} (ω : Rew ℒₒᵣ X n ℕ m) (g : Y → Semiterm ℒₒᵣ X n)
    (φ : Semiformula ℒₒᵣ Y 0) : ω ▹ (Rew.bind ![] g ▹ φ) = Rew.bind ![] (fun y => ω (g y)) ▹ φ :=
  CU.rew_bind0 ω g φ

theorem pa_evT_comp {k : ℕ} {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} (c : Code n) (d : Fin n → Code k)
    {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ} (u : Fin n → SyntacticTerm ℒₒᵣ)
    (hd : ∀ i, Hyp T H (CU.EvF (d i) (u i) v)) (hc : Hyp T H (CU.EvF c y u)) : Hyp T H (CU.EvF (Code.comp c d) y v) :=
  CU.evT_comp c d u hd hc

theorem pa_evT_rfind {k : ℕ} {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} (c : Code (k + 1))
    {v : Fin k → SyntacticTerm ℒₒᵣ} {y : SyntacticTerm ℒₒᵣ}
    (h0 : Hyp T H (CU.EvF c ‘0’ (y :> v)))
    (hall : Hyp T (H.image Rewriting.shift) (“&0 < !!(Rew.shift y)” 🡒
      ∃¹ (∼“#0 = 0” ⋏ CU.evB c (&0 :> fun i => Rew.shift (v i))))) : Hyp T H (CU.EvF (Code.rfind c) y v) :=
  CU.evT_rfind c h0 hall

theorem pa_ev_rfind_zero {k : ℕ} {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {c : Code (k + 1)} {y : SyntacticTerm ℒₒᵣ}
    {v : Fin k → SyntacticTerm ℒₒᵣ} (h : Hyp T H (CU.EvF (Code.rfind c) y v)) : Hyp T H (CU.EvF c ‘0’ (y :> v)) :=
  CU.ev_rfind_zero h

theorem pa_exEv {k : ℕ} {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {c : Code k} {y : SyntacticTerm ℒₒᵣ}
    {v : Fin k → SyntacticTerm ℒₒᵣ} (h : Hyp T H (CU.EvF c y v)) : Hyp T H (∃¹ CU.evB c v) :=
  CU.exEv h

theorem pa_totK {k : ℕ} {c : Code k} (hc : CU.TotP c) {H : Finset (Proposition ℒₒᵣ)} {v : Fin k → SyntacticTerm ℒₒᵣ}
    {χ : Proposition ℒₒᵣ}
    (kont : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp 𝗣𝗔 H ψ → Hyp 𝗣𝗔 H' (Rewriting.shift ψ)) →
      Hyp 𝗣𝗔 H' (CU.EvF c &0 (fun i => Rew.shift (v i))) → Hyp 𝗣𝗔 H' (Rewriting.shift χ)) : Hyp 𝗣𝗔 H χ :=
  CU.totK hc kont

theorem pa_sEv {T : ArithmeticTheory} {H H' : Finset (Proposition ℒₒᵣ)} {k' : ℕ} {c : Code k'} {y : SyntacticTerm ℒₒᵣ}
    {v : Fin k' → SyntacticTerm ℒₒᵣ} (s : ∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) (h : Hyp T H (CU.EvF c y v)) : Hyp T H' (CU.EvF c (Rew.shift y) (fun i => Rew.shift (v i))) :=
  CU.sEv s h

theorem pa_tot_comp_aux {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {n : ℕ} (c : Code n) (d : Fin n → Code k) (hc : CU.TotP c) (hd : ∀ i, CU.TotP (d i)) : ∀ (r : ℕ) (H : Finset (Proposition ℒₒᵣ)) (v : Fin k → SyntacticTerm ℒₒᵣ) (u : Fin n → SyntacticTerm ℒₒᵣ),
      (∀ i : Fin n, i.val + r < n → Hyp 𝗣𝗔 H (CU.EvF (d i) (u i) v)) → Hyp 𝗣𝗔 H (∃¹ CU.evB (Code.comp c d) v) :=
  CU.tot_comp_aux c d hc hd

theorem pa_tot_comp {k : ℕ} {n : ℕ} (c : Code n) (d : Fin n → Code k) (hc : CU.TotP c) (hd : ∀ i, CU.TotP (d i)) : CU.TotP (Code.comp c d) :=
  CU.tot_comp c d hc hd

theorem pa_tot_zero (k : ℕ) : CU.TotP (Code.zero k) :=
  CU.tot_zero k

theorem pa_tot_one (k : ℕ) : CU.TotP (Code.one k) :=
  CU.tot_one k

theorem pa_tot_proj {k : ℕ} (i : Fin k) : CU.TotP (Code.proj i) :=
  CU.tot_proj i

theorem pa_tot_add {k : ℕ} (i j : Fin k) : CU.TotP (Code.add i j) :=
  CU.tot_add i j

theorem pa_tot_mul {k : ℕ} (i j : Fin k) : CU.TotP (Code.mul i j) :=
  CU.tot_mul i j

theorem pa_tot_lt {k : ℕ} (i j : Fin k) : CU.TotP (Code.lt i j) :=
  CU.tot_lt i j

theorem pa_tot_equal {k : ℕ} (i j : Fin k) : CU.TotP (Code.equal i j) :=
  CU.tot_equal i j

theorem pa_tot_comp2 {k : ℕ} (c : Code 2) {d e : Code k} (hc : CU.TotP c) (hd : CU.TotP d) (he : CU.TotP e) : CU.TotP (comp2 c d e) :=
  CU.tot_comp2 c hc hd he

theorem pa_tot_cAdd {k : ℕ} {d e : Code k} (hd : CU.TotP d) (he : CU.TotP e) : CU.TotP (cAdd d e) :=
  CU.tot_cAdd hd he

theorem pa_tot_cMul {k : ℕ} {d e : Code k} (hd : CU.TotP d) (he : CU.TotP e) : CU.TotP (cMul d e) :=
  CU.tot_cMul hd he

theorem pa_tot_cLt {k : ℕ} {d e : Code k} (hd : CU.TotP d) (he : CU.TotP e) : CU.TotP (cLt d e) :=
  CU.tot_cLt hd he

theorem pa_tot_cEq {k : ℕ} {d e : Code k} (hd : CU.TotP d) (he : CU.TotP e) : CU.TotP (cEq d e) :=
  CU.tot_cEq hd he

theorem pa_tot_lift {k : ℕ} {d : Code k} (hd : CU.TotP d) : CU.TotP (lift d) :=
  CU.tot_lift hd

theorem pa_tot_cIfz {k : ℕ} {a b c : Code k} (ha : CU.TotP a) (hb : CU.TotP b) (hc : CU.TotP c) : CU.TotP (cIfz a b c) :=
  CU.tot_cIfz ha hb hc

theorem pa_zB_subst {k : ℕ} (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) (t : SyntacticTerm ℒₒᵣ) : ((CU.zB c v)/[t] : Proposition ℒₒᵣ) = CU.EvF c ‘0’ (t :> v) :=
  CU.zB_subst c v t

theorem pa_zB_free {k : ℕ} (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) : Rewriting.free (CU.zB c v) = CU.EvF c ‘0’ (&0 :> fun i => Rew.shift (v i)) :=
  CU.zB_free c v

theorem pa_zB_shift {k : ℕ} (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) : (Rew.shift ▹ CU.zB c v : Semiformula ℒₒᵣ ℕ 1) = CU.zB c (fun i => Rew.shift (v i)) :=
  CU.zB_shift c v

theorem pa_zB_shiftq {k : ℕ} (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) : ((Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0).q ▹ CU.zB c v : Semiformula ℒₒᵣ ℕ 1) = CU.zB c (fun i => Rew.shift (v i)) :=
  CU.zB_shiftq c v

theorem pa_evB_shiftq {k : ℕ} (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) : ((Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0).q ▹ CU.evB c v : Semiformula ℒₒᵣ ℕ 1) = CU.evB c (fun i => Rew.shift (v i)) :=
  CU.evB_shiftq c v

theorem pa_nzB_shift {k : ℕ} (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) : Rewriting.shift (∃¹ (∼“#0 = 0” ⋏ CU.evB c v) : Proposition ℒₒᵣ) = ∃¹ (∼“#0 = 0” ⋏ CU.evB c (fun i => Rew.shift (v i))) :=
  CU.nzB_shift c v

theorem pa_shift_cons0 {n : ℕ} (t : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ) : (fun i => Rew.shift ((t :> w) i)) = (Rew.shift t :> fun i => Rew.shift (w i)) :=
  CU.shift_cons0 t w

theorem pa_rfind_core {k : ℕ} {c : Code (k + 1)} (hc : CU.TotP c) {H : Finset (Proposition ℒₒᵣ)} {v : Fin k → SyntacticTerm ℒₒᵣ}
    {z0 : SyntacticTerm ℒₒᵣ} (h : Hyp 𝗣𝗔 H (CU.EvF c ‘0’ (z0 :> v))) : Hyp 𝗣𝗔 H (∃¹ CU.evB (Code.rfind c) v) :=
  CU.rfind_core hc h

theorem pa_tot_rfind {k : ℕ} {c : Code (k + 1)} (hc : CU.TotP c)
    (hz : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin k → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ CU.zB c v)) : CU.TotP (Code.rfind c) :=
  CU.tot_rfind hc hz

theorem pa_zB_shiftE {k : ℕ} (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ) : Rewriting.shift (∃¹ CU.zB c v : Proposition ℒₒᵣ) = ∃¹ CU.zB c (fun i => Rew.shift (v i)) :=
  CU.zB_shiftE c v

theorem pa_zexI {k : ℕ} {c : Code (k + 1)} {H : Finset (Proposition ℒₒᵣ)} {v : Fin k → SyntacticTerm ℒₒᵣ} (t : SyntacticTerm ℒₒᵣ)
    (h : Hyp 𝗣𝗔 H (CU.EvF c ‘0’ (t :> v))) : Hyp 𝗣𝗔 H (∃¹ CU.zB c v) :=
  CU.zexI t h

theorem pa_PA_lt_mul_succ_syn {H : Finset (Proposition ℒₒᵣ)} (A D : SyntacticTerm ℒₒᵣ) : Hyp PAm H “!!A < (!!A + 1) * (!!D + 1)” :=
  CU.PA_lt_mul_succ_syn A D

theorem pa_zero_cSub {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a b : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A B : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (CU.EvF a A v)) (hb : Hyp PAm H (CU.EvF b B v)) : Hyp PAm H (CU.EvF (cLt (cAdd (Code.proj 0) (lift b)) (lift a)) ‘0’ (A :> v)) :=
  CU.zero_cSub ha hb

theorem pa_zero_cSqrt {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A : SyntacticTerm ℒₒᵣ} (ha : Hyp PAm H (CU.EvF a A v)) : Hyp PAm H (CU.EvF (cNot (cLt (lift a) (cMul (cAdd (Code.proj 0) (Code.one _)) (cAdd (Code.proj 0) (Code.one _))))) ‘0’ (A :> v)) :=
  CU.zero_cSqrt ha

theorem pa_zero_cDivS {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {a d : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {A D : SyntacticTerm ℒₒᵣ}
    (ha : Hyp PAm H (CU.EvF a A v)) (hd : Hyp PAm H (CU.EvF d D v)) : Hyp PAm H (CU.EvF (cNot (cLt (lift a) (cMul (cAdd (Code.proj 0) (Code.one _)) (cAdd (lift d) (Code.one _))))) ‘0’ (A :> v)) :=
  CU.zero_cDivS ha hd

theorem pa_tot_cNot {k : ℕ} {a : Code k} (ha : CU.TotP a) : CU.TotP (cNot a) :=
  CU.tot_cNot ha

theorem pa_tot_cSub {k : ℕ} {a b : Code k} (ha : CU.TotP a) (hb : CU.TotP b) : CU.TotP (cSub a b) :=
  CU.tot_cSub ha hb

theorem pa_tot_cSqrt {k : ℕ} {a : Code k} (ha : CU.TotP a) : CU.TotP (cSqrt a) :=
  CU.tot_cSqrt ha

theorem pa_tot_cDivS {k : ℕ} {a d : Code k} (ha : CU.TotP a) (hd : CU.TotP d) : CU.TotP (cDivS a d) :=
  CU.tot_cDivS ha hd

theorem pa_tot_cModS {k : ℕ} {a d : Code k} (ha : CU.TotP a) (hd : CU.TotP d) : CU.TotP (cModS a d) :=
  CU.tot_cModS ha hd

theorem pa_tot_cUnpair1 {k : ℕ} {a : Code k} (ha : CU.TotP a) : CU.TotP (cUnpair1 a) :=
  CU.tot_cUnpair1 ha

theorem pa_tot_cUnpair2 {k : ℕ} {a : Code k} (ha : CU.TotP a) : CU.TotP (cUnpair2 a) :=
  CU.tot_cUnpair2 ha

theorem pa_tot_cBeta {k : ℕ} {z i : Code k} (hz : CU.TotP z) (hi : CU.TotP i) : CU.TotP (cBeta z i) :=
  CU.tot_cBeta hz hi

theorem pa_tot_cBad {n : ℕ} {cg : Code (n + 2)} (hg : CU.TotP cg) : CU.TotP (cBad cg) :=
  CU.tot_cBad hg

theorem pa_zero_cBad {n : ℕ} {cg : Code (n + 2)} {H : Finset (Proposition ℒₒᵣ)} {v : Fin (n + 2) → SyntacticTerm ℒₒᵣ}
    {X : SyntacticTerm ℒₒᵣ}
    (hX : Hyp PAm H (CU.EvF (cEq (cBeta (Code.proj 1) (cAdd (Code.proj 0) (Code.one _)))
      (cg.comp (Matrix.vecCons (Code.proj 0) (Matrix.vecCons (cBeta (Code.proj 1) (Code.proj 0))
        (fun j => Code.proj j.succ.succ.succ))))) X (v 1 :> v))) : Hyp PAm H (CU.EvF (cBad cg) ‘0’ (v 1 :> v)) :=
  CU.zero_cBad hX

theorem pa_tot_cBadR {n : ℕ} {cg : Code (n + 2)} (hg : CU.TotP cg) : CU.TotP (cBad cg).rfind :=
  CU.tot_cBadR hg

theorem pa_tot_cG {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) (hg : CU.TotP cg) : CU.TotP (cG cf cg) :=
  CU.tot_cG hf hg

theorem pa_ev_cPrec {n : ℕ} {cf : Code n} {cg : Code (n + 2)} {H : Finset (Proposition ℒₒᵣ)} {v : Fin (n + 1) → SyntacticTerm ℒₒᵣ}
    {Z U1 U2 q r : SyntacticTerm ℒₒᵣ} (hR : Hyp PAm H (CU.EvF (cNot (cG cf cg)).rfind Z v))
    (hp : Hyp PAm H ((“!!U1 < !!U2” ⋏ “!!Z = !!U2 * !!U2 + !!U1”) ⋎ (∼“!!U1 < !!U2” ⋏ “!!Z = (!!U1 * !!U1 + !!U1) + !!U2”)))
    (e : Hyp PAm H “!!U1 = !!q * ((!!(v 0) + 1) * !!U2 + 1) + !!r”) (lr : Hyp PAm H “!!r < (!!(v 0) + 1) * !!U2 + 1”) : Hyp PAm H (CU.EvF (cPrec cf cg) r v) :=
  CU.ev_cPrec hR hp e lr

theorem pa_tot_cPrec {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) (hg : CU.TotP cg) (hZ : CU.RecCodeP cf cg) : CU.TotP (cPrec cf cg) :=
  CU.tot_cPrec hf hg hZ

theorem pa_tot_Ex_code {n : ℕ}  : ∀ {n : ℕ} (e : Ex n), CU.PrecOK e → CU.TotP e.code :=
  CU.tot_Ex_code 

theorem pa_tot_cStep {k : ℕ} {a : Code k} (ha : CU.TotP a) : CU.TotP (cStep a) :=
  CU.tot_cStep ha

theorem pa_tot_cCur (hZ : CU.RecCodeP (n := 1) (Code.proj 0) (cStep (Code.proj 1))) : CU.TotP cCur :=
  CU.tot_cCur hZ

theorem pa_tot_cLf (hZ : CU.RecCodeP (n := 1) (Code.proj 0) (cStep (Code.proj 1)))
    (hL : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ CU.zB cCur v)) : CU.TotP cLf :=
  CU.tot_cLf hZ hL

theorem pa_tot_cOkSearch (hZ : CU.RecCodeP (n := 1) (Code.proj 0) (cStep (Code.proj 1)))
    (hL : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ CU.zB cCur v)) : CU.TotP cOkSearch :=
  CU.tot_cOkSearch hZ hL

theorem pa_tot_cPow (hZ : CU.RecCodeP (Code.one 1) (cMul (Code.proj 1) (Code.proj 2))) : CU.TotP cPow :=
  CU.tot_cPow hZ

theorem pa_TotP_def : ∀ {k : ℕ} (c : Code k), CU.TotP c = ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin k → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ CU.evB c v) := by
  intros; rfl

theorem pa_evB_def : ∀ {k : ℕ} (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ), CU.evB c v = (Rew.bind ![] v).q ▹ CU.evS c := by
  intros; rfl

theorem pa_evS_def : ∀ {k : ℕ} (c : Code k), CU.evS c = Rew.bind ![] ((#0 : Semiterm ℒₒᵣ (Fin k) 1) :> fun i => &i) ▹ codeAux c := by
  intros; rfl

theorem pa_zB_def : ∀ {k : ℕ} (c : Code (k + 1)) (v : Fin k → SyntacticTerm ℒₒᵣ), CU.zB c v = (Rew.bind ![] v).q ▹ CU.zS c := by
  intros; rfl

theorem pa_zS_def : ∀ {k : ℕ} (c : Code (k + 1)), CU.zS c = Rew.bind ![] ((‘0’ : Semiterm ℒₒᵣ (Fin k) 1) :> (#0 : Semiterm ℒₒᵣ (Fin k) 1) :> fun i => &i) ▹ codeAux c := by
  intros; rfl

theorem pa_RecCodeP_def : ∀ {n : ℕ} (cf : Code n) (cg : Code (n + 2)), CU.RecCodeP cf cg = ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin (n + 1) → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ CU.zB (cNot (cG cf cg)) v) := by
  intros; rfl

theorem pa_PrecOK_def : ∀ {n : ℕ} (f : Ex n) (g : Ex (n + 2)), CU.PrecOK (Ex.prec f g) = (CU.PrecOK f ∧ CU.PrecOK g ∧ CU.RecCodeP f.code g.code) := by
  intros; rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_rew_θP {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k')
    (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (i y : Semiterm ℒₒᵣ ℕ k) : ω ▹ CU.θP θ ps i y = CU.θP θ (fun j => ω (ps j)) (ω i) (ω y) :=
  CU.rew_θP θ ω ps i y

theorem pa_rewAux_θP {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k')
    (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (i y : Semiterm ℒₒᵣ ℕ k) : Semiformula.rewAux ω (CU.θP θ ps i y) = CU.θP θ (fun j => ω (ps j)) (ω i) (ω y) :=
  CU.rewAux_θP θ ω ps i y

theorem pa_θP_leib {p : ℕ} {T : ArithmeticTheory} (hT : PAm ⊆ T) (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {H : Finset (Proposition ℒₒᵣ)}
    (ps : Fin p → SyntacticTerm ℒₒᵣ) {i i' : SyntacticTerm ℒₒᵣ} (y : SyntacticTerm ℒₒᵣ)
    (e : Hyp T H “!!i = !!i'”) (h : Hyp T H (CU.θP θ ps i y)) : Hyp T H (CU.θP θ ps i' y) :=
  CU.θP_leib hT θ ps y e h

theorem pa_rew_ivP {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k')
    (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m n P z : Semiterm ℒₒᵣ ℕ k) : ω ▹ CU.ivP θ ps N m n P z = CU.ivP θ (fun j => ω (ps j)) (ω N) (ω m) (ω n) (ω P) (ω z) :=
  CU.rew_ivP θ ω ps N m n P z

theorem pa_rewAux_ivP {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k')
    (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m n P z : Semiterm ℒₒᵣ ℕ k) : Semiformula.rewAux ω (CU.ivP θ ps N m n P z) = CU.ivP θ (fun j => ω (ps j)) (ω N) (ω m) (ω n) (ω P) (ω z) :=
  CU.rewAux_ivP θ ω ps N m n P z

theorem pa_PA_step_remP {G : Finset (Proposition ℒₒᵣ)} {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {m n P z x k k2 yn : SyntacticTerm ℒₒᵣ}
    (hx1 : Hyp 𝗣𝗔 G “!!x = !!k * !!P + !!z”) (hx2 : Hyp 𝗣𝗔 G “!!x = !!k2 * !!(CU.βmod m n) + !!yn”)
    (hyl : Hyp 𝗣𝗔 G “!!yn < !!(CU.βmod m n)”) (hyθ : Hyp 𝗣𝗔 G (CU.θP θ ps n yn))
    (hD : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 CU.dvdS (CU.βmod (Rew.bShift m) #0) (Rew.bShift P))))
    (hR : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (CU.θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏
      CU.remS (Rew.bShift (Rew.bShift z)) (CU.βmod (Rew.bShift (Rew.bShift m)) #1) #0)))) : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift ‘!!n + 1’)” 🡒 ∃¹ (CU.θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏
      CU.remS (Rew.bShift (Rew.bShift x)) (CU.βmod (Rew.bShift (Rew.bShift m)) #1) #0))) :=
  CU.PA_step_remP θ ps hx1 hx2 hyl hyθ hD hR

theorem pa_PA_beta_step_coreP {G : Finset (Proposition ℒₒᵣ)} {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {N m n P z x k k2 yn : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ CU.dvdS #0 (Rew.bShift m)))))
    (hI : Hyp 𝗣𝗔 G (CU.ivP θ (fun j => (ps j)) N m n P z))
    (e1 : Hyp 𝗣𝗔 G “!!x = !!k * !!P + !!z”) (e2 : Hyp 𝗣𝗔 G “!!x = !!k2 * !!(CU.βmod m n) + !!yn”)
    (hyl : Hyp 𝗣𝗔 G (CU.le yn m)) (hyθ : Hyp 𝗣𝗔 G (CU.θP θ ps n yn)) : Hyp 𝗣𝗔 G (CU.ivP θ (fun j => (ps j)) N m ‘!!n + 1’ ‘!!P * !!(CU.βmod m n)’ x) :=
  CU.PA_beta_step_coreP θ ps hM hI e1 e2 hyl hyθ

theorem pa_PA_beta_stepP {G : Finset (Proposition ℒₒᵣ)} {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {N m n : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ CU.dvdS #0 (Rew.bShift m)))))
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (CU.θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏ CU.leS #0 (Rew.bShift (Rew.bShift m))))))
    (hn : Hyp 𝗣𝗔 G “!!n < !!N”)
    (hI : Hyp 𝗣𝗔 G (∃¹ ∃¹ CU.ivP θ (fun j => (Rew.bShift (Rew.bShift (ps j)))) (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m)) (Rew.bShift (Rew.bShift n)) #1 #0)) : Hyp 𝗣𝗔 G (∃¹ ∃¹ CU.ivP θ (fun j => (Rew.bShift (Rew.bShift (ps j)))) (Rew.bShift (Rew.bShift N)) (Rew.bShift (Rew.bShift m))
      (Rew.bShift (Rew.bShift ‘!!n + 1’)) #1 #0) :=
  CU.PA_beta_stepP θ ps hM hθ hn hI

theorem pa_PA_beta_baseP {G : Finset (Proposition ℒₒᵣ)} {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) (N m : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 G (CU.ivP θ (fun j => (ps j)) N m ‘0’ ‘1’ ‘0’) :=
  CU.PA_beta_baseP θ ps N m

theorem pa_PA_beta_indP {G : Finset (Proposition ℒₒᵣ)} {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {N m : SyntacticTerm ℒₒᵣ}
    (hM : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N) + 1” 🡒 (“#0 = 0” ⋎ CU.dvdS #0 (Rew.bShift m)))))
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (CU.θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏ CU.leS #0 (Rew.bShift (Rew.bShift m)))))) : Hyp 𝗣𝗔 G (∀¹ CU.indP θ ps N m) :=
  CU.PA_beta_indP θ ps hM hθ

theorem pa_rew_seqP {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m z : Semiterm ℒₒᵣ ℕ k) : ω ▹ CU.seqP θ ps N m z = CU.seqP θ (fun j => (ω (ps j))) (ω N) (ω m) (ω z) :=
  CU.rew_seqP θ ω ps N m z

theorem pa_rewAux_seqP {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k k' : ℕ} (ω : Rew ℒₒᵣ ℕ k ℕ k') (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m z : Semiterm ℒₒᵣ ℕ k) : Semiformula.rewAux ω (CU.seqP θ ps N m z) = CU.seqP θ (fun j => (ω (ps j))) (ω N) (ω m) (ω z) :=
  CU.rewAux_seqP θ ω ps N m z

theorem pa_PA_beta_code_existsP {G : Finset (Proposition ℒₒᵣ)} {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) {N b : SyntacticTerm ℒₒᵣ}
    (hθ : Hyp 𝗣𝗔 G (∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (CU.θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏ CU.leS #0 (Rew.bShift (Rew.bShift b)))))) : Hyp 𝗣𝗔 G (∃¹ ∃¹ CU.seqP θ (fun j => (Rew.bShift (Rew.bShift (ps j)))) (Rew.bShift (Rew.bShift N)) #1 #0) :=
  CU.PA_beta_code_existsP θ ps hθ

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_rew_EvK {k : ℕ} {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (c : Code k) (y : Semiterm ℒₒᵣ ℕ l)
    (v : Fin k → Semiterm ℒₒᵣ ℕ l) : ω ▹ CU.EvK c y v = CU.EvK c (ω y) (fun i => ω (v i)) :=
  CU.rew_EvK ω c y v

theorem pa_rewAux_EvK {k : ℕ} {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (c : Code k) (y : Semiterm ℒₒᵣ ℕ l)
    (v : Fin k → Semiterm ℒₒᵣ ℕ l) : Semiformula.rewAux ω (CU.EvK c y v) = CU.EvK c (ω y) (fun i => ω (v i)) :=
  CU.rewAux_EvK ω c y v

theorem pa_EvK_zero {k : ℕ} (c : Code k) (y : SyntacticTerm ℒₒᵣ) (v : Fin k → SyntacticTerm ℒₒᵣ) : CU.EvK c y v = CU.EvF c y v :=
  CU.EvK_zero c y v

theorem pa_rew_pairS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (Z U1 U2 : Semiterm ℒₒᵣ ℕ l) : ω ▹ CU.pairS Z U1 U2 = CU.pairS (ω Z) (ω U1) (ω U2) :=
  CU.rew_pairS ω Z U1 U2

theorem pa_unp_of_pairS {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {c : Code k} {v : Fin k → SyntacticTerm ℒₒᵣ} {Z U1 U2 : SyntacticTerm ℒₒᵣ}
    (hc : Hyp PAm H (CU.EvF c Z v)) (hp : Hyp PAm H (CU.pairS Z U1 U2)) : Hyp PAm H (CU.EvF (cUnpair1 c) U1 v ⋏ CU.EvF (cUnpair2 c) U2 v) :=
  CU.unp_of_pairS hc hp

theorem pa_ev_G_first {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {Z y U1 U2 s : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hp : Hyp PAm H (CU.pairS Z U1 U2)) (h0r : Hyp PAm H (CU.remS U1 (CU.βmod U2 ‘0’) s)) (h0f : Hyp PAm H (CU.EvF cf s w)) : Hyp PAm H (CU.EvF (cEq (cBeta (Code.proj 0) (Code.zero _)) (cf.comp fun j => Code.proj j.succ.succ)) ‘1’ (Z :> y :> w)) :=
  CU.ev_G_first hp h0r h0f

theorem pa_ev_bad_one {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {i Z y U1 U2 s0 s1 : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (l : Hyp PAm H “!!i < !!y”) (hp : Hyp PAm H (CU.pairS Z U1 U2))
    (r0 : Hyp PAm H (CU.remS U1 (CU.βmod U2 i) s0)) (r1 : Hyp PAm H (CU.remS U1 (CU.βmod U2 ‘!!i + 1’) s1))
    (hg : Hyp PAm H (CU.EvF cg s1 (i :> s0 :> w))) : Hyp PAm H (CU.EvF (cBad cg) ‘1’ (i :> Z :> y :> w)) :=
  CU.ev_bad_one l hp r0 r1 hg

theorem pa_rew_recS {n : ℕ} {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (cg : Code (n + 2)) (z m y : Semiterm ℒₒᵣ ℕ l)
    (w : Fin n → Semiterm ℒₒᵣ ℕ l) : ω ▹ CU.recS cg z m y w = CU.recS cg (ω z) (ω m) (ω y) (fun j => ω (w j)) :=
  CU.rew_recS ω cg z m y w

theorem pa_tot_cBadX {n : ℕ} {cg : Code (n + 2)} (hg : CU.TotP cg) : CU.TotP (cEq (cBeta (Code.proj 1) (cAdd (Code.proj 0) (Code.one _)))
      (cg.comp (Matrix.vecCons (Code.proj 0) (Matrix.vecCons (cBeta (Code.proj 1) (Code.proj 0))
        (fun j => Code.proj (n := n + 3) j.succ.succ.succ))))) :=
  CU.tot_cBadX hg

theorem pa_PA_bad_zero {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} (hg : CU.TotP cg) {v : Fin (n + 2) → SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (CU.EvF (cBad cg) ‘0’ (v 1 :> v)) :=
  CU.PA_bad_zero hg

theorem pa_recS_allE {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {T : ArithmeticTheory} {cg : Code (n + 2)} {z m y t : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp T H (CU.recS cg z m y w)) : Hyp T H (“!!t < !!y” 🡒 CU.stepS cg z m t w) :=
  CU.recS_allE h

theorem pa_bad_of_step {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {Z z m y t : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (l : Hyp PAm H “!!t < !!y”) (hp : Hyp PAm H (CU.pairS Z z m)) (hs : Hyp PAm H (CU.stepS cg z m t w)) : Hyp PAm H (CU.EvF (cBad cg) ‘1’ (t :> Z :> y :> w)) :=
  CU.bad_of_step l hp hs

theorem pa_PA_G_one {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hg : CU.TotP cg) {Z z m y s : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hp : Hyp 𝗣𝗔 H (CU.pairS Z z m)) (h0r : Hyp 𝗣𝗔 H (CU.remS z (CU.βmod m ‘0’) s)) (h0f : Hyp 𝗣𝗔 H (CU.EvF cf s w))
    (hrec : Hyp 𝗣𝗔 H (CU.recS cg z m y w)) : Hyp 𝗣𝗔 H (CU.EvF (cNot (cG cf cg)) ‘0’ (Z :> y :> w)) :=
  CU.PA_G_one hg hp h0r h0f hrec

theorem pa_rew_invB {n : ℕ} {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (cf : Code n) (cg : Code (n + 2)) (y : Semiterm ℒₒᵣ ℕ l)
    (w : Fin n → Semiterm ℒₒᵣ ℕ l) : ω ▹ CU.invB cf cg y w = CU.invB cf cg (ω y) (fun j => ω (w j)) :=
  CU.rew_invB ω cf cg y w

theorem pa_PA_pair_exists {z m : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ}
    (k : ∀ Z : SyntacticTerm ℒₒᵣ, ∀ {H' : Finset (Proposition ℒₒᵣ)}, H ⊆ H' → Hyp 𝗣𝗔 H' (CU.pairS Z z m) → Hyp 𝗣𝗔 H' χ) : Hyp 𝗣𝗔 H χ :=
  CU.PA_pair_exists k

theorem pa_recCodeP_of_inv {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hg : CU.TotP cg)
    (hI : ∀ (H : Finset (Proposition ℒₒᵣ)) (y : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (CU.invB cf cg y w)) : CU.RecCodeP cf cg :=
  CU.recCodeP_of_inv hg hI

theorem pa_PA_rem_base {H : Finset (Proposition ℒₒᵣ)} (a : SyntacticTerm ℒₒᵣ) : Hyp PAm H (CU.remS a (CU.βmod a ‘0’) a) :=
  CU.PA_rem_base a

theorem pa_recS_zero {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {T : ArithmeticTheory} {cg : Code (n + 2)} {z m : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hT : PAm ⊆ T) : Hyp T H (CU.recS cg z m ‘0’ w) :=
  CU.recS_zero hT

theorem pa_rewAux_app {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (φ : Semiformula ℒₒᵣ ℕ l) : Semiformula.rewAux ω φ = ω ▹ φ :=
  CU.rewAux_app ω φ

theorem pa_invB_intro {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {T : ArithmeticTheory} {cf : Code n} {cg : Code (n + 2)} {y z m s : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ} (hr : Hyp T H (CU.remS z (CU.βmod m ‘0’) s)) (hf : Hyp T H (CU.EvF cf s w))
    (hs : Hyp T H (CU.recS cg z m y w)) : Hyp T H (CU.invB cf cg y w) :=
  CU.invB_intro hr hf hs

theorem pa_PA_inv_zero {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) {w : Fin n → SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (CU.invB cf cg ‘0’ w) :=
  CU.PA_inv_zero hf

theorem pa_θP_ps_congr {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k : ℕ} {ps ps' : Fin p → Semiterm ℒₒᵣ ℕ k}
    (i v : Semiterm ℒₒᵣ ℕ k) (h : ∀ j, ps j = ps' j) : CU.θP θ ps i v = CU.θP θ ps' i v :=
  CU.θP_ps_congr θ i v h

theorem pa_θR_eq {n : ℕ} (cg : Code (n + 2)) {k : ℕ} (Z M Y : Semiterm ℒₒᵣ ℕ k) (W : Fin n → Semiterm ℒₒᵣ ℕ k) (i v : Semiterm ℒₒᵣ ℕ k) : CU.θP (CU.θR cg) (Z :> M :> Y :> W) i v =
      ((“!!i < !!Y + 1” ⋏ CU.remS Z (CU.βmod M i) v) ⋎
       (“!!i = !!Y + 1” ⋏ (∃¹ (CU.remS (Rew.bShift Z) (CU.βmod (Rew.bShift M) (Rew.bShift Y)) #0 ⋏
          CU.EvK cg (Rew.bShift v) (Rew.bShift Y :> #0 :> fun j => Rew.bShift (W j)))))) :=
  CU.θR_eq cg Z M Y W i v

theorem pa_remS_congrB {H : Finset (Proposition ℒₒᵣ)} {z B B' y : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!B = !!B'”) (h : Hyp PAm H (CU.remS z B y)) : Hyp PAm H (CU.remS z B' y) :=
  CU.remS_congrB e h

theorem pa_βmod_congr {H : Finset (Proposition ℒₒᵣ)} {m i i' : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!i = !!i'”) : Hyp PAm H “!!(CU.βmod m i) = !!(CU.βmod m i')” :=
  CU.βmod_congr e

theorem pa_rem_le {H : Finset (Proposition ℒₒᵣ)} {z B y : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.remS z B y)) : Hyp PAm H (CU.le y z) :=
  CU.rem_le h

theorem pa_PA_rem_exists {H : Finset (Proposition ℒₒᵣ)} {z B : SyntacticTerm ℒₒᵣ} (hB : Hyp 𝗣𝗔 H “0 < !!B”) : Hyp 𝗣𝗔 H (∃¹ CU.remS (Rew.bShift z) (Rew.bShift B) #0) :=
  CU.PA_rem_exists hB

theorem pa_θ_left {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {Z M Y i v : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp PAm H (CU.θP (CU.θR cg) (Z :> M :> Y :> W) i v)) (l : Hyp PAm H “!!i < !!Y + 1”) : Hyp PAm H (CU.remS Z (CU.βmod M i) v) :=
  CU.θ_left h l

theorem pa_θ_right {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {Z M Y i v : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp PAm H (CU.θP (CU.θR cg) (Z :> M :> Y :> W) i v)) (e : Hyp PAm H “!!i = !!Y + 1”) : Hyp PAm H (∃¹ (CU.remS (Rew.bShift Z) (CU.βmod (Rew.bShift M) (Rew.bShift Y)) #0 ⋏
          CU.EvK cg (Rew.bShift v) (Rew.bShift Y :> #0 :> fun j => Rew.bShift (W j)))) :=
  CU.θ_right h e

theorem pa_θ_introL {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {Z M Y i v : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (l : Hyp PAm H “!!i < !!Y + 1”) (r : Hyp PAm H (CU.remS Z (CU.βmod M i) v)) : Hyp PAm H (CU.θP (CU.θR cg) (Z :> M :> Y :> W) i v) :=
  CU.θ_introL l r

theorem pa_θ_introR {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {Z M Y i v s0 : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (e : Hyp PAm H “!!i = !!Y + 1”) (r : Hyp PAm H (CU.remS Z (CU.βmod M Y) s0)) (hc : Hyp PAm H (CU.EvF cg v (Y :> s0 :> W))) : Hyp PAm H (CU.θP (CU.θR cg) (Z :> M :> Y :> W) i v) :=
  CU.θ_introR e r hc

theorem pa_seqP_at {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {ps : Fin p → SyntacticTerm ℒₒᵣ}
    {N m z i : SyntacticTerm ℒₒᵣ} (hs : Hyp T H (CU.seqP θ ps N m z)) (l : Hyp T H “!!i < !!N”) : Hyp T H (∃¹ (CU.θP θ (fun j => Rew.bShift (ps j)) (Rew.bShift i) #0 ⋏ CU.remS (Rew.bShift z) (CU.βmod (Rew.bShift m) (Rew.bShift i)) #0)) :=
  CU.seqP_at θ hs l

theorem pa_θ_exists {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {Z M Y sy c i : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hsy : Hyp 𝗣𝗔 H (CU.remS Z (CU.βmod M Y) sy)) (hc : Hyp 𝗣𝗔 H (CU.EvF cg c (Y :> sy :> W)))
    (l : Hyp 𝗣𝗔 H “!!i < (!!Y + 1) + 1”) : Hyp 𝗣𝗔 H (∃¹ (CU.θP (CU.θR cg) (Rew.bShift Z :> Rew.bShift M :> Rew.bShift Y :> fun j => Rew.bShift (W j)) (Rew.bShift i) #0 ⋏
      CU.leS #0 (Rew.bShift ‘!!Z + !!c’))) :=
  CU.θ_exists hsy hc l

theorem pa_ev_uniq {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} (c : Code k) {y1 y2 : SyntacticTerm ℒₒᵣ} {v1 v2 : Fin k → SyntacticTerm ℒₒᵣ}
    (he : ∀ j, Hyp PAm H “!!(v1 j) = !!(v2 j)”) (h1 : Hyp PAm H (CU.EvF c y1 v1)) (h2 : Hyp PAm H (CU.EvF c y2 v2)) : Hyp PAm H “!!y1 = !!y2” :=
  CU.ev_uniq c he h1 h2

theorem pa_seq_val {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {Z M Y z' m' i u : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 H (CU.seqP (CU.θR cg) (Z :> M :> Y :> W) ‘(!!Y + 1) + 1’ m' z'))
    (lN : Hyp 𝗣𝗔 H “!!i < (!!Y + 1) + 1”) (l : Hyp 𝗣𝗔 H “!!i < !!Y + 1”) (hu : Hyp 𝗣𝗔 H (CU.remS Z (CU.βmod M i) u)) : Hyp 𝗣𝗔 H (CU.remS z' (CU.βmod m' i) u) :=
  CU.seq_val hs lN l hu

theorem pa_seq_top {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {Z M Y z' m' sy c : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 H (CU.seqP (CU.θR cg) (Z :> M :> Y :> W) ‘(!!Y + 1) + 1’ m' z'))
    (hsy : Hyp 𝗣𝗔 H (CU.remS Z (CU.βmod M Y) sy)) (hc : Hyp 𝗣𝗔 H (CU.EvF cg c (Y :> sy :> W))) : Hyp 𝗣𝗔 H (CU.remS z' (CU.βmod m' ‘!!Y + 1’) c) :=
  CU.seq_top hs hsy hc

theorem pa_stepS_intro {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {T : ArithmeticTheory} {cg : Code (n + 2)} {z m t a b : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h0 : Hyp T H (CU.remS z (CU.βmod m t) a)) (h1 : Hyp T H (CU.remS z (CU.βmod m ‘!!t + 1’) b)) (hc : Hyp T H (CU.EvF cg b (t :> a :> w))) : Hyp T H (CU.stepS cg z m t w) :=
  CU.stepS_intro h0 h1 hc

theorem pa_recS_intro {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {T : ArithmeticTheory} {cg : Code (n + 2)} {z m y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp T (H.image Rewriting.shift) (“&0 < !!(Rew.shift y)” 🡒 CU.stepS cg (Rew.shift z) (Rew.shift m) &0 (fun j => Rew.shift (w j)))) : Hyp T H (CU.recS cg z m y w) :=
  CU.recS_intro h

theorem pa_step_transfer {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {Z M Y z' m' i : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 H (CU.seqP (CU.θR cg) (Z :> M :> Y :> W) ‘(!!Y + 1) + 1’ m' z'))
    (l : Hyp 𝗣𝗔 H “!!i < !!Y”) (st : Hyp 𝗣𝗔 H (CU.stepS cg Z M i W)) : Hyp 𝗣𝗔 H (CU.stepS cg z' m' i W) :=
  CU.step_transfer hs l st

theorem pa_PA_inv_new {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} {Z M Y s z' m' sy c : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 H (CU.seqP (CU.θR cg) (Z :> M :> Y :> W) ‘(!!Y + 1) + 1’ m' z'))
    (hr : Hyp 𝗣𝗔 H (CU.remS Z (CU.βmod M ‘0’) s)) (hfv : Hyp 𝗣𝗔 H (CU.EvF cf s W)) (hrec : Hyp 𝗣𝗔 H (CU.recS cg Z M Y W))
    (hsy : Hyp 𝗣𝗔 H (CU.remS Z (CU.βmod M Y) sy)) (hc : Hyp 𝗣𝗔 H (CU.EvF cg c (Y :> sy :> W))) : Hyp 𝗣𝗔 H (CU.invB cf cg ‘!!Y + 1’ W) :=
  CU.PA_inv_new hs hr hfv hrec hsy hc

theorem pa_PA_inv_recode {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} {Z M Y s sy c : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hr : Hyp 𝗣𝗔 H (CU.remS Z (CU.βmod M ‘0’) s)) (hfv : Hyp 𝗣𝗔 H (CU.EvF cf s W)) (hrec : Hyp 𝗣𝗔 H (CU.recS cg Z M Y W))
    (hsy : Hyp 𝗣𝗔 H (CU.remS Z (CU.βmod M Y) sy)) (hc : Hyp 𝗣𝗔 H (CU.EvF cg c (Y :> sy :> W))) : Hyp 𝗣𝗔 H (CU.invB cf cg ‘!!Y + 1’ W) :=
  CU.PA_inv_recode hr hfv hrec hsy hc

theorem pa_PA_inv_step {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hg : CU.TotP cg) {Z M Y s : SyntacticTerm ℒₒᵣ} {W : Fin n → SyntacticTerm ℒₒᵣ}
    (hr : Hyp 𝗣𝗔 H (CU.remS Z (CU.βmod M ‘0’) s)) (hfv : Hyp 𝗣𝗔 H (CU.EvF cf s W)) (hrec : Hyp 𝗣𝗔 H (CU.recS cg Z M Y W)) : Hyp 𝗣𝗔 H (CU.invB cf cg ‘!!Y + 1’ W) :=
  CU.PA_inv_step hg hr hfv hrec

theorem pa_invB_elim {n : ℕ} {cf : Code n} {cg : Code (n + 2)} {y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ}
    (h : Hyp 𝗣𝗔 H (CU.invB cf cg y w))
    (k : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp 𝗣𝗔 H ψ → Hyp 𝗣𝗔 H' (Rewriting.shift (Rewriting.shift (Rewriting.shift ψ)))) →
      Hyp 𝗣𝗔 H' (CU.remS &2 (CU.βmod &1 ‘0’) &0) → Hyp 𝗣𝗔 H' (CU.EvF cf &0 (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) →
      Hyp 𝗣𝗔 H' (CU.recS cg &2 &1 (Rew.shift (Rew.shift (Rew.shift y))) (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) →
      Hyp 𝗣𝗔 H' (Rewriting.shift (Rewriting.shift (Rewriting.shift χ)))) : Hyp 𝗣𝗔 H χ :=
  CU.invB_elim h k

theorem pa_PA_inv_succ {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hg : CU.TotP cg) {y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp 𝗣𝗔 H (CU.invB cf cg y w)) : Hyp 𝗣𝗔 H (CU.invB cf cg ‘!!y + 1’ w) :=
  CU.PA_inv_succ hg h

theorem pa_PA_inv_all {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) (hg : CU.TotP cg) (H : Finset (Proposition ℒₒᵣ))
    (y : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (CU.invB cf cg y w) :=
  CU.PA_inv_all hf hg H y w

theorem pa_recCodeP_of_tot {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) (hg : CU.TotP cg) : CU.RecCodeP cf cg :=
  CU.recCodeP_of_tot hf hg

theorem pa_tot_cPrec' {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) (hg : CU.TotP cg) : CU.TotP (cPrec cf cg) :=
  CU.tot_cPrec' hf hg

theorem pa_tot_Ex_code' : ∀ {n : ℕ} (e : Ex n), CU.TotP e.code :=
  CU.tot_Ex_code' 

theorem pa_tot_cCur' : CU.TotP cCur :=
  CU.tot_cCur' 

theorem pa_tot_cPow' : CU.TotP cPow :=
  CU.tot_cPow' 

theorem pa_tot_cLf' (hL : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ CU.zB cCur v)) : CU.TotP cLf :=
  CU.tot_cLf' hL

theorem pa_tot_cOkSearch' (hL : ∀ (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 H (∃¹ CU.zB cCur v)) : CU.TotP cOkSearch :=
  CU.tot_cOkSearch' hL

theorem pa_θP_def : ∀ {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k : ℕ} (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (i y : Semiterm ℒₒᵣ ℕ k), (CU.θP θ ps i y : Semiformula ℒₒᵣ ℕ k) = Rew.subst (i :> y :> ps) ▹ (Rewriting.emb θ : Semiformula ℒₒᵣ ℕ (p + 1 + 1)) := by
  intros; rfl

theorem pa_ivP_def : ∀ {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k : ℕ} (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m n P z : Semiterm ℒₒᵣ ℕ k), (CU.ivP θ ps N m n P z : Semiformula ℒₒᵣ ℕ k) = “0 < !!P” ⋏ ((∀¹ (“#0 < !!(Rew.bShift n)” 🡒 CU.dvdS (CU.βmod (Rew.bShift m) #0) (Rew.bShift P))) ⋏ ((∀¹ (CU.leS (Rew.bShift n) #0 🡒 (“#0 < !!(Rew.bShift N)” 🡒 CU.coprS (Rew.bShift P) (CU.βmod (Rew.bShift m) #0)))) ⋏ (∀¹ (“#0 < !!(Rew.bShift n)” 🡒 ∃¹ (CU.θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏ CU.remS (Rew.bShift (Rew.bShift z)) (CU.βmod (Rew.bShift (Rew.bShift m)) #1) #0))))) := by
  intros; rfl

theorem pa_indP_def : ∀ {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) (ps : Fin p → SyntacticTerm ℒₒᵣ) (N m : SyntacticTerm ℒₒᵣ), (CU.indP θ ps N m : Semiformula ℒₒᵣ ℕ 1) = CU.leS #0 (Rew.bShift N) 🡒 ∃¹ ∃¹ CU.ivP θ (fun j => (Rew.bShift (Rew.bShift (Rew.bShift (ps j))))) (Rew.bShift (Rew.bShift (Rew.bShift N))) (Rew.bShift (Rew.bShift (Rew.bShift m))) #2 #1 #0 := by
  intros; rfl

theorem pa_seqP_def : ∀ {p : ℕ} (θ : Semisentence ℒₒᵣ (p + 1 + 1)) {k : ℕ} (ps : Fin p → Semiterm ℒₒᵣ ℕ k) (N m z : Semiterm ℒₒᵣ ℕ k), (CU.seqP θ ps N m z : Semiformula ℒₒᵣ ℕ k) = ∀¹ (“#0 < !!(Rew.bShift N)” 🡒 ∃¹ (CU.θP θ (fun j => Rew.bShift (Rew.bShift (ps j))) #1 #0 ⋏ CU.remS (Rew.bShift (Rew.bShift z)) (CU.βmod (Rew.bShift (Rew.bShift m)) #1) #0)) := by
  intros; rfl

theorem pa_EvK_def : ∀ {k : ℕ} {l : ℕ} (c : Code k) (y : Semiterm ℒₒᵣ ℕ l) (v : Fin k → Semiterm ℒₒᵣ ℕ l), (CU.EvK c y v : Semiformula ℒₒᵣ ℕ l) = Rew.bind ![] (y :> v) ▹ codeAux c := by
  intros; rfl

theorem pa_pairS_def : ∀ {l : ℕ} (Z U1 U2 : Semiterm ℒₒᵣ ℕ l), (CU.pairS Z U1 U2 : Semiformula ℒₒᵣ ℕ l) = (“!!U1 < !!U2” ⋏ “!!Z = !!U2 * !!U2 + !!U1”) ⋎ (∼“!!U1 < !!U2” ⋏ “!!Z = (!!U1 * !!U1 + !!U1) + !!U2”) := by
  intros; rfl

theorem pa_recS_def : ∀ {n : ℕ} {l : ℕ} (cg : Code (n + 2)) (z m y : Semiterm ℒₒᵣ ℕ l) (w : Fin n → Semiterm ℒₒᵣ ℕ l), (CU.recS cg z m y w : Semiformula ℒₒᵣ ℕ l) = ∀¹ (“#0 < !!(Rew.bShift y)” 🡒 ∃¹ ∃¹ (CU.remS (Rew.bShift (Rew.bShift (Rew.bShift z))) (CU.βmod (Rew.bShift (Rew.bShift (Rew.bShift m))) #2) #1 ⋏ (CU.remS (Rew.bShift (Rew.bShift (Rew.bShift z))) (CU.βmod (Rew.bShift (Rew.bShift (Rew.bShift m))) ‘#2 + 1’) #0 ⋏ CU.EvK cg #0 (#2 :> #1 :> fun j => Rew.bShift (Rew.bShift (Rew.bShift (w j))))))) := by
  intros; rfl

theorem pa_stepS_def : ∀ {n : ℕ} (cg : Code (n + 2)) (z m t : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ), (CU.stepS cg z m t w : Proposition ℒₒᵣ) = ∃¹ ∃¹ (CU.remS (Rew.bShift (Rew.bShift z)) (CU.βmod (Rew.bShift (Rew.bShift m)) (Rew.bShift (Rew.bShift t))) #1 ⋏ (CU.remS (Rew.bShift (Rew.bShift z)) (CU.βmod (Rew.bShift (Rew.bShift m)) ‘!!(Rew.bShift (Rew.bShift t)) + 1’) #0 ⋏ CU.EvK cg #0 (Rew.bShift (Rew.bShift t) :> #1 :> fun j => Rew.bShift (Rew.bShift (w j))))) := by
  intros; rfl

theorem pa_invB_def : ∀ {n : ℕ} {l : ℕ} (cf : Code n) (cg : Code (n + 2)) (y : Semiterm ℒₒᵣ ℕ l) (w : Fin n → Semiterm ℒₒᵣ ℕ l), (CU.invB cf cg y w : Semiformula ℒₒᵣ ℕ l) = ∃¹ ∃¹ ((∃¹ (CU.remS #2 (CU.βmod #1 ‘0’) #0 ⋏ CU.EvK cf #0 (fun j => Rew.bShift (Rew.bShift (Rew.bShift (w j)))))) ⋏ CU.recS cg #1 #0 (Rew.bShift (Rew.bShift y)) (fun j => Rew.bShift (Rew.bShift (w j)))) := by
  intros; rfl

theorem pa_θR_def : ∀ {n : ℕ} (cg : Code (n + 2)), (CU.θR cg : Semisentence ℒₒᵣ (n + 3 + 1 + 1)) = (“#0 < #4 + 1” ⋏ (∃¹ (“#3 = #0 * ((#1 + 1) * #4 + 1) + #2” ⋏ “#2 < (#1 + 1) * #4 + 1”))) ⋎ (“#0 = #4 + 1” ⋏ (∃¹ ((∃¹ (“#4 = #0 * ((#6 + 1) * #5 + 1) + #1” ⋏ “#1 < (#6 + 1) * #5 + 1”)) ⋏ (Rew.bind ![] (#2 :> #5 :> #0 :> fun j => #(j.addNat 6)) ▹ codeAux cg)))) := by
  intros; rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_pairS_intro1 {H : Finset (Proposition ℒₒᵣ)} {Z U1 U2 : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H “!!U1 < !!U2”) (e : Hyp PAm H “!!Z = !!U2 * !!U2 + !!U1”) : Hyp PAm H (CU.pairS Z U1 U2) :=
  CU.pairS_intro1 l e

theorem pa_pairS_intro2 {H : Finset (Proposition ℒₒᵣ)} {Z U1 U2 : SyntacticTerm ℒₒᵣ} (l : Hyp PAm H (∼“!!U1 < !!U2”)) (e : Hyp PAm H “!!Z = (!!U1 * !!U1 + !!U1) + !!U2”) : Hyp PAm H (CU.pairS Z U1 U2) :=
  CU.pairS_intro2 l e

theorem pa_pairS_ex {H : Finset (Proposition ℒₒᵣ)} {Z U1 U2 : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.pairS Z U1 U2)) : Hyp PAm H (∃¹ ∃¹ CU.pairS (Rew.bShift (Rew.bShift Z)) #1 #0) :=
  CU.pairS_ex h

theorem pa_pairS_succ {H : Finset (Proposition ℒₒᵣ)} {Z a b : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.pairS Z a b)) : Hyp PAm H (∃¹ ∃¹ CU.pairS (Rew.bShift (Rew.bShift ‘!!Z + 1’)) #1 #0) :=
  CU.pairS_succ h

theorem pa_PA_pairS_surj {H : Finset (Proposition ℒₒᵣ)} (Z : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (∃¹ ∃¹ CU.pairS (Rew.bShift (Rew.bShift Z)) #1 #0) :=
  CU.PA_pairS_surj Z

theorem pa_ev_rfind_below {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {T : ArithmeticTheory} {c : Code (k + 1)} {y i : SyntacticTerm ℒₒᵣ} {v : Fin k → SyntacticTerm ℒₒᵣ}
    (h : Hyp T H (CU.EvF (Code.rfind c) y v)) (l : Hyp T H “!!i < !!y”) : Hyp T H (∃¹ (∼“#0 = 0” ⋏ CU.evB c (i :> v))) :=
  CU.ev_rfind_below h l

theorem pa_cG_eq {n : ℕ} (cf : Code n) (cg : Code (n + 2)) : cG cf cg = cMul (CU.cGA cf) (CU.cGB cg) :=
  CU.cG_eq cf cg

theorem pa_G_factors_nz {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} {V : Fin (n + 2) → SyntacticTerm ℒₒᵣ} {a b : SyntacticTerm ℒₒᵣ}
    (hz : Hyp PAm H (CU.EvF (cNot (cG cf cg)) ‘0’ V)) (hA : Hyp PAm H (CU.EvF (CU.cGA cf) a V)) (hB : Hyp PAm H (CU.EvF (CU.cGB cg) b V)) : Hyp PAm H (∼“!!a = 0” ⋏ ∼“!!b = 0”) :=
  CU.G_factors_nz hz hA hB

theorem pa_GA_eq {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {Z y z m s0 fv a : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hp : Hyp PAm H (CU.pairS Z z m)) (hr0 : Hyp PAm H (CU.remS z (CU.βmod m ‘0’) s0)) (hfv : Hyp PAm H (CU.EvF cf fv w))
    (hA : Hyp PAm H (CU.EvF (CU.cGA cf) a (Z :> y :> w))) (ha : Hyp PAm H (∼“!!a = 0”)) : Hyp PAm H “!!s0 = !!fv” :=
  CU.GA_eq hp hr0 hfv hA ha

theorem pa_GB_eq {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {V : Fin (n + 2) → SyntacticTerm ℒₒᵣ} {r b : SyntacticTerm ℒₒᵣ}
    (hB : Hyp PAm H (CU.EvF (CU.cGB cg) b V)) (hb : Hyp PAm H (∼“!!b = 0”)) (hr : Hyp PAm H (CU.EvF (cBad cg).rfind r V)) : Hyp PAm H “!!r = !!(V 1)” :=
  CU.GB_eq hB hb hr

theorem pa_bad_step_eq {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {i Z y z m s0 s1 t x : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (l : Hyp PAm H “!!i < !!y”) (hp : Hyp PAm H (CU.pairS Z z m))
    (hx : Hyp PAm H (CU.EvF (cBad cg) x (i :> Z :> y :> w))) (hxn : Hyp PAm H (∼“!!x = 0”))
    (r0 : Hyp PAm H (CU.remS z (CU.βmod m i) s0)) (r1 : Hyp PAm H (CU.remS z (CU.βmod m ‘!!i + 1’) s1))
    (ht : Hyp PAm H (CU.EvF cg t (i :> s0 :> w))) : Hyp PAm H “!!s1 = !!t” :=
  CU.bad_step_eq l hp hx hxn r0 r1 ht

theorem pa_tot_cGA {n : ℕ} {cf : Code n} (hf : CU.TotP cf) : CU.TotP (CU.cGA cf) :=
  CU.tot_cGA hf

theorem pa_tot_cGB {n : ℕ} {cg : Code (n + 2)} (hg : CU.TotP cg) : CU.TotP (CU.cGB cg) :=
  CU.tot_cGB hg

theorem pa_shift_baseS {n : ℕ} (cf : Code n) (z m : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ) : Rewriting.shift (CU.baseS cf z m w) = CU.baseS cf (Rew.shift z) (Rew.shift m) (fun j => Rew.shift (w j)) :=
  CU.shift_baseS cf z m w

theorem pa_baseS_intro {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {T : ArithmeticTheory} {cf : Code n} {z m s : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hr : Hyp T H (CU.remS z (CU.βmod m ‘0’) s)) (hf : Hyp T H (CU.EvF cf s w)) : Hyp T H (CU.baseS cf z m w) :=
  CU.baseS_intro hr hf

theorem pa_decode_base_core {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) {Z y z m a b : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hz : Hyp 𝗣𝗔 H (CU.EvF (cNot (cG cf cg)) ‘0’ (Z :> y :> w))) (hp : Hyp 𝗣𝗔 H (CU.pairS Z z m))
    (hA : Hyp 𝗣𝗔 H (CU.EvF (CU.cGA cf) a (Z :> y :> w))) (hB : Hyp 𝗣𝗔 H (CU.EvF (CU.cGB cg) b (Z :> y :> w))) : Hyp 𝗣𝗔 H (CU.baseS cf z m w) :=
  CU.decode_base_core hf hz hp hA hB

theorem pa_shift_stepS {n : ℕ} {cg : Code (n + 2)} {z m t : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ} : Rewriting.shift (CU.stepS cg z m t w) = CU.stepS cg (Rew.shift z) (Rew.shift m) (Rew.shift t) (fun j => Rew.shift (w j)) :=
  CU.shift_stepS 

theorem pa_decode_step_core {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} (hg : CU.TotP cg) {Z y z m i : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hp : Hyp 𝗣𝗔 H (CU.pairS Z z m)) (hr : Hyp 𝗣𝗔 H (CU.EvF (cBad cg).rfind y (Z :> y :> w))) (l : Hyp 𝗣𝗔 H “!!i < !!y”) : Hyp 𝗣𝗔 H (CU.stepS cg z m i w) :=
  CU.decode_step_core hg hp hr l

theorem pa_shift_recS {n : ℕ} {cg : Code (n + 2)} {z m y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ} : Rewriting.shift (CU.recS cg z m y w) = CU.recS cg (Rew.shift z) (Rew.shift m) (Rew.shift y) (fun j => Rew.shift (w j)) :=
  CU.shift_recS 

theorem pa_PA_G_decode {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) (hg : CU.TotP cg) {Z y z m : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hz : Hyp 𝗣𝗔 H (CU.EvF (cNot (cG cf cg)) ‘0’ (Z :> y :> w))) (hp : Hyp 𝗣𝗔 H (CU.pairS Z z m)) : Hyp 𝗣𝗔 H (CU.baseS cf z m w ⋏ CU.recS cg z m y w) :=
  CU.PA_G_decode hf hg hz hp

theorem pa_rew_agS {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (z m z' m' i : Semiterm ℒₒᵣ ℕ l) : ω ▹ CU.agS z m z' m' i = CU.agS (ω z) (ω m) (ω z') (ω m') (ω i) :=
  CU.rew_agS ω z m z' m' i

theorem pa_agS_intro {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {z m z' m' i u : SyntacticTerm ℒₒᵣ}
    (h1 : Hyp T H (CU.remS z (CU.βmod m i) u)) (h2 : Hyp T H (CU.remS z' (CU.βmod m' i) u)) : Hyp T H (CU.agS z m z' m' i) :=
  CU.agS_intro h1 h2

theorem pa_stepS_elim {n : ℕ} {T : ArithmeticTheory} {cg : Code (n + 2)} {z m t : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    {χ : Proposition ℒₒᵣ} (h : Hyp T H (CU.stepS cg z m t w))
    (k : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift (Rewriting.shift ψ))) →
      Hyp T H' (CU.remS (Rew.shift (Rew.shift (z))) (CU.βmod (Rew.shift (Rew.shift (m))) (Rew.shift (Rew.shift (t)))) &1) →
      Hyp T H' (CU.remS (Rew.shift (Rew.shift (z))) (CU.βmod (Rew.shift (Rew.shift (m))) ‘!!(Rew.shift (Rew.shift (t))) + 1’) &0) →
      Hyp T H' (CU.EvF cg &0 (Rew.shift (Rew.shift (t)) :> &1 :> fun j => Rew.shift (Rew.shift (w j)))) → Hyp T H' (Rewriting.shift (Rewriting.shift χ))) : Hyp T H χ :=
  CU.stepS_elim h k

theorem pa_agree_step {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {z m z' m' i : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hs : Hyp PAm H (CU.stepS cg z m i w)) (hs' : Hyp PAm H (CU.stepS cg z' m' i w)) (ha : Hyp PAm H (CU.agS z m z' m' i)) : Hyp PAm H (CU.agS z m z' m' ‘!!i + 1’) :=
  CU.agree_step hs hs' ha

theorem pa_agree_base {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {z m z' m' : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hb : Hyp 𝗣𝗔 H (CU.baseS cf z m w)) (hb' : Hyp 𝗣𝗔 H (CU.baseS cf z' m' w)) : Hyp 𝗣𝗔 H (CU.agS z m z' m' ‘0’) :=
  CU.agree_base hb hb'

theorem pa_PA_agree {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} {z m z' m' y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hb : Hyp 𝗣𝗔 H (CU.baseS cf z m w)) (hb' : Hyp 𝗣𝗔 H (CU.baseS cf z' m' w))
    (hr : Hyp 𝗣𝗔 H (CU.recS cg z m y w)) (hr' : Hyp 𝗣𝗔 H (CU.recS cg z' m' y w)) : Hyp 𝗣𝗔 H (∀¹ (“#0 < !!(Rew.bShift y) + 1” 🡒 CU.agS (Rew.bShift z) (Rew.bShift m) (Rew.bShift z') (Rew.bShift m') #0)) :=
  CU.PA_agree hb hb' hr hr'

theorem pa_cPrec_val {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} {Z z m y r a : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (hR : Hyp PAm H (CU.EvF (cNot (cG cf cg)).rfind Z (y :> w))) (hp : Hyp PAm H (CU.pairS Z z m))
    (hr : Hyp PAm H (CU.remS z (CU.βmod m y) r)) (ha : Hyp PAm H (CU.EvF (cPrec cf cg) a (y :> w))) : Hyp PAm H (CU.remS z (CU.βmod m y) a) :=
  CU.cPrec_val hR hp hr ha

theorem pa_PA_cPrec_char {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) (hg : CU.TotP cg) {a y : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (CU.EvF (cPrec cf cg) a (y :> w)))
    (k : ∀ {H' : Finset (Proposition ℒₒᵣ)}, (∀ {ψ}, Hyp 𝗣𝗔 H ψ → Hyp 𝗣𝗔 H' (Rewriting.shift (Rewriting.shift (Rewriting.shift ψ)))) →
      Hyp 𝗣𝗔 H' (CU.baseS cf &1 &0 (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) → Hyp 𝗣𝗔 H' (CU.recS cg &1 &0 (Rew.shift (Rew.shift (Rew.shift (y)))) (fun j => Rew.shift (Rew.shift (Rew.shift (w j))))) →
      Hyp 𝗣𝗔 H' (CU.remS &1 (CU.βmod &0 (Rew.shift (Rew.shift (Rew.shift (y))))) (Rew.shift (Rew.shift (Rew.shift (a))))) → Hyp 𝗣𝗔 H' (Rewriting.shift (Rewriting.shift (Rewriting.shift χ)))) : Hyp 𝗣𝗔 H χ :=
  CU.PA_cPrec_char hf hg ha k

theorem pa_recS_weak {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cg : Code (n + 2)} {z m y : SyntacticTerm ℒₒᵣ} {w : Fin n → SyntacticTerm ℒₒᵣ}
    (h : Hyp 𝗣𝗔 H (CU.recS cg z m ‘!!y + 1’ w)) : Hyp 𝗣𝗔 H (CU.recS cg z m y w) :=
  CU.recS_weak h

theorem pa_ev_cPrec_zero {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) (hg : CU.TotP cg) {a : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (CU.EvF (cPrec cf cg) a (‘0’ :> w))) : Hyp 𝗣𝗔 H (CU.EvF cf a w) :=
  CU.ev_cPrec_zero hf hg ha

theorem pa_ev_cPrec_succ {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {cf : Code n} {cg : Code (n + 2)} (hf : CU.TotP cf) (hg : CU.TotP cg) {a b y : SyntacticTerm ℒₒᵣ}
    {w : Fin n → SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (CU.EvF (cPrec cf cg) a (y :> w)))
    (hb : Hyp 𝗣𝗔 H (CU.EvF (cPrec cf cg) b (‘!!y + 1’ :> w))) : Hyp 𝗣𝗔 H (CU.EvF cg b (y :> a :> w)) :=
  CU.ev_cPrec_succ hf hg ha hb

theorem pa_cGA_def : ∀ {n : ℕ} (cf : Code n), (CU.cGA cf : Code (n + 2)) = cEq (cBeta (Code.proj 0) (Code.zero _)) (cf.comp fun j => Code.proj j.succ.succ) := by
  intros; rfl

theorem pa_cGB_def : ∀ {n : ℕ} (cg : Code (n + 2)), (CU.cGB cg : Code (n + 2)) = cEq (cBad cg).rfind (Code.proj 1) := by
  intros; rfl

theorem pa_baseS_def : ∀ {n : ℕ} (cf : Code n) (z m : SyntacticTerm ℒₒᵣ) (w : Fin n → SyntacticTerm ℒₒᵣ), (CU.baseS cf z m w : Proposition ℒₒᵣ) = ∃¹ (CU.remS (Rew.bShift z) (CU.βmod (Rew.bShift m) ‘0’) #0 ⋏ CU.EvK cf #0 (fun j => Rew.bShift (w j))) := by
  intros; rfl

theorem pa_agS_def : ∀ {l : ℕ} (z m z' m' i : Semiterm ℒₒᵣ ℕ l), (CU.agS z m z' m' i : Semiformula ℒₒᵣ ℕ l) = ∃¹ (CU.remS (Rew.bShift z) (CU.βmod (Rew.bShift m) (Rew.bShift i)) #0 ⋏ CU.remS (Rew.bShift z') (CU.βmod (Rew.bShift m') (Rew.bShift i)) #0) := by
  intros; rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_pair_snd_le {H : Finset (Proposition ℒₒᵣ)} {Z U1 U2 : SyntacticTerm ℒₒᵣ} (hp : Hyp PAm H (CU.pairS Z U1 U2)) : Hyp PAm H (CU.le U2 Z) :=
  CU.pair_snd_le hp

theorem pa_le_add_right {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (v : SyntacticTerm ℒₒᵣ) (h : Hyp PAm H (CU.le a b)) : Hyp PAm H (CU.le ‘!!a + !!v’ ‘!!b + !!v’) :=
  CU.le_add_right v h

theorem pa_tot_cStepTail : CU.TotP (cUnpair2 (cSub (Code.proj 1 : Code 3) (Code.one 3))) :=
  CU.tot_cStepTail 

theorem pa_step_zero {H : Finset (Proposition ℒₒᵣ)} {i d : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (hd : Hyp 𝗣𝗔 H (CU.EvF CU.cSt d (i :> ‘0’ :> w))) : Hyp 𝗣𝗔 H “!!d = 0” :=
  CU.step_zero hd

theorem pa_step_lt {H : Finset (Proposition ℒₒᵣ)} {i c d : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (hd : Hyp 𝗣𝗔 H (CU.EvF CU.cSt d (i :> c :> w))) (hc : Hyp 𝗣𝗔 H “0 < !!c”) : Hyp 𝗣𝗔 H “!!d < !!c” :=
  CU.step_lt hd hc

theorem pa_tot_cSt : CU.TotP CU.cSt :=
  CU.tot_cSt 

theorem pa_shift_curI (t : SyntacticTerm ℒₒᵣ) (w : Fin 1 → SyntacticTerm ℒₒᵣ) : Rewriting.shift (CU.curI t w) = CU.curI (Rew.shift t) (fun j => Rew.shift (w j)) :=
  CU.shift_curI t w

theorem pa_curI_intro {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {t c : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (h1 : Hyp T H (CU.EvF cCur c (t :> w))) (h2 : Hyp T H (“!!c = 0” ⋎ CU.le ‘!!c + !!t’ (w 0))) : Hyp T H (CU.curI t w) :=
  CU.curI_intro h1 h2

theorem pa_cur_base {H : Finset (Proposition ℒₒᵣ)} {w : Fin 1 → SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (CU.curI ‘0’ w) :=
  CU.cur_base 

theorem pa_cur_step {H : Finset (Proposition ℒₒᵣ)} {t : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ} (ih : Hyp 𝗣𝗔 H (CU.curI t w)) : Hyp 𝗣𝗔 H (CU.curI ‘!!t + 1’ w) :=
  CU.cur_step ih

theorem pa_curφ_subst (v : Fin 1 → SyntacticTerm ℒₒᵣ) (t : SyntacticTerm ℒₒᵣ) : (CU.curφ v)/[t] = CU.curI t v :=
  CU.curφ_subst v t

theorem pa_PA_cur_zero (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (∃¹ CU.zB cCur v) :=
  CU.PA_cur_zero H v

theorem pa_tot_cLf'' : CU.TotP cLf :=
  CU.tot_cLf'' 

theorem pa_tot_cOkSearch'' : CU.TotP cOkSearch :=
  CU.tot_cOkSearch'' 

theorem pa_tot_cConst' {k : ℕ} : ∀ m : ℕ, CU.TotP (cConst k m) :=
  CU.tot_cConst' 

theorem pa_PA_okSearch_zero (H : Finset (Proposition ℒₒᵣ)) (v : Fin 1 → SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (∃¹ CU.zB cOkSearch v) :=
  CU.PA_okSearch_zero H v

theorem pa_tot_cInputLen' : CU.TotP cInputLen :=
  CU.tot_cInputLen' 

theorem pa_tot_c_poly' : CU.TotP c_poly :=
  CU.tot_c_poly' 

theorem pa_PA_PowE_zero {H : Finset (Proposition ℒₒᵣ)} {a : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (ha : Hyp 𝗣𝗔 H (CU.EvF Ex.PowE.code a (‘0’ :> w))) : Hyp 𝗣𝗔 H “!!a = 1” :=
  CU.PA_PowE_zero ha

theorem pa_PA_PowE_succ {H : Finset (Proposition ℒₒᵣ)} {k a c : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (ha : Hyp 𝗣𝗔 H (CU.EvF Ex.PowE.code a (k :> w))) (hc : Hyp 𝗣𝗔 H (CU.EvF Ex.PowE.code c (‘!!k + 1’ :> w))) : Hyp 𝗣𝗔 H “!!c = !!a * !!(w 0)” :=
  CU.PA_PowE_succ ha hc

theorem pa_PA_CntE_zero {H : Finset (Proposition ℒₒᵣ)} {a : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (ha : Hyp 𝗣𝗔 H (CU.EvF Ex.CntE.code a (‘0’ :> w))) : Hyp 𝗣𝗔 H “!!a = 0” :=
  CU.PA_CntE_zero ha

theorem pa_PA_CntE_succ {H : Finset (Proposition ℒₒᵣ)} {m a c d : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ}
    (ha : Hyp 𝗣𝗔 H (CU.EvF Ex.CntE.code a (m :> w))) (hc : Hyp 𝗣𝗔 H (CU.EvF Ex.CntE.code c (‘!!m + 1’ :> w)))
    (hd : Hyp 𝗣𝗔 H (CU.EvF (Ex.nth (Ex.var 2) (Ex.var 0) : Ex 3).code d (m :> a :> w))) : Hyp 𝗣𝗔 H “!!c = !!a + !!d” :=
  CU.PA_CntE_succ ha hc hd

theorem pa_cSt_def : (CU.cSt : Code 3) = cStep (Code.proj 1) := by
  intros; rfl

theorem pa_curI_def : ∀ (t : SyntacticTerm ℒₒᵣ) (w : Fin 1 → SyntacticTerm ℒₒᵣ), (CU.curI t w : Proposition ℒₒᵣ) = ∃¹ (CU.EvK cCur #0 (Rew.bShift t :> fun j => Rew.bShift (w j)) ⋏ (“#0 = 0” ⋎ (“#0 + !!(Rew.bShift t) = !!(Rew.bShift (w 0))” ⋎ “#0 + !!(Rew.bShift t) < !!(Rew.bShift (w 0))”))) := by
  intros; rfl

theorem pa_curφ_def : ∀ (v : Fin 1 → SyntacticTerm ℒₒᵣ), (CU.curφ v : Semiformula ℒₒᵣ ℕ 1) = ∃¹ (CU.EvK cCur #0 (#1 :> fun j => Rew.bShift (Rew.bShift (v j))) ⋏ (“#0 = 0” ⋎ (“#0 + #1 = !!(Rew.bShift (Rew.bShift (v 0)))” ⋎ “#0 + #1 < !!(Rew.bShift (Rew.bShift (v 0)))”))) := by
  intros; rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_ev_tl_cons {H : Finset (Proposition ℒₒᵣ)} {Z b l x : SyntacticTerm ℒₒᵣ} (hp : Hyp PAm H (CU.pairS Z b l)) (hx : Hyp PAm H “!!x = !!Z + 1”) : Hyp PAm H (CU.EvF CU.cTl l ![x]) :=
  CU.ev_tl_cons hp hx

theorem pa_ev_hd_cons {H : Finset (Proposition ℒₒᵣ)} {Z b l x : SyntacticTerm ℒₒᵣ} (hp : Hyp PAm H (CU.pairS Z b l)) (hx : Hyp PAm H “!!x = !!Z + 1”) : Hyp PAm H (CU.EvF CU.cHd b ![x]) :=
  CU.ev_hd_cons hp hx

theorem pa_drop_zero {H : Finset (Proposition ℒₒᵣ)} {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (CU.EvF CU.cDr x (‘0’ :> ![x])) :=
  CU.drop_zero 

theorem pa_drop_succ {H : Finset (Proposition ℒₒᵣ)} {i a t x : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (CU.EvF CU.cDr a (i :> ![x]))) (ht : Hyp 𝗣𝗔 H (CU.EvF CU.cTl t ![a])) : Hyp 𝗣𝗔 H (CU.EvF CU.cDr t (‘!!i + 1’ :> ![x])) :=
  CU.drop_succ ha ht

theorem pa_PA_drop_cons {H : Finset (Proposition ℒₒᵣ)} {Z b x x' : SyntacticTerm ℒₒᵣ} (hp : Hyp 𝗣𝗔 H (CU.pairS Z b x)) (hx : Hyp 𝗣𝗔 H “!!x' = !!Z + 1”) : Hyp 𝗣𝗔 H (∀¹ CU.dcS (Rew.bShift x) (Rew.bShift x') #0) :=
  CU.PA_drop_cons hp hx

theorem pa_dcS_intro {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {x x' i d : SyntacticTerm ℒₒᵣ}
    (h1 : Hyp T H (CU.EvF CU.cDr d (i :> ![x]))) (h2 : Hyp T H (CU.EvF CU.cDr d (‘!!i + 1’ :> ![x']))) : Hyp T H (CU.dcS x x' i) :=
  CU.dcS_intro h1 h2

theorem pa_dfS_intro {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {x e i d : SyntacticTerm ℒₒᵣ} (h1 : Hyp T H (CU.EvF CU.cDr d (i :> ![x])))
    (h2 : Hyp T H “0 < !!d”) (h3 : Hyp T H (CU.brS e i d)) : Hyp T H (CU.dfS x e i) :=
  CU.dfS_intro h1 h2 h3

theorem pa_factsS_intro {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {x e k : SyntacticTerm ℒₒᵣ}
    (hall : Hyp T (H.image Rewriting.shift) (“&0 < !!(Rew.shift e) + !!(Rew.shift k)” 🡒 CU.dfS (Rew.shift x) (Rew.shift e) &0))
    (hend : Hyp T H (CU.EvF CU.cDr ‘0’ (‘!!e + !!k’ :> ![x]))) : Hyp T H (CU.factsS x e k) :=
  CU.factsS_intro hall hend

theorem pa_factsS_at {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {x e k i : SyntacticTerm ℒₒᵣ} (h : Hyp T H (CU.factsS x e k)) (l : Hyp T H “!!i < !!e + !!k”) : Hyp T H (CU.dfS x e i) :=
  CU.factsS_at h l

theorem pa_factsS_end {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {x e k : SyntacticTerm ℒₒᵣ} (h : Hyp T H (CU.factsS x e k)) : Hyp T H (CU.EvF CU.cDr ‘0’ (‘!!e + !!k’ :> ![x])) :=
  CU.factsS_end h

theorem pa_facts_nil {H : Finset (Proposition ℒₒᵣ)}  : Hyp 𝗣𝗔 H (CU.factsS ‘0’ ‘0’ ‘0’) :=
  CU.facts_nil 

theorem pa_facts_cons1 {H : Finset (Proposition ℒₒᵣ)} {x e k Z x' : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) (hp : Hyp 𝗣𝗔 H (CU.pairS Z ‘1’ x))
    (hx : Hyp 𝗣𝗔 H “!!x' = !!Z + 1”) : Hyp 𝗣𝗔 H (CU.factsS x' ‘!!e + 1’ k) :=
  CU.facts_cons1 hf hp hx

theorem pa_facts_cons0 {H : Finset (Proposition ℒₒᵣ)} {x k Z x' : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x ‘0’ k)) (hp : Hyp 𝗣𝗔 H (CU.pairS Z ‘0’ x))
    (hx : Hyp 𝗣𝗔 H “!!x' = !!Z + 1”) : Hyp 𝗣𝗔 H (CU.factsS x' ‘0’ ‘!!k + 1’) :=
  CU.facts_cons0 hf hp hx

theorem pa_exF_intro {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {x e k : SyntacticTerm ℒₒᵣ} (h : Hyp T H (CU.factsS x e k)) : Hyp T H (CU.exF e k) :=
  CU.exF_intro h

theorem pa_PA_exF_zero_all {H : Finset (Proposition ℒₒᵣ)}  : Hyp 𝗣𝗔 H (∀¹ CU.exF ‘0’ #0) :=
  CU.PA_exF_zero_all 

theorem pa_PA_exF_all {H : Finset (Proposition ℒₒᵣ)} (k : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (∀¹ CU.exF #0 (Rew.bShift k)) :=
  CU.PA_exF_all k

theorem pa_PA_exF_all2 {H : Finset (Proposition ℒₒᵣ)}  : Hyp 𝗣𝗔 H (∀¹ ∀¹ CU.exF #0 #1) :=
  CU.PA_exF_all2 

theorem pa_ev_nth3 {H : Finset (Proposition ℒₒᵣ)} {m a x dd b : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (CU.EvF CU.cDr dd (m :> ![x]))) (h2 : Hyp PAm H (CU.EvF CU.cHd b ![dd])) : Hyp PAm H (CU.EvF (Ex.nth (Ex.var 2) (Ex.var 0) : Ex 3).code b (m :> a :> ![x])) :=
  CU.ev_nth3 h1 h2

theorem pa_cnt_core {H : Finset (Proposition ℒₒᵣ)} {x e k i a c : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) (l : Hyp 𝗣𝗔 H “!!i < !!e + !!k”)
    (ha : Hyp 𝗣𝗔 H (CU.EvF CU.cCnt a (i :> ![x]))) (hc : Hyp 𝗣𝗔 H (CU.EvF CU.cCnt c (‘!!i + 1’ :> ![x]))) : Hyp 𝗣𝗔 H (CU.cvB e i a c) :=
  CU.cnt_core hf l ha hc

theorem pa_cnt_in {H : Finset (Proposition ℒₒᵣ)} {x e k i a c : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) (l0 : Hyp 𝗣𝗔 H “!!i < !!e”)
    (ha : Hyp 𝗣𝗔 H (CU.EvF CU.cCnt a (i :> ![x]))) (hc : Hyp 𝗣𝗔 H (CU.EvF CU.cCnt c (‘!!i + 1’ :> ![x]))) : Hyp 𝗣𝗔 H “!!c = !!a + 1” :=
  CU.cnt_in hf l0 ha hc

theorem pa_cnt_out {H : Finset (Proposition ℒₒᵣ)} {x e k i a c : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) (l0 : Hyp 𝗣𝗔 H (∼“!!i < !!e”))
    (l : Hyp 𝗣𝗔 H “!!i < !!e + !!k”)
    (ha : Hyp 𝗣𝗔 H (CU.EvF CU.cCnt a (i :> ![x]))) (hc : Hyp 𝗣𝗔 H (CU.EvF CU.cCnt c (‘!!i + 1’ :> ![x]))) : Hyp 𝗣𝗔 H “!!c = !!a” :=
  CU.cnt_out hf l0 l ha hc

theorem pa_cnt_zero {H : Finset (Proposition ℒₒᵣ)} {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (CU.EvF CU.cCnt ‘0’ (‘0’ :> ![x])) :=
  CU.cnt_zero 

theorem pa_cnt_phase1 {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (∀¹ CU.c1S (Rew.bShift x) (Rew.bShift e) #0) :=
  CU.cnt_phase1 hf

theorem pa_cnt_phase2 {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (∀¹ CU.c2S (Rew.bShift x) (Rew.bShift e) (Rew.bShift k) #0) :=
  CU.cnt_phase2 hf

theorem pa_PA_cnt_facts {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.EvF CU.cCnt e (‘!!e + !!k’ :> ![x])) :=
  CU.PA_cnt_facts hf

theorem pa_PA_cnt_val {H : Finset (Proposition ℒₒᵣ)} {x e k c : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) (hc : Hyp 𝗣𝗔 H (CU.EvF CU.cCnt c (‘!!e + !!k’ :> ![x]))) : Hyp 𝗣𝗔 H “!!c = !!e” :=
  CU.PA_cnt_val hf hc

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_tl_lt {H : Finset (Proposition ℒₒᵣ)} {d t : SyntacticTerm ℒₒᵣ} (hp : Hyp 𝗣𝗔 H “0 < !!d”) (ht : Hyp 𝗣𝗔 H (CU.EvF CU.cTl t ![d])) : Hyp 𝗣𝗔 H “!!t < !!d” :=
  CU.tl_lt hp ht

theorem pa_ev_Bp {H : Finset (Proposition ℒₒᵣ)} {i a x d : SyntacticTerm ℒₒᵣ} (h : Hyp PAm H (CU.EvF CU.cDr d (i :> ![x]))) : Hyp PAm H (CU.EvF CU.cBp d (i :> a :> ![x])) :=
  CU.ev_Bp h

theorem pa_bg_keep {H : Finset (Proposition ℒₒᵣ)} {i a x : SyntacticTerm ℒₒᵣ} (he : Hyp 𝗣𝗔 H (∼“!!a = !!i”)) : Hyp 𝗣𝗔 H (CU.EvF CU.cBg a (i :> a :> ![x])) :=
  CU.bg_keep he

theorem pa_bg_step {H : Finset (Proposition ℒₒᵣ)} {i a x d : SyntacticTerm ℒₒᵣ} (he : Hyp 𝗣𝗔 H “!!a = !!i”) (hd : Hyp 𝗣𝗔 H (CU.EvF CU.cDr d (i :> ![x])))
    (hp : Hyp 𝗣𝗔 H “0 < !!d”) : Hyp 𝗣𝗔 H (CU.EvF CU.cBg ‘!!i + 1’ (i :> a :> ![x])) :=
  CU.bg_step he hd hp

theorem pa_bg_stop {H : Finset (Proposition ℒₒᵣ)} {i a x : SyntacticTerm ℒₒᵣ} (he : Hyp 𝗣𝗔 H “!!a = !!i”) (hd : Hyp 𝗣𝗔 H (CU.EvF CU.cDr ‘0’ (i :> ![x]))) : Hyp 𝗣𝗔 H (CU.EvF CU.cBg i (i :> a :> ![x])) :=
  CU.bg_stop he hd

theorem pa_bm_zero {H : Finset (Proposition ℒₒᵣ)} {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (CU.EvF CU.cBm ‘0’ (‘0’ :> ![x])) :=
  CU.bm_zero 

theorem pa_bm_succ {H : Finset (Proposition ℒₒᵣ)} {i a c x : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (CU.EvF CU.cBm a (i :> ![x]))) (hc : Hyp 𝗣𝗔 H (CU.EvF CU.cBm c (‘!!i + 1’ :> ![x]))) : Hyp 𝗣𝗔 H (CU.EvF CU.cBg c (i :> a :> ![x])) :=
  CU.bm_succ ha hc

theorem pa_dbS_intro {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {x i d : SyntacticTerm ℒₒᵣ} (h1 : Hyp T H (CU.EvF CU.cDr d (i :> ![x])))
    (h2 : Hyp T H (CU.le ‘!!d + !!i’ x)) : Hyp T H (CU.dbS x i) :=
  CU.dbS_intro h1 h2

theorem pa_bd_phase {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (∀¹ CU.bdS (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0) :=
  CU.bd_phase hf

theorem pa_PA_len_bound {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.le ‘!!e + !!k’ x) :=
  CU.PA_len_bound hf

theorem pa_bm_phase1 {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (∀¹ CU.b1S (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0) :=
  CU.bm_phase1 hf

theorem pa_bm_phase2 {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.EvF CU.cBm ‘!!e + !!k’ (‘(!!e + !!k) + 1’ :> ![x])) :=
  CU.bm_phase2 hf

theorem pa_ne_succ_add {H : Finset (Proposition ℒₒᵣ)} (s j : SyntacticTerm ℒₒᵣ) : Hyp PAm H (∼“!!s = (!!s + 1) + !!j”) :=
  CU.ne_succ_add s j

theorem pa_bm_phase3 {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (∀¹ CU.b3S (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0) :=
  CU.bm_phase3 hf

theorem pa_bm_at_j {G : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (j : SyntacticTerm ℒₒᵣ)
    (hall : Hyp 𝗣𝗔 G (∀¹ CU.b3S (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0))
    (q : Hyp 𝗣𝗔 G “((!!e + !!k) + 1) + !!j = !!x + 1”) : Hyp 𝗣𝗔 G (CU.EvF CU.cBm ‘!!e + !!k’ (‘!!x + 1’ :> ![x])) :=
  CU.bm_at_j j hall q

theorem pa_bm_at_len {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.EvF CU.cBm ‘!!e + !!k’ (‘!!x + 1’ :> ![x])) :=
  CU.bm_at_len hf

theorem pa_PA_len_facts {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.EvF Ex.LenE.code ‘!!e + !!k’ ![x]) :=
  CU.PA_len_facts hf

theorem pa_PA_cntL_facts {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.EvF CU.cCntL e ![x]) :=
  CU.PA_cntL_facts hf

theorem pa_PA_lmc_facts {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.EvF CU.cLmC k (e :> ![x])) :=
  CU.PA_lmc_facts hf

theorem pa_encF_of_facts {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.encF x e k) :=
  CU.encF_of_facts hf

theorem pa_PA_exEnc {H : Finset (Proposition ℒₒᵣ)} (e k : SyntacticTerm ℒₒᵣ) : Hyp 𝗣𝗔 H (CU.exEnc e k) :=
  CU.PA_exEnc e k

theorem pa_PA_exEnc_all2 {H : Finset (Proposition ℒₒᵣ)}  : Hyp 𝗣𝗔 H (∀¹ ∀¹ CU.exEnc #0 #1) :=
  CU.PA_exEnc_all2 

theorem pa_cTl_def : (CU.cTl : Code 1) = Ex.TlE.code := by
  intros; rfl

theorem pa_cHd_def : (CU.cHd : Code 1) = Ex.HdE.code := by
  intros; rfl

theorem pa_cDr_def : (CU.cDr : Code 2) = Ex.RecDropE.code := by
  intros; rfl

theorem pa_cDrG_def : (CU.cDrG : Code 3) = (Ex.tl (Ex.var 1) : Ex 3).code := by
  intros; rfl

theorem pa_dcS_def : ∀ {l : ℕ} (x x' i : Semiterm ℒₒᵣ ℕ l), (CU.dcS x x' i : Semiformula ℒₒᵣ ℕ l) = ∃¹ (CU.EvK CU.cDr #0 (Rew.bShift i :> ![Rew.bShift x]) ⋏ CU.EvK CU.cDr #0 (‘!!(Rew.bShift i) + 1’ :> ![Rew.bShift x'])) := by
  intros; rfl

theorem pa_brS_def : ∀ {l : ℕ} (e i d : Semiterm ℒₒᵣ ℕ l), (CU.brS e i d : Semiformula ℒₒᵣ ℕ l) = (“!!i < !!e” ⋏ CU.EvK CU.cHd ‘1’ ![d]) ⋎ (∼“!!i < !!e” ⋏ CU.EvK CU.cHd ‘0’ ![d]) := by
  intros; rfl

theorem pa_dfS_def : ∀ {l : ℕ} (x e i : Semiterm ℒₒᵣ ℕ l), (CU.dfS x e i : Semiformula ℒₒᵣ ℕ l) = ∃¹ (CU.EvK CU.cDr #0 (Rew.bShift i :> ![Rew.bShift x]) ⋏ (“0 < #0” ⋏ CU.brS (Rew.bShift e) (Rew.bShift i) #0)) := by
  intros; rfl

theorem pa_factsS_def : ∀ {l : ℕ} (x e k : Semiterm ℒₒᵣ ℕ l), (CU.factsS x e k : Semiformula ℒₒᵣ ℕ l) = (∀¹ (“#0 < !!(Rew.bShift e) + !!(Rew.bShift k)” 🡒 CU.dfS (Rew.bShift x) (Rew.bShift e) #0)) ⋏ CU.EvK CU.cDr ‘0’ (‘!!e + !!k’ :> ![x]) := by
  intros; rfl

theorem pa_exF_def : ∀ {l : ℕ} (e k : Semiterm ℒₒᵣ ℕ l), (CU.exF e k : Semiformula ℒₒᵣ ℕ l) = ∃¹ CU.factsS #0 (Rew.bShift e) (Rew.bShift k) := by
  intros; rfl

theorem pa_cCnt_def : (CU.cCnt : Code 2) = Ex.CntE.code := by
  intros; rfl

theorem pa_cvB_def : ∀ (e i a c : SyntacticTerm ℒₒᵣ), (CU.cvB e i a c : Proposition ℒₒᵣ) = (“!!i < !!e” ⋏ “!!c = !!a + 1”) ⋎ (∼“!!i < !!e” ⋏ “!!c = !!a + 0”) := by
  intros; rfl

theorem pa_c1S_def : ∀ {l : ℕ} (x e n : Semiterm ℒₒᵣ ℕ l), (CU.c1S x e n : Semiformula ℒₒᵣ ℕ l) = “!!n < !!e + 1” 🡒 CU.EvK CU.cCnt n (n :> ![x]) := by
  intros; rfl

theorem pa_c2S_def : ∀ {l : ℕ} (x e k j : Semiterm ℒₒᵣ ℕ l), (CU.c2S x e k j : Semiformula ℒₒᵣ ℕ l) = “!!j < !!k + 1” 🡒 CU.EvK CU.cCnt e (‘!!e + !!j’ :> ![x]) := by
  intros; rfl

theorem pa_cBm_def : (CU.cBm : Code 2) = (Ex.BminE (Ex.drop (Ex.var 1) (Ex.var 0)) : Ex 2).code := by
  intros; rfl

theorem pa_cBp_def : (CU.cBp : Code 3) = (Ex.subst0 (Ex.drop (Ex.var 1) (Ex.var 0) : Ex 2) (Ex.var 0) (fun j => Ex.var j.succ.succ) : Ex 3).code := by
  intros; rfl

theorem pa_cBi_def : (CU.cBi : Code 3) = (Ex.ifz (Ex.subst0 (Ex.drop (Ex.var 1) (Ex.var 0) : Ex 2) (Ex.var 0) (fun j => Ex.var j.succ.succ)) (Ex.var 0) (Ex.add (Ex.var 0) Ex.one) : Ex 3).code := by
  intros; rfl

theorem pa_cBg_def : (CU.cBg : Code 3) = (Ex.ifz (Ex.eq (Ex.var 1) (Ex.var 0)) (Ex.var 1) (Ex.ifz (Ex.subst0 (Ex.drop (Ex.var 1) (Ex.var 0) : Ex 2) (Ex.var 0) (fun j => Ex.var j.succ.succ)) (Ex.var 0) (Ex.add (Ex.var 0) Ex.one)) : Ex 3).code := by
  intros; rfl

theorem pa_leF_def : ∀ {l : ℕ} (a b : Semiterm ℒₒᵣ ℕ l), (CU.leF a b : Semiformula ℒₒᵣ ℕ l) = “!!a = !!b” ⋎ “!!a < !!b” := by
  intros; rfl

theorem pa_dbS_def : ∀ {l : ℕ} (x i : Semiterm ℒₒᵣ ℕ l), (CU.dbS x i : Semiformula ℒₒᵣ ℕ l) = ∃¹ (CU.EvK CU.cDr #0 (Rew.bShift i :> ![Rew.bShift x]) ⋏ CU.leF ‘#0 + !!(Rew.bShift i)’ (Rew.bShift x)) := by
  intros; rfl

theorem pa_bdS_def : ∀ {l : ℕ} (x s i : Semiterm ℒₒᵣ ℕ l), (CU.bdS x s i : Semiformula ℒₒᵣ ℕ l) = “!!i < !!s + 1” 🡒 CU.dbS x i := by
  intros; rfl

theorem pa_b1S_def : ∀ {l : ℕ} (x s n : Semiterm ℒₒᵣ ℕ l), (CU.b1S x s n : Semiformula ℒₒᵣ ℕ l) = “!!n < !!s + 1” 🡒 CU.EvK CU.cBm n (n :> ![x]) := by
  intros; rfl

theorem pa_b3S_def : ∀ {l : ℕ} (x s j : Semiterm ℒₒᵣ ℕ l), (CU.b3S x s j : Semiformula ℒₒᵣ ℕ l) = CU.EvK CU.cBm s (‘(!!s + 1) + !!j’ :> ![x]) := by
  intros; rfl

theorem pa_cLenX_def : (CU.cLenX : Code 1) = Ex.LenE.code := by
  intros; rfl

theorem pa_cCntL_def : (CU.cCntL : Code 1) = (Ex.app2 Ex.CntE (Ex.len (Ex.var 0)) (Ex.var 0) : Ex 1).code := by
  intros; rfl

theorem pa_cLmC_def : (CU.cLmC : Code 2) = (Ex.sub (Ex.len (Ex.var 1)) (Ex.var 0) : Ex 2).code := by
  intros; rfl

theorem pa_encF_def : ∀ {l : ℕ} (x e k : Semiterm ℒₒᵣ ℕ l), (CU.encF x e k : Semiformula ℒₒᵣ ℕ l) = CU.factsS x e k ⋏ (CU.EvK CU.cLenX ‘!!e + !!k’ ![x] ⋏ (CU.EvK CU.cCntL e ![x] ⋏ CU.EvK CU.cLmC k (e :> ![x]))) := by
  intros; rfl

theorem pa_exEnc_def : ∀ {l : ℕ} (e k : Semiterm ℒₒᵣ ℕ l), (CU.exEnc e k : Semiformula ℒₒᵣ ℕ l) = ∃¹ CU.encF #0 (Rew.bShift e) (Rew.bShift k) := by
  intros; rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_mul_0l {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (q : Hyp CU.PAm H “!!a = 0”) : Hyp CU.PAm H “0 = !!a * !!b” :=
  CU.mul_0l q

theorem pa_mul_0r {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (q : Hyp CU.PAm H “!!b = 0”) : Hyp CU.PAm H “0 = !!a * !!b” :=
  CU.mul_0r q

theorem pa_mul_11 {H : Finset (Proposition ℒₒᵣ)} {a b : SyntacticTerm ℒₒᵣ} (qa : Hyp CU.PAm H “!!a = 1”) (qb : Hyp CU.PAm H “!!b = 1”) : Hyp CU.PAm H “1 = !!a * !!b” :=
  CU.mul_11 qa qb

theorem pa_bool_of_eq {H : Finset (Proposition ℒₒᵣ)} {y z : SyntacticTerm ℒₒᵣ} (q : Hyp CU.PAm H “!!y = !!z”) (b : Hyp CU.PAm H (“!!z = 0” ⋎ “!!z = 1”)) :
    Hyp CU.PAm H (“!!y = 0” ⋎ “!!y = 1”) :=
  CU.bool_of_eq q b

theorem pa_bool_cEq {k : ℕ} {d e : Code k} (td : CU.TotP d) (te : CU.TotP e) : CU.BoolC (cEq d e) :=
  CU.bool_cEq td te

theorem pa_bool_cMul {k : ℕ} {d e : Code k} (td : CU.TotP d) (te : CU.TotP e) (bd : CU.BoolC d) (be : CU.BoolC e) : CU.BoolC (cMul d e) :=
  CU.bool_cMul td te bd be

theorem pa_bool_app1 {n : ℕ} (f : Ex 1) (i : Fin n) (bf : CU.BoolC f.code) : CU.BoolC (Ex.app1 f (Ex.var i)).code :=
  CU.bool_app1 f i bf

theorem pa_bool_letE {n : ℕ} (body : Ex (n + 1)) (val : Ex n) (bb : CU.BoolC body.code) : CU.BoolC (Ex.letE body val).code :=
  CU.bool_letE body val bb

theorem pa_bool_AllE {n : ℕ} (p : Ex (n + 1)) (L : Ex n) : CU.BoolC (Ex.AllE p L).code :=
  CU.bool_AllE p L

theorem pa_bool_ValidDescE : CU.BoolC Ex.ValidDescE.code :=
  CU.bool_ValidDescE 

theorem pa_bool_OkBoolE : CU.BoolC Ex.OkBoolE.code :=
  CU.bool_OkBoolE 

theorem pa_bool_AccE : CU.BoolC Ex.AccE.code :=
  CU.bool_AccE 

theorem pa_up4 {H : Finset (Proposition ℒₒᵣ)} {a b c d e : Proposition ℒₒᵣ}
    (f : ∀ G : Finset (Proposition ℒₒᵣ), Hyp CU.PAm G a → Hyp CU.PAm G b → Hyp CU.PAm G c → Hyp CU.PAm G d → Hyp CU.PAm G e)
    (ha : Hyp 𝗣𝗔 H a) (hb : Hyp 𝗣𝗔 H b) (hc : Hyp 𝗣𝗔 H c) (hd : Hyp 𝗣𝗔 H d) : Hyp 𝗣𝗔 H e :=
  CU.up4 f ha hb hc hd

theorem pa_ev_cst2 {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} (v : Fin n → SyntacticTerm ℒₒᵣ) : Hyp CU.PAm H (CU.EvF (Ex.cst 2 : Ex n).code (nm 2) v) :=
  CU.ev_cst2 v

theorem pa_lowbitE {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} (a : Ex n) {v : Fin n → SyntacticTerm ℒₒᵣ} {d b : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (CU.EvF a.code d v))
    (hpos : Hyp 𝗣𝗔 H “0 < !!d”) (hb : Hyp 𝗣𝗔 H (CU.EvF CU.cHd b ![d])) :
    Hyp 𝗣𝗔 H (CU.EvF (Ex.unp1 (Ex.sub a Ex.one)).code b v) :=
  CU.lowbitE a ha hpos hb

theorem pa_ev_dropE {H : Finset (Proposition ℒₒᵣ)} {i x d : SyntacticTerm ℒₒᵣ} (h : Hyp CU.PAm H (CU.EvF CU.cDr d (i :> ![x]))) :
    Hyp CU.PAm H (CU.EvF (Ex.drop (Ex.var 1) (Ex.var 0) : Ex 2).code d (i :> ![x])) :=
  CU.ev_dropE h

theorem pa_pOk_val {H : Finset (Proposition ℒₒᵣ)} {x e k i : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) (l : Hyp 𝗣𝗔 H “!!i < !!e + !!k”) :
    Hyp 𝗣𝗔 H (CU.EvF CU.pOk.code ‘1’ (i :> ![x])) :=
  CU.pOk_val hf l

theorem pa_cBmP_eq (p : Ex 2) : CU.cBmP p = cPrec (Code.zero 1) (CU.cBgP p) :=
  CU.cBmP_eq p

theorem pa_cBgP_eq (p : Ex 2) : CU.cBgP p = cIfz (cEq (Code.proj 1) (Code.proj 0)) (Code.proj 1) (CU.cBiP p) :=
  CU.cBgP_eq p

theorem pa_cBiP_eq (p : Ex 2) : CU.cBiP p = cIfz (CU.cBpP p) (Code.proj 0) (cAdd (Code.proj 0) (Code.one 3)) :=
  CU.cBiP_eq p

theorem pa_cBpP_eq (p : Ex 2) : CU.cBpP p = Code.comp p.code (fun i => ((Matrix.vecCons (Ex.var 0) (fun j => Ex.var j.succ.succ) : Fin 2 → Ex 3) i).code) :=
  CU.cBpP_eq p

theorem pa_ev_BpP {H : Finset (Proposition ℒₒᵣ)} (p : Ex 2) {i a x d : SyntacticTerm ℒₒᵣ} (h : Hyp CU.PAm H (CU.EvF p.code d (i :> ![x]))) :
    Hyp CU.PAm H (CU.EvF (CU.cBpP p) d (i :> a :> ![x])) :=
  CU.ev_BpP p h

theorem pa_bgP_step {H : Finset (Proposition ℒₒᵣ)} (p : Ex 2) {i a x d : SyntacticTerm ℒₒᵣ} (he : Hyp 𝗣𝗔 H “!!a = !!i”) (hd : Hyp 𝗣𝗔 H (CU.EvF p.code d (i :> ![x])))
    (hp : Hyp 𝗣𝗔 H “0 < !!d”) : Hyp 𝗣𝗔 H (CU.EvF (CU.cBgP p) ‘!!i + 1’ (i :> a :> ![x])) :=
  CU.bgP_step p he hd hp

theorem pa_bmP_zero {H : Finset (Proposition ℒₒᵣ)} (p : Ex 2) {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (CU.EvF (CU.cBmP p) ‘0’ (‘0’ :> ![x])) :=
  CU.bmP_zero p

theorem pa_bmP_succ {H : Finset (Proposition ℒₒᵣ)} (p : Ex 2) {i a c x : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (CU.EvF (CU.cBmP p) a (i :> ![x])))
    (hc : Hyp 𝗣𝗔 H (CU.EvF (CU.cBmP p) c (‘!!i + 1’ :> ![x]))) : Hyp 𝗣𝗔 H (CU.EvF (CU.cBgP p) c (i :> a :> ![x])) :=
  CU.bmP_succ p ha hc

theorem pa_rew_b1P {l l' : ℕ} (p : Ex 2) (ω : Rew ℒₒᵣ ℕ l ℕ l') (x s n : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ CU.b1P p x s n = CU.b1P p (ω x) (ω s) (ω n) :=
  CU.rew_b1P p ω x s n

theorem pa_bmP_phase1 {H : Finset (Proposition ℒₒᵣ)} (p : Ex 2)
    (hpv : ∀ {G : Finset (Proposition ℒₒᵣ)} {x e k i : SyntacticTerm ℒₒᵣ}, Hyp 𝗣𝗔 G (CU.factsS x e k) → Hyp 𝗣𝗔 G “!!i < !!e + !!k” →
      Hyp 𝗣𝗔 G (CU.EvF p.code ‘1’ (i :> ![x])))
    {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) :
    Hyp 𝗣𝗔 H (∀¹ CU.b1P p (Rew.bShift x) (Rew.bShift ‘!!e + !!k’) #0) :=
  CU.bmP_phase1 p hpv hf

theorem pa_bmP_at {H : Finset (Proposition ℒₒᵣ)} (p : Ex 2)
    (hpv : ∀ {G : Finset (Proposition ℒₒᵣ)} {x e k i : SyntacticTerm ℒₒᵣ}, Hyp 𝗣𝗔 G (CU.factsS x e k) → Hyp 𝗣𝗔 G “!!i < !!e + !!k” →
      Hyp 𝗣𝗔 G (CU.EvF p.code ‘1’ (i :> ![x])))
    {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) :
    Hyp 𝗣𝗔 H (CU.EvF (CU.cBmP p) ‘!!e + !!k’ (‘!!e + !!k’ :> ![x])) :=
  CU.bmP_at p hpv hf

theorem pa_PA_len0 {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) :
    Hyp 𝗣𝗔 H (CU.EvF (Ex.len (Ex.var 0) : Ex 1).code ‘!!e + !!k’ ![x]) :=
  CU.PA_len0 hf

theorem pa_PA_okBool {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.EvF Ex.OkBoolE.code ‘1’ ![x]) :=
  CU.PA_okBool hf

theorem pa_step_tl {H : Finset (Proposition ℒₒᵣ)} {i a t : SyntacticTerm ℒₒᵣ} {w : Fin 1 → SyntacticTerm ℒₒᵣ} (ht : Hyp 𝗣𝗔 H (CU.EvF CU.cTl t ![a])) :
    Hyp 𝗣𝗔 H (CU.EvF CU.cSt t (i :> a :> w)) :=
  CU.step_tl ht

theorem pa_cur_zero {H : Finset (Proposition ℒₒᵣ)} {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (CU.EvF cCur x (‘0’ :> ![x])) :=
  CU.cur_zero 

theorem pa_cur_succ {H : Finset (Proposition ℒₒᵣ)} {i a t x : SyntacticTerm ℒₒᵣ} (ha : Hyp 𝗣𝗔 H (CU.EvF cCur a (i :> ![x]))) (ht : Hyp 𝗣𝗔 H (CU.EvF CU.cTl t ![a])) :
    Hyp 𝗣𝗔 H (CU.EvF cCur t (‘!!i + 1’ :> ![x])) :=
  CU.cur_succ ha ht

theorem pa_rew_cdI {l l' : ℕ} (ω : Rew ℒₒᵣ ℕ l ℕ l') (x i : Semiterm ℒₒᵣ ℕ l) :
    ω ▹ CU.cdI x i = CU.cdI (ω x) (ω i) :=
  CU.rew_cdI ω x i

theorem pa_cdI_intro {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {x i d : SyntacticTerm ℒₒᵣ}
    (h1 : Hyp T H (CU.EvF cCur d (i :> ![x]))) (h2 : Hyp T H (CU.EvF CU.cDr d (i :> ![x]))) : Hyp T H (CU.cdI x i) :=
  CU.cdI_intro h1 h2

theorem pa_cdI_elim {H : Finset (Proposition ℒₒᵣ)} {T : ArithmeticTheory} {x i : SyntacticTerm ℒₒᵣ} {χ : Proposition ℒₒᵣ} (h : Hyp T H (CU.cdI x i))
    (k : ∀ {H'}, (∀ {ψ}, Hyp T H ψ → Hyp T H' (Rewriting.shift ψ)) →
      Hyp T H' (CU.EvF cCur &0 (Rew.shift i :> ![Rew.shift x])) → Hyp T H' (CU.EvF CU.cDr &0 (Rew.shift i :> ![Rew.shift x])) →
      Hyp T H' (Rewriting.shift χ)) : Hyp T H χ :=
  CU.cdI_elim h k

theorem pa_PA_cur_drop {H : Finset (Proposition ℒₒᵣ)} {x : SyntacticTerm ℒₒᵣ} : Hyp 𝗣𝗔 H (∀¹ CU.cdI (Rew.bShift x) #0) :=
  CU.PA_cur_drop 

theorem pa_cur_of_drop {H : Finset (Proposition ℒₒᵣ)} {i d x : SyntacticTerm ℒₒᵣ} (h : Hyp 𝗣𝗔 H (CU.EvF CU.cDr d (i :> ![x]))) : Hyp 𝗣𝗔 H (CU.EvF cCur d (i :> ![x])) :=
  CU.cur_of_drop h

theorem pa_nzB_shiftE {k : ℕ} (c : Code k) (v : Fin k → SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (∃¹ (∼“#0 = 0” ⋏ CU.evB c v) : Proposition ℒₒᵣ) = ∃¹ (∼“#0 = 0” ⋏ CU.evB c (fun i => Rew.shift (v i))) :=
  CU.nzB_shiftE c v

theorem pa_ne_zero_of_pos {H : Finset (Proposition ℒₒᵣ)} {d : SyntacticTerm ℒₒᵣ} (h : Hyp CU.PAm H “0 < !!d”) : Hyp CU.PAm H (∼“!!d = 0”) :=
  CU.ne_zero_of_pos h

theorem pa_nz_exI {H : Finset (Proposition ℒₒᵣ)} {k : ℕ} {c : Code (k + 1)} {v : Fin k → SyntacticTerm ℒₒᵣ} {T : ArithmeticTheory} (i d : SyntacticTerm ℒₒᵣ)
    (hn : Hyp T H (∼“!!d = 0”)) (h : Hyp T H (CU.EvF c d (i :> v))) : Hyp T H (∃¹ (∼“#0 = 0” ⋏ CU.evB c (i :> v))) :=
  CU.nz_exI i d hn h

theorem pa_ev_cConst2 {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} (v : Fin n → SyntacticTerm ℒₒᵣ) : Hyp CU.PAm H (CU.EvF (cConst n 2) (nm 2) v) :=
  CU.ev_cConst2 v

theorem pa_lowbitC {H : Finset (Proposition ℒₒᵣ)} {n : ℕ} {c : Code n} {v : Fin n → SyntacticTerm ℒₒᵣ} {d b : SyntacticTerm ℒₒᵣ} (hc : Hyp 𝗣𝗔 H (CU.EvF c d v))
    (hpos : Hyp 𝗣𝗔 H “0 < !!d”) (hb : Hyp 𝗣𝗔 H (CU.EvF CU.cHd b ![d])) :
    Hyp 𝗣𝗔 H (CU.EvF (cUnpair1 (cSub c (Code.one n))) b v) :=
  CU.lowbitC hc hpos hb

theorem pa_PA_Lf {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.EvF cLf ‘!!e + !!k’ ![x]) :=
  CU.PA_Lf hf

theorem pa_PA_okS {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) :
    Hyp 𝗣𝗔 H (CU.EvF (Code.rfind cOkSearch) ‘!!e + !!k’ ![x]) :=
  CU.PA_okS hf

theorem pa_PA_inputLen {H : Finset (Proposition ℒₒᵣ)} {x e k : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) : Hyp 𝗣𝗔 H (CU.EvF cInputLen ‘!!e + !!k’ ![x]) :=
  CU.PA_inputLen hf

theorem pa_PA_cpoly_val {H : Finset (Proposition ℒₒᵣ)} {x e k w : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k))
    (hw : Hyp 𝗣𝗔 H (CU.EvF Ex.PowE.code w ![k, ‘!!e + !!k’])) : Hyp 𝗣𝗔 H (CU.EvF c_poly ‘!!w + !!k’ (x :> ![k])) :=
  CU.PA_cpoly_val hf hw

theorem pa_PA_polD_val {H : Finset (Proposition ℒₒᵣ)} {x e k w : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k))
    (hw : Hyp 𝗣𝗔 H (CU.EvF Ex.PowE.code w ![k, ‘!!e + !!k’])) : Hyp 𝗣𝗔 H (CU.EvF CU.PolD.code ‘!!w + !!k’ (e :> ![x])) :=
  CU.PA_polD_val hf hw

theorem pa_diag_val {H : Finset (Proposition ℒₒᵣ)} {x e k t a s : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k))
    (hpol : Hyp 𝗣𝗔 H (CU.EvF CU.PolD.code t (e :> ![x]))) (hacc : Hyp 𝗣𝗔 H (CU.EvF Ex.AccE.code a ![e, x, t]))
    (q : Hyp 𝗣𝗔 H “1 = !!s + !!a”) : Hyp 𝗣𝗔 H (CU.EvF Ex.DiagE.code s ![x]) :=
  CU.diag_val hf hpol hacc q

theorem pa_absurd10 {G : Finset (Proposition ℒₒᵣ)} {ψ : Proposition ℒₒᵣ} (u : Hyp CU.PAm G “1 = 0”) : Hyp CU.PAm G ψ :=
  CU.absurd10 u

theorem pa_diag_core_w {H : Finset (Proposition ℒₒᵣ)} {x e k t w : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k))
    (hw : Hyp 𝗣𝗔 H (CU.EvF Ex.PowE.code w ![k, ‘!!e + !!k’])) :
    Hyp 𝗣𝗔 H (CU.EvF c_poly t (x :> ![k]) 🡒 (CU.EvF c_diagTH ‘1’ ![x] 🡘 ∼CU.EvF c_acc ‘1’ ![e, x, t])) :=
  CU.diag_core_w hf hw

theorem pa_PA_diag_core {H : Finset (Proposition ℒₒᵣ)} {x e k t : SyntacticTerm ℒₒᵣ} (hf : Hyp 𝗣𝗔 H (CU.factsS x e k)) :
    Hyp 𝗣𝗔 H (CU.EvF c_poly t (x :> ![k]) 🡒 (CU.EvF c_diagTH ‘1’ ![x] 🡘 ∼CU.EvF c_acc ‘1’ ![e, x, t])) :=
  CU.PA_diag_core hf

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_embSubsts_subst2_code {k m l : ℕ} (c : Code k) (τ : Fin m → SyntacticTerm ℒₒᵣ)
    (w : Fin l → Semiterm ℒₒᵣ Empty m) (v : Fin (k + 1) → Semiterm ℒₒᵣ Empty l) :
    (Rew.embSubsts τ ▹ (Rew.subst w ▹ (Rew.subst v ▹ Arithmetic.code c)) : Proposition ℒₒᵣ) =
      Rew.embSubsts (fun i => Rew.embSubsts τ (Rew.subst w (v i))) ▹ Arithmetic.code c :=
  CU.embSubsts_subst2_code c τ w v

theorem pa_diagMat_inst (τ : Fin 4 → SyntacticTerm ℒₒᵣ) :
    (Rew.embSubsts τ ▹ diagMat ρDiagTH : Proposition ℒₒᵣ) =
      (CU.EvF c_poly (τ 0) (τ 1 :> ![τ 2]) 🡒 (CU.EvF c_diagTH ‘1’ ![τ 1] 🡘 ∼CU.EvF c_acc ‘1’ ![τ 3, τ 1, τ 0])) :=
  CU.diagMat_inst τ

theorem pa_PA_diagSent_TH : 𝗣𝗔 ⊢ diagSent ρDiagTH :=
  CU.PA_diagSent_TH 

theorem pa_PA_not_σOfTH : 𝗣𝗔 ⊢ (∼σOfTH : ArithmeticSentence) :=
  CU.PA_not_σOfTH 

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁ (Code)
open PCNPStep2.Pin

theorem pa_BoolC_def : ∀ {k : ℕ} (c : Code k), (CU.BoolC c : Prop) = (∀ (G : Finset (Proposition ℒₒᵣ)) (w : Fin k → SyntacticTerm ℒₒᵣ) (y : SyntacticTerm ℒₒᵣ), Hyp 𝗣𝗔 G (CU.EvF c y w) → Hyp 𝗣𝗔 G (“!!y = 0” ⋎ “!!y = 1”)) := by
  intros; rfl

theorem pa_pOk_def : (CU.pOk : Ex 2) = Ex.lt (Ex.unp1 (Ex.sub (Ex.drop (Ex.var 1) (Ex.var 0)) Ex.one)) (Ex.cst 2) := by
  intros; rfl

theorem pa_cBmP_def : ∀ (p : Ex 2), (CU.cBmP p : Code 2) = (Ex.BminE p).code := by
  intros; rfl

theorem pa_cBpP_def : ∀ (p : Ex 2), (CU.cBpP p : Code 3) = (Ex.subst0 p (Ex.var 0) (fun j => Ex.var j.succ.succ) : Ex 3).code := by
  intros; rfl

theorem pa_cBiP_def : ∀ (p : Ex 2), (CU.cBiP p : Code 3) = (Ex.ifz (Ex.subst0 p (Ex.var 0) (fun j => Ex.var j.succ.succ)) (Ex.var 0) (Ex.add (Ex.var 0) Ex.one) : Ex 3).code := by
  intros; rfl

theorem pa_cBgP_def : ∀ (p : Ex 2), (CU.cBgP p : Code 3) = (Ex.ifz (Ex.eq (Ex.var 1) (Ex.var 0)) (Ex.var 1) (Ex.ifz (Ex.subst0 p (Ex.var 0) (fun j => Ex.var j.succ.succ)) (Ex.var 0) (Ex.add (Ex.var 0) Ex.one)) : Ex 3).code := by
  intros; rfl

theorem pa_b1P_def : ∀ {l : ℕ} (p : Ex 2) (x s n : Semiterm ℒₒᵣ ℕ l), (CU.b1P p x s n : Semiformula ℒₒᵣ ℕ l) = “!!n < !!s + 1” 🡒 CU.EvK (CU.cBmP p) n (n :> ![x]) := by
  intros; rfl

theorem pa_cdI_def : ∀ {l : ℕ} (x i : Semiterm ℒₒᵣ ℕ l), (CU.cdI x i : Semiformula ℒₒᵣ ℕ l) = ∃¹ (CU.EvK cCur #0 (Rew.bShift i :> ![Rew.bShift x]) ⋏ CU.EvK CU.cDr #0 (Rew.bShift i :> ![Rew.bShift x])) := by
  intros; rfl

theorem pa_PolD_def : (CU.PolD : Ex 2) = Ex.PolyE (Ex.var 1) (Ex.sub (Ex.len (Ex.var 1)) (Ex.var 0)) := by
  intros; rfl

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PCNPStep2.Pin

theorem pa_pbEqSent_def : (CU.pbEqSent : ArithmeticSentence) = ∀¹* (polyBoundGraph 🡘 polyBoundGraphPinned) :=
  rfl

theorem pa_accEqSent_def : (CU.accEqSent : ArithmeticSentence) = ∀¹* (acceptsWithinFormula 🡘 acceptsWithinFormulaPinned) :=
  rfl

theorem pa_hyp_allClosure_embInst : ∀ {T : ArithmeticTheory} {m : ℕ} (φ : ArithmeticSemisentence m), Thm T (Rewriting.emb (∀¹* φ : ArithmeticSentence)) → ∀ (τ : Fin m → SyntacticTerm ℒₒᵣ) (H : Finset (Proposition ℒₒᵣ)), Hyp T H (Rew.embSubsts τ ▹ φ) :=
  fun φ h τ H => CU.hyp_allClosure_embInst φ h τ H

theorem pa_hyp_transport : ∀ {T : ArithmeticTheory} {H : Finset (Proposition ℒₒᵣ)} {p p' r a a' : Proposition ℒₒᵣ}, Hyp T H (p' 🡒 (r 🡘 ∼a')) → Hyp T H (p 🡒 p') → Hyp T H (a 🡘 a') → Hyp T H (p 🡒 (r 🡘 ∼a)) :=
  fun h hp ha => CU.hyp_transport h hp ha

theorem pa_uimp_diagMat_off : ∀ (ρ : ArithmeticSemisentence 1), 𝗣𝗔 ⊢ CU.pbEqSent → 𝗣𝗔 ⊢ CU.accEqSent → UImp 𝗣𝗔 (diagMat ρ) (diagMatOff ρ) :=
  fun ρ hpb hac => CU.uimp_diagMat_off ρ hpb hac

theorem pa_PA_diagSentOff_of_eq : 𝗣𝗔 ⊢ CU.pbEqSent → 𝗣𝗔 ⊢ CU.accEqSent → 𝗣𝗔 ⊢ diagSentOff ρDiagTH :=
  fun hpb hac => CU.PA_diagSentOff_of_eq hpb hac

theorem pa_PA_not_σOf_of_eq : 𝗣𝗔 ⊢ CU.pbEqSent → 𝗣𝗔 ⊢ CU.accEqSent → 𝗣𝗔 ⊢ (∼σOf ρDiagTH : ArithmeticSentence) :=
  fun hpb hac => CU.PA_not_σOf_of_eq hpb hac

theorem pa_diagTH_transfer_of_graphEq : 𝗣𝗔 ⊢ CU.pbEqSent → 𝗣𝗔 ⊢ CU.accEqSent → ClayDerivesOf envOfFormulaP ρDiagTH (∼σOf ρDiagTH) :=
  fun hpb hac => CU.diagTH_transfer_of_graphEq hpb hac

end PA

section PA
open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PCNPStep2.Pin

theorem pa_polyBoundGraph_def : (polyBoundGraph : ArithmeticSemisentence 3) = code c_poly :=
  rfl

theorem pa_acceptsWithinGraph_def : (acceptsWithinGraph : ArithmeticSemisentence 4) = code c_acc :=
  rfl

theorem pa_acceptsWithinFormula_def : (acceptsWithinFormula : ArithmeticSemisentence 3) = acceptsWithinGraph /[‘1’, #0, #1, #2] :=
  rfl

theorem pa_polyBoundGraphEps_def : (polyBoundGraphEps : ArithmeticSemisentence 3) = codeOfPartrec' (fun v => Part.some (polyBoundChar v)) :=
  rfl

theorem pa_acceptsWithinGraphEps_def : (acceptsWithinGraphEps : ArithmeticSemisentence 4) = codeOfPartrec' (fun v => Part.some (acceptsChar v)) :=
  rfl

theorem pa_acceptsWithinFormulaEps_def : (acceptsWithinFormulaEps : ArithmeticSemisentence 3) = acceptsWithinGraphEps /[‘1’, #0, #1, #2] :=
  rfl

theorem pa_polyBoundGraph_agree_eps : ∀ (t x k : ℕ), polyBoundGraph.Evalb (t :> ![x, k]) ↔ polyBoundGraphEps.Evalb (t :> ![x, k]) :=
  polyBoundGraph_agree_eps

theorem pa_acceptsWithinGraph_agree_eps : ∀ (y e x t : ℕ), acceptsWithinGraph.Evalb (y :> ![e, x, t]) ↔ acceptsWithinGraphEps.Evalb (y :> ![e, x, t]) :=
  acceptsWithinGraph_agree_eps

theorem pa_acceptsWithinFormula_agree_eps : ∀ (e x t : ℕ), acceptsWithinFormula.Evalb ![e, x, t] ↔ acceptsWithinFormulaEps.Evalb ![e, x, t] :=
  acceptsWithinFormula_agree_eps

theorem pa_polyBoundGraph_eq : ∀ (t x k : ℕ), polyBoundGraph.Evalb (t :> ![x, k]) ↔ t = polyBound x k :=
  polyBoundGraph_eq

theorem pa_polyBoundGraphEps_spec : ∀ (t x k : ℕ), polyBoundGraphEps.Evalb (t :> ![x, k]) ↔ t = polyBoundChar (List.Vector.ofFn ![x, k]) :=
  polyBoundGraphEps_spec

theorem pa_acceptsWithinFormula_spec : ∀ (e x t : ℕ), acceptsWithinFormula.Evalb ![e, x, t] ↔ acceptsWithin e x t :=
  acceptsWithinFormula_spec

theorem pa_acceptsWithinFormulaEps_spec : ∀ (e x t : ℕ), acceptsWithinFormulaEps.Evalb ![e, x, t] ↔ acceptsWithin e x t :=
  acceptsWithinFormulaEps_spec

theorem pa_polyBoundGraph_function : ∀ (x k : ℕ), polyBoundGraph.Evalb (polyBound x k :> ![x, k]) ∧ ∀ t, polyBoundGraph.Evalb (t :> ![x, k]) → t = polyBound x k :=
  polyBoundGraph_function

theorem pa_polyBoundGraph_eq_pinned : polyBoundGraph = polyBoundGraphPinned :=
  CU.polyBoundGraph_eq_pinned

theorem pa_acceptsWithinFormula_eq_pinned : acceptsWithinFormula = acceptsWithinFormulaPinned :=
  CU.acceptsWithinFormula_eq_pinned

theorem pa_PA_pbEqSent : 𝗣𝗔 ⊢ CU.pbEqSent :=
  CU.PA_pbEqSent

theorem pa_PA_accEqSent : 𝗣𝗔 ⊢ CU.accEqSent :=
  CU.PA_accEqSent

theorem pa_PA_diagSentOff_TH : 𝗣𝗔 ⊢ diagSentOff ρDiagTH :=
  CU.PA_diagSentOff_TH

theorem pa_PA_not_σOf_TH : 𝗣𝗔 ⊢ (∼σOf ρDiagTH : ArithmeticSentence) :=
  CU.PA_not_σOf_TH

theorem pa_diagTH_transfer_uncond : ClayDerivesOf envOfFormulaP ρDiagTH (∼σOf ρDiagTH) :=
  CU.diagTH_transfer_uncond

end PA

section PA

theorem pa_CellFoldedBack_def : ∀ (Γ : LangS) (n : ℕ) (j : Fin n), CellFoldedBack Γ n j = ∃ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS Γ f ∧ ((open Classical in (Finset.univ.filter (ReadsAt f j)).card) = 0 ∨ 1 < (open Classical in (Finset.univ.filter (ReadsAt f j)).card)) :=
  fun _ _ _ => rfl

theorem pa_retainedCells_def : ∀ (Γ : LangS) (n : ℕ), retainedCells Γ n = (open Classical in Finset.univ.filter fun j => ¬ CellFoldedBack Γ n j) :=
  fun _ _ => rfl

theorem pa_retentionAt_def : ∀ (Γ : LangS) (n : ℕ), retentionAt Γ n = ((retainedCells Γ n).card : ℚ) / n :=
  fun _ _ => rfl

theorem pa_retention97_def : ∀ Γ : LangS, retention97 Γ = retentionAt Γ 1 :=
  fun _ => rfl

theorem pa_FoldsLoss_def : ∀ Γ : LangS, FoldsLoss Γ = ∃ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS Γ f ∧ ((∃ b, f = fun _ => b) ∨ ¬ ∃ (i : Fin m) (g : Bool → Bool), f = fun t => g (t i)) :=
  fun _ => rfl

theorem pa_cellFoldedBack_iff : ∀ {Γ : LangS} {n : ℕ} (j : Fin n), CellFoldedBack Γ n j ↔ FoldsLoss Γ :=
  fun j => cellFoldedBack_iff j

theorem pa_retainedCells_notFolds : ∀ {Γ : LangS}, ¬ FoldsLoss Γ → ∀ n : ℕ, retainedCells Γ n = Finset.univ :=
  fun h n => retainedCells_notFolds h n

theorem pa_retainedCells_folds : ∀ {Γ : LangS}, FoldsLoss Γ → ∀ n : ℕ, retainedCells Γ n = ∅ :=
  fun h n => retainedCells_folds h n

theorem pa_retentionAt_notFolds : ∀ {Γ : LangS}, ¬ FoldsLoss Γ → ∀ {n : ℕ}, 0 < n → retentionAt Γ n = 1 :=
  fun h _ hn => retentionAt_notFolds h hn

theorem pa_retentionAt_folds : ∀ {Γ : LangS}, FoldsLoss Γ → ∀ n : ℕ, retentionAt Γ n = 0 :=
  fun h n => retentionAt_folds h n

theorem pa_retentionAt_eq : ∀ (Γ : LangS) {n : ℕ}, 0 < n → retentionAt Γ n = retention97 Γ :=
  fun Γ _ hn => retentionAt_eq Γ hn

theorem pa_retention97_only : ∀ {Γ : LangS}, OnlyProjectionsS Γ → retention97 Γ = 1 :=
  fun h => retention97_only h

theorem pa_retention97_absorbs : ∀ {Γ : LangS}, AbsorbsLoss Γ → retention97 Γ = 0 :=
  fun h => retention97_absorbs h

theorem pa_retention97_noSchaefer : ∀ {Γ : LangS}, NoSchaefer Γ → retention97 Γ = 1 :=
  fun h => retention97_noSchaefer h

theorem pa_retention97_six : retention97 twoLangS = 0 ∧ retention97 hornLangS = 0 ∧ retention97 dualHornLangS = 0 ∧ retention97 xorLangS = 0 ∧ retention97 onesLangS = 0 ∧ retention97 zerosLangS = 0 :=
  retention97_six

theorem pa_retention97_zero_iff_folds : ∀ Γ : LangS, retention97 Γ = 0 ↔ FoldsLoss Γ :=
  retention97_zero_iff_folds

theorem pa_only_not_folds : ∀ {Γ : LangS}, OnlyProjectionsS Γ → ¬ FoldsLoss Γ :=
  fun h => only_not_folds h

theorem pa_foldsLoss_iff_absorbsLoss : ∀ Γ : LangS, FoldsLoss Γ ↔ AbsorbsLoss Γ :=
  foldsLoss_iff_absorbsLoss

theorem pa_envOfSat_structure_only_projections : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS envOfSat f → ∃ i : Fin m, f = fun t => t i :=
  envOfSat_structure_only_projections

theorem pa_envOfSat_structure_not_folds : ¬ FoldsLoss envOfSat :=
  envOfSat_structure_not_folds

theorem pa_envOfSat_retention : retention97 envOfSat = 1 :=
  envOfSat_retention

end PA

section RD

/-! entries, restated at on the one rule set (`FitRuleM`, Audit/RulesM); the old-count entries are archived in archive-detours/old_rules. -/

theorem rd_noLastRound : ∀ {Γ : LangS}, ¬ SpaceMerges Γ → ∀ {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ}, lossD Γ xa kb f ≠ 0 → fitCountM Γ xa kb f = ⊤ :=by intro _ _ _ _ _ h; exact fitCountM_top h

theorem rd_fitRule_iff : ∀ (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ), FitRuleM Γ xa kb c ↔ ∀ f, c f ≤ stepU xa kb f ∧ lossD Γ xa kb f = 0 :=
  fitRuleM_iff

theorem rd_fitRule_none : ∀ {Γ : LangS}, ExpKept Γ → ∀ {xa kb : (ℕ → ℕ) → ℕ}, FullRange xa kb → ∀ c : (ℕ → ℕ) → ℕ, ¬ FitRuleM Γ xa kb c :=
  @fitRuleM_none

theorem rd_envOfSat_notFolds : ¬ FoldsLoss envOfSat :=
  envOfSat_notFolds

theorem rd_six_folds : FoldsLoss twoLangS ∧ FoldsLoss hornLangS ∧ FoldsLoss dualHornLangS ∧ FoldsLoss xorLangS ∧ FoldsLoss onesLangS ∧ FoldsLoss zerosLangS :=
  six_folds

theorem rd_envOf2Sat_folds : FoldsLoss envOf2Sat :=
  envOf2Sat_folds

theorem rd_nae_notFolds : ¬ FoldsLoss naeLangS :=
  naeLangS_notFolds

theorem rd_empty_folds : FoldsLoss (∅ : LangS) :=
  empty_folds

theorem rd_bounded : ∀ (k : ℕ) (c : (ℕ → ℕ) → ℕ), meets (fun f => encode (List.replicate (f 0 % 2) false)) (fun _ => k) c → FitRuleM envOfSat (fun f => encode (List.replicate (f 0 % 2) false)) (fun _ => k) c :=
  fun _ c hc => fitRuleM_small_input envOfSat _ _ c (fun f => by rw [inputLen_encode, List.length_replicate]; omega) hc

theorem rd_six_open : ∃ k₀, ∀ k, k₀ ≤ k → ∀ (c : (ℕ → ℕ) → ℕ), meets (fun f => f 0) (fun _ => k) c → FitRuleM twoLangS (fun f => f 0) (fun _ => k) c ∧ ¬ FitRuleM envOfSat (fun f => f 0) (fun _ => k) c :=
  by obtain ⟨k₀, h⟩ := six_freeM; exact ⟨k₀, fun k hk c hc => ⟨(h k hk c hc).1, threeSAT_blockedM k c⟩⟩

end RD

section PolNAEStatements

/-! Pol(NAE) computed directly; honest points as theorems; obstructions recorded as theorems (`Audit/PolNAE.lean`). -/

theorem t_nae_pol_direct : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool), ClosedS naeLangS f ↔ ∃ i : Fin m, f = (fun t => t i) ∨ f = (fun t => !t i) :=
  fun f => nae_pol_direct f

theorem t_nae_selfDual : ∀ {m : ℕ} {f : (Fin m → Bool) → Bool}, Closed naeRel f → SelfDual f :=
  fun hf => nae_selfDual hf

theorem t_nae_notFolds_direct : ¬ FoldsLoss naeLangS :=
  nae_notFolds_direct

theorem t_retention97_zero_or_one : ∀ Γ : LangS, retention97 Γ = 0 ∨ retention97 Γ = 1 :=
  retention97_zero_or_one

theorem t_roundMap_copy : ∀ {Γ : LangS}, ¬ FoldsLoss Γ → ∀ n : ℕ, (retainedCells Γ n).card = n :=
  fun h n => roundMap_copy h n

theorem t_target_step_blocked : ∀ k0 : SyntacticTerm ℒₒᵣ, ¬ FitRuleM envOfSat (targetData k0).1 (targetData k0).2.1 (targetData k0).2.2 :=
  fun k0 => fitRuleM_none envOfSat_expKept (fullRange_target k0) _

theorem t_fixedK_access_blocked : ∀ (m : ℕ) (k0 τ : SyntacticTerm ℒₒᵣ), m ∉ k0.freeVariables → ¬ FitRuleM envOfSat (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 (exsData &m (Rew.bShift k0) τ).2.2 :=
  fun m k0 τ hk => fitRuleM_none envOfSat_expKept (fullRange_exs m k0 τ hk) _

theorem t_unpresented_two_readings : ∀ {ρ : ArithmeticSemisentence 1}, (∀ Γ : LangS, ¬ ∀ x, ρ.Evalb ![x] ↔ SATΓ Γ x) → envOfFormula ρ = Set.univ ∧ envOfFormulaP ρ = ∅ :=
  fun h => unpresented_two_readings h

end PolNAEStatements

section DatumTaskCountStatements

/-! task-level count per concrete datum with the handed-over amount as a parameter (`Audit/DatumTaskCount.lean`). -/

theorem t_exists_poly_lt_two_pow : ∀ k : ℕ, ∃ N, ∀ n, N ≤ n → n ^ k + k < 2 ^ n :=
  exists_poly_lt_two_pow

theorem t_past_taskThreshold : ∀ {k n : ℕ}, taskThreshold k ≤ n → n ^ k + k < 2 ^ n :=
  fun h => past_taskThreshold h

theorem t_taskThreshold_least : ∀ {k N : ℕ}, N < taskThreshold k → ∃ n, N ≤ n ∧ 2 ^ n ≤ n ^ k + k :=
  fun h => taskThreshold_least h

theorem t_assignments_card : ∀ n : ℕ, Fintype.card (Fin n → Bool) = 2 ^ n :=
  assignments_card

theorem t_fitCountD_notFolds : ∀ {Γ : LangS}, ¬ FoldsLoss Γ → ∀ (A c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), fitCountD Γ A c f = c f + A f :=
  fun h A c f => fitCountD_notFolds h A c f

theorem t_fitCountD_folds : ∀ {Γ : LangS}, FoldsLoss Γ → ∀ (A c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), fitCountD Γ A c f = c f :=
  fun h A c f => fitCountD_folds h A c f

theorem t_datum_past_threshold : ∀ {Γ : LangS}, ¬ FoldsLoss Γ → ∀ (xa kb c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), taskThreshold (kb f) ≤ inputLen (xa f) → ¬ FitAt Γ xa kb (fun g => 2 ^ inputLen (xa g)) c f :=
  fun h xa kb c f hn => datum_past_threshold h xa kb c f hn

theorem t_datum_fit_iff : ∀ {Γ : LangS}, ¬ FoldsLoss Γ → ∀ (xa kb c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), FitAt Γ xa kb (fun g => 2 ^ inputLen (xa g)) c f ↔ c f + 2 ^ inputLen (xa f) ≤ inputLen (xa f) ^ kb f + kb f :=
  fun h xa kb c f => datum_fit_iff h xa kb c f

theorem t_datum_folds : ∀ {Γ : LangS}, FoldsLoss Γ → ∀ (xa kb A c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), FitAt Γ xa kb A c f ↔ c f ≤ stepU xa kb f :=
  fun h xa kb A c f => datum_folds h xa kb A c f

theorem t_small_datum_fits : ∀ {xa kb c : (ℕ → ℕ) → ℕ} (f : ℕ → ℕ), inputLen (xa f) = 1 → kb f = 1 → c f = 0 → FitAt envOfSat xa kb (fun g => 2 ^ inputLen (xa g)) c f :=
  fun f hn hk hc => small_datum_fits f hn hk hc

theorem t_twoSat_datum_folds : ∀ (xa kb A c : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), FitAt envOf2Sat xa kb A c f ↔ c f ≤ stepU xa kb f :=
  twoSat_datum_folds

theorem t_envOfSat_no_foldBack_round : ∀ {m : ℕ} (g : (Fin m → Bool) → Bool), UniformlySound envOfSat g → ¬ FoldBackRound g :=
  fun g hg => envOfSat_no_foldBack_round g hg

theorem t_foldBack_round_outside : ∀ {m : ℕ} (g : (Fin m → Bool) → Bool), FoldBackRound g → ¬ UniformlySound envOfSat g :=
  fun g hf => foldBack_round_outside g hf

theorem t_envOfSat_round_dichotomy : ∀ {m : ℕ} (g : (Fin m → Bool) → Bool), (UniformlySound envOfSat g ∧ (∃ i : Fin m, g = fun t => t i) ∧ ¬ FoldBackRound g) ∨ ¬ UniformlySound envOfSat g :=
  fun g => envOfSat_round_dichotomy g

theorem t_envOfSat_no_cell_foldBack : ∀ (n : ℕ) (j : Fin n), ¬ CellFoldedBack envOfSat n j :=
  envOfSat_no_cell_foldBack

end DatumTaskCountStatements

section FoldsBackStatements

/-! FoldsBack read off the target; classes by proof; the intrinsic loss; remainder and loop (`Audit/FoldsBackFromTarget.lean`, `Audit/Defs.lean` FoldsBack section). -/

theorem pa_Reads_def : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool) (i : Fin m), Reads f i = ∃ t : Fin m → Bool, f t ≠ f (fun i' => if i' = i then !t i' else t i') :=
  fun _ _ => rfl

theorem pa_readsOf_def : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool), readsOf f = (open Classical in (Finset.univ.filter (Reads f)).card) :=
  fun _ => rfl

theorem pa_AbsorbsRound_def : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool), AbsorbsRound f = (readsOf f = 0 ∨ 1 < readsOf f) :=
  fun _ => rfl

theorem pa_FoldsBack_def : ∀ Γ : LangS, FoldsBack Γ = ∃ (m : ℕ) (f : (Fin m → Bool) → Bool), ClosedS Γ f ∧ AbsorbsRound f :=
  fun _ => rfl

theorem pa_ReadsAt_def : ∀ {m n : ℕ} (f : (Fin m → Bool) → Bool) (j : Fin n) (i : Fin m), ReadsAt f j i = ∃ ts : Fin m → Fin n → Bool, f (fun i' => ts i' j) ≠ f (fun i' => if i' = i then !ts i' j else ts i' j) :=
  fun _ _ _ => rfl

theorem t_absorbsRound_iff : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool), AbsorbsRound f ↔ (∃ b, f = fun _ => b) ∨ ¬ ∃ (i : Fin m) (g : Bool → Bool), f = fun t => g (t i) :=
  fun f => absorbsRound_iff f

theorem t_foldsBack_iff_foldsLoss : ∀ Γ : LangS, FoldsBack Γ ↔ FoldsLoss Γ :=
  foldsBack_iff_foldsLoss

theorem t_foldsBack_iff_absorbsLoss : ∀ Γ : LangS, (FoldsBack Γ ↔ FoldsLoss Γ) ∧ (FoldsBack Γ ↔ AbsorbsLoss Γ) :=
  foldsBack_iff_absorbsLoss

theorem t_cellFoldedBack_iff_foldsBack : ∀ {Γ : LangS} {n : ℕ} (j : Fin n), CellFoldedBack Γ n j ↔ FoldsBack Γ :=
  fun j => cellFoldedBack_iff_foldsBack j

theorem t_proj_not_absorbs : ∀ {m : ℕ} (i : Fin m), ¬ AbsorbsRound (fun t : Fin m → Bool => t i) :=
  fun i => proj_not_absorbs i

theorem t_negProj_not_absorbs : ∀ {m : ℕ} (i : Fin m), ¬ AbsorbsRound (fun t : Fin m → Bool => !t i) :=
  fun i => negProj_not_absorbs i

theorem t_opNeg_not_absorbs : ¬ AbsorbsRound opNeg :=
  opNeg_not_absorbs

theorem t_six_foldsBack : FoldsBack twoLangS ∧ FoldsBack hornLangS ∧ FoldsBack dualHornLangS ∧ FoldsBack xorLangS ∧ FoldsBack onesLangS ∧ FoldsBack zerosLangS :=
  six_foldsBack

theorem t_envOf2Sat_foldsBack : FoldsBack envOf2Sat :=
  envOf2Sat_foldsBack

theorem t_threeSAT_pol_reads_one : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool), ClosedL threeSATLang f → ¬ AbsorbsRound f :=
  fun f hf => threeSAT_pol_reads_one f hf

theorem t_envOfSat_not_foldsBack : ¬ FoldsBack envOfSat :=
  envOfSat_not_foldsBack

theorem t_nae_not_foldsBack : ¬ FoldsBack naeLangS :=
  nae_not_foldsBack

theorem t_target_blocked_every_count : ∀ (k0 : SyntacticTerm ℒₒᵣ) (c : (ℕ → ℕ) → ℕ), ¬ FitRuleM envOfSat (targetData k0).1 (targetData k0).2.1 c :=
  fun k0 c => fitRuleM_none envOfSat_expKept (fullRange_target k0) c

theorem t_target_blocked_count_zero : ∀ k0 : SyntacticTerm ℒₒᵣ, ¬ FitRuleM envOfSat (targetData k0).1 (targetData k0).2.1 (fun _ => 0) :=
  fun k0 => fitRuleM_none envOfSat_expKept (fullRange_target k0) _

end FoldsBackStatements

section NewRulesStatements

/-! the ONE rule set of the main line (`Audit/RulesM.lean`): per-candidate judgement, rule-1.1 verdict cells, rounds of candidates, per-datum `FitRuleM`; the chain (`Audit/CompositeChain.lean`). Names `aux_*` are my auxiliary inference, outside the chain. -/

theorem pa_varC_def : ∀ φ : CNF ℕ, varC φ = φ.vars.dedup.length :=
  by intros; rfl

theorem pa_varCount_def : ∀ x : ℕ, varCount x = (open Classical in match decode (α := List Bool) x with | some w => if isEncCNF w then varC (decCNF.decode w) else 0 | none => 0) :=
  by intros; rfl

theorem pa_spaceAmount_def : ∀ x : ℕ, spaceAmount x = Fintype.card (Fin (varCount x) → Bool) :=
  by intros; rfl

theorem pa_extendA_def : ∀ (φ : CNF ℕ) (t : Fin (varC φ) → Bool) (v : ℕ), extendA φ t v = if h : φ.vars.dedup.idxOf v < varC φ then t ⟨_, h⟩ else false :=
  by intros; rfl

theorem pa_unitCNF_def : ∀ N : ℕ, unitCNF N = (List.range N).map fun i => [((i, true) : Literal ℕ)] :=
  by intros; rfl

theorem pa_colApply_def : ∀ {r M : ℕ} (f : (Fin r → Bool) → Bool) (s : Fin r → Fin M → Bool), colApply f s = fun j => f (fun i => s i j) :=
  by intros; rfl

theorem pa_CarriesOne_def : ∀ {r : ℕ} (f : (Fin r → Bool) → Bool), CarriesOne f = ∃ (i : Fin r) (g : Bool → Bool), g false ≠ g true ∧ ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = fun j => g (s i j) :=
  by intros; rfl

theorem pa_MergesCandidates_def : ∀ {r : ℕ} (f : (Fin r → Bool) → Bool), MergesCandidates f = ¬ CarriesOne f :=
  by intros; rfl

theorem pa_SpaceMerges_def : ∀ Γ : LangS, SpaceMerges Γ = ∃ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS Γ f ∧ MergesCandidates f :=
  by intros; rfl

theorem pa_ImageAmong_def : ∀ Γ : LangS, ImageAmong Γ = ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS Γ f → ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i :=
  by intros; rfl

theorem pa_extendL_def : ∀ (l : List ℕ) {m : ℕ} (t : Fin m → Bool) (v : ℕ), extendL l t v = if h : l.idxOf v < m then t ⟨_, h⟩ else false :=
  by intros; rfl

theorem pa_verdict_def : ∀ (x : ℕ) (t : Fin (varCount x) → Bool), verdict x t = (open Classical in match decode (α := List Bool) x with | some w => if isEncCNF w then (decCNF.decode w).eval (extendL (decCNF.decode w).vars.dedup t) else false | none => false) :=
  by intros; rfl

theorem pa_verdictCells_def : ∀ (x : ℕ) (t : Fin (varCount x) → Bool), verdictCells x t = (Encoding.encBool (verdict x t)).length :=
  by intros; rfl

theorem pa_keptCands_def : ∀ (Γ : LangS) (m : ℕ), keptCands Γ m = minCover Γ Finset.univ :=
  by intros; rfl

theorem pa_roundCands_zero : ∀ (Γ : LangS) (m : ℕ), roundCands Γ m 0 = keptCands Γ m :=
  by intros; rfl

theorem pa_roundCands_succ : ∀ (Γ : LangS) (m i : ℕ), roundCands Γ m (i + 1) = minCover Γ (roundCands Γ m i) :=
  by intros; rfl

theorem pa_roundCells_def : ∀ (Γ : LangS) (x i : ℕ), roundCells Γ x i = ∑ t ∈ roundCands Γ (varCount x) i, candTotalCells x t :=
  by intros; rfl

theorem pa_firstSteps_def : ∀ (Γ : LangS) (x : ℕ), firstSteps Γ x = taskCells Γ x :=
  by intros; rfl

theorem pa_lossAt_def : ∀ (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ), lossAt Γ xa kb f i = roundCells Γ (xa f) i - stepU xa kb f :=
  by intros; rfl

theorem pa_lossD_def : ∀ (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), lossD Γ xa kb f = lossAt Γ xa kb f 0 :=
  by intros; rfl

theorem pa_roundStepsM_def : ∀ (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ), roundStepsM Γ xa kb f i = (open Classical in if (∀ j ≤ i, lossAt Γ xa kb f j ≠ 0) then lossAt Γ xa kb f (i + 1) else 0) :=
  by intros; rfl

theorem pa_fitCountM_def : ∀ (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), fitCountM Γ xa kb f = ((firstSteps Γ (xa f) - lossD Γ xa kb f : ℕ) : ℕ∞) + ⨆ M : ℕ, ((∑ i ∈ Finset.range M, roundStepsM Γ xa kb f i : ℕ) : ℕ∞) :=
  by intros; rfl

theorem pa_FitRuleM_def : ∀ (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ), FitRuleM Γ xa kb c = ∀ f, c f ≤ stepU xa kb f ∧ fitCountM Γ xa kb f ≤ (stepU xa kb f : ℕ∞) :=
  by intros; rfl

theorem pa_FullRange_def : ∀ (xa kb : (ℕ → ℕ) → ℕ), FullRange xa kb = ∀ (g : ℕ → ℕ) (x : ℕ), ∃ f, kb f = kb g ∧ xa f = x :=
  by intros; rfl

theorem pa_ClayStepsRuleM_def : ∀ (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ), ClayStepsRuleM Γ p = ((∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m → ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄), StepOf (LK.Derivation.exs d) p.derivation → OwnKFit Γ (exsData &m (Rew.bShift (w 1)) τ).1) ∧ (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄), StepOf (LK.Derivation.exs d) p.derivation → OwnKFit Γ (targetData (w 0)).1)) :=
  by intros; rfl

theorem pa_ClayDerivesRuleM_def : ∀ φ : Sentence ℒₒᵣ, ClayDerivesRuleM φ = ∃ p : 𝗣𝗔.Proof φ, ∃ q : CutFreeForm p, ClayStepsRuleM envOfSat q.val :=
  by intros; rfl

theorem pa_ClayStepsOf_uses_FitRuleM : ∀ (Γ : LangS) (ρ : ArithmeticSemisentence 1) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ), ClayStepsOf Γ ρ p = ((∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m → ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula ρ w τ⦄), StepOf (LK.Derivation.exs d) p.derivation → OwnKFit Γ (exsData &m (Rew.bShift (w 1)) τ).1) ∧ (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBodyOf ρ w)/[x]⦄), StepOf (LK.Derivation.exs d) p.derivation → OwnKFit Γ (targetData (w 0)).1)) :=
  by intros; rfl

theorem m_satisfiable_iff_space : ∀ φ : CNF ℕ, φ.Satisfiable ↔ ∃ t : Fin (varC φ) → Bool, φ.eval (extendA φ t) = true :=
  satisfiable_iff_space

theorem m_spaceAmount_eq : ∀ x : ℕ, spaceAmount x = 2 ^ varCount x :=
  spaceAmount_eq

theorem m_varCount_encCNF : ∀ φ : CNF ℕ, varCount (encode (encCNF φ)) = varC φ :=
  varCount_encCNF

theorem m_varCount_le_inputLen : ∀ x : ℕ, varCount x ≤ inputLen x :=
  varCount_le_inputLen

theorem m_varC_eq_zero_of_length_le_one : ∀ φ : CNF ℕ, (encCNF φ).length ≤ 1 → varC φ = 0 :=
  varC_eq_zero_of_length_le_one

theorem m_varCount_eq_zero_of_inputLen_le_one : ∀ x : ℕ, inputLen x ≤ 1 → varCount x = 0 :=
  varCount_eq_zero_of_inputLen_le_one

theorem m_varC_unitCNF : ∀ N : ℕ, varC (unitCNF N) = N :=
  varC_unitCNF

theorem m_length_unitCNF : ∀ N : ℕ, (encCNF (unitCNF N)).length ≤ 8 * N * N + 11 * N :=
  length_unitCNF

theorem m_exists_datum_past : ∀ K M : ℕ, ∃ x, M ≤ varCount x ∧ polyBound x K < 2 ^ varCount x :=
  exists_datum_past

theorem m_carriesOne_iff : ∀ {r : ℕ} (f : (Fin r → Bool) → Bool), CarriesOne f ↔ ∃ (i : Fin r) (g : Bool → Bool), g false ≠ g true ∧ f = fun t => g (t i) :=
  @carriesOne_iff

theorem m_merges_iff_absorbsRound : ∀ {r : ℕ} (f : (Fin r → Bool) → Bool), MergesCandidates f ↔ AbsorbsRound f :=
  @merges_iff_absorbsRound

theorem m_spaceMerges_iff_foldsBack : ∀ Γ : LangS, SpaceMerges Γ ↔ FoldsBack Γ :=
  spaceMerges_iff_foldsBack

theorem m_threeSAT_image_among : ∀ {r : ℕ} (f : (Fin r → Bool) → Bool), ClosedL threeSATLang f → ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i :=
  @threeSAT_image_among

theorem m_envOfSat_image_among : ∀ {r : ℕ} (f : (Fin r → Bool) → Bool), ClosedS envOfSat f → ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i :=
  @envOfSat_image_among

theorem m_image_among_of_only : ∀ {Γ : LangS}, OnlyProjectionsS Γ → ∀ {r : ℕ} (f : (Fin r → Bool) → Bool), ClosedS Γ f → ∃ i : Fin r, ∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i :=
  @image_among_of_only

theorem m_envOfSat_imageAmong : ImageAmong envOfSat :=
  envOfSat_imageAmong

theorem m_roundStep_of_among : ∀ {Γ : LangS}, ImageAmong Γ → ∀ {n : ℕ} (S : Set (Fin n → Bool)), roundStep Γ S = S :=
  @roundStep_of_among

theorem m_roundSet_of_among : ∀ {Γ : LangS}, ImageAmong Γ → ∀ {n : ℕ} (S : Set (Fin n → Bool)) (i : ℕ), roundSet Γ S i = S :=
  @roundSet_of_among

theorem m_roundTask_same_of_among : ∀ {Γ : LangS}, ImageAmong Γ → ∀ {n : ℕ} (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ), RoundTaskOpen Γ G S xa kb (i + 1) ↔ RoundTaskOpen Γ G S xa kb i :=
  @roundTask_same_of_among

theorem m_roundTask_same_envOfSat : ∀ {n : ℕ} (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ), RoundTaskOpen envOfSat G S xa kb (i + 1) ↔ RoundTaskOpen envOfSat G S xa kb i :=
  @roundTask_same_envOfSat

theorem m_envOfSat_no_merge : ¬ SpaceMerges envOfSat :=
  envOfSat_no_merge

theorem m_nae_image_symm : ∀ {r : ℕ} (f : (Fin r → Bool) → Bool), ClosedS naeLangS f → ∃ i : Fin r, (∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = s i) ∨ (∀ (M : ℕ) (s : Fin r → Fin M → Bool), colApply f s = fun j => !(s i j)) :=
  @nae_image_symm

theorem m_nae_two_levels : ¬ SpaceMerges naeLangS ∧ ¬ FoldsBack naeLangS :=
  nae_two_levels

theorem m_six_merge : SpaceMerges twoLangS ∧ SpaceMerges hornLangS ∧ SpaceMerges dualHornLangS ∧ SpaceMerges xorLangS ∧ SpaceMerges onesLangS ∧ SpaceMerges zerosLangS :=
  six_merge

theorem m_envOf2Sat_merge : SpaceMerges envOf2Sat :=
  envOf2Sat_merge

theorem m_univ_no_merge : ¬ SpaceMerges (Set.univ : LangS) :=
  univ_no_merge

theorem m_empty_merges : SpaceMerges (∅ : LangS) :=
  empty_merges

theorem m_satisfiable_iff_extendL : ∀ (φ : CNF ℕ) {m : ℕ}, m = varC φ → (φ.Satisfiable ↔ ∃ t : Fin m → Bool, φ.eval (extendL φ.vars.dedup t) = true) :=
  @satisfiable_iff_extendL

theorem m_satNat_iff_verdict : ∀ x : ℕ, SatNat x ↔ ∃ t : Fin (varCount x) → Bool, verdict x t = true :=
  satNat_iff_verdict

theorem m_verdictCells_eq_one : ∀ (x : ℕ) (t : Fin (varCount x) → Bool), verdictCells x t = 1 :=
  verdictCells_eq_one

theorem m_roundCells_eq_card : ∀ (Γ : LangS) (x i : ℕ), roundCells Γ x i = (varCount x + 1) * (roundCands Γ (varCount x) i).card :=
  roundCells_eq_card

theorem m_firstSteps_eq_card : ∀ (Γ : LangS) (x : ℕ), firstSteps Γ x = (varCount x + 1) * (keptCands Γ (varCount x)).card :=
  firstSteps_eq_card

theorem m_firstSteps_envOfSat : ∀ x : ℕ, firstSteps envOfSat x = (varCount x + 1) * 2 ^ varCount x :=
  firstSteps_envOfSat

theorem m_firstSteps_le : ∀ (Γ : LangS) (x : ℕ), firstSteps Γ x ≤ (varCount x + 1) * 2 ^ varCount x :=
  firstSteps_le

theorem m_lossD_eq_zero_iff : ∀ (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), lossD Γ xa kb f = 0 ↔ firstSteps Γ (xa f) ≤ stepU xa kb f :=
  lossD_eq_zero_iff

theorem m_lossD_envOfSat : ∀ (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), lossD envOfSat xa kb f = (varCount (xa f) + 1) * 2 ^ varCount (xa f) - stepU xa kb f :=
  lossD_envOfSat

theorem m_lossAt_same : ∀ (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ), lossAt Γ xa kb f i = lossD Γ xa kb f :=
  lossAt_same

theorem m_round_entered_iff : ∀ (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), (∀ j ≤ 0, lossAt Γ xa kb f j ≠ 0) ↔ lossD Γ xa kb f ≠ 0 :=
  round_entered_iff

theorem m_fitCountM_loss_zero : ∀ {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ}, lossD Γ xa kb f = 0 → fitCountM Γ xa kb f = (firstSteps Γ (xa f) : ℕ∞) :=
  @fitCountM_loss_zero

theorem m_fitCountM_top : ∀ {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ} (h : lossD Γ xa kb f ≠ 0), fitCountM Γ xa kb f = ⊤ :=
  @fitCountM_top

theorem m_fitRuleM_iff : ∀ (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ), FitRuleM Γ xa kb c ↔ ∀ f, c f ≤ stepU xa kb f ∧ lossD Γ xa kb f = 0 :=
  fitRuleM_iff

theorem m_small_datum_done : ∀ (Γ : LangS) (x c : ℕ), ∃ k, FitRuleM Γ (fun _ => x) (fun _ => k) (fun _ => c) :=
  small_datum_done

theorem m_n_one_done : ∀ (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), inputLen (xa f) = 1 → lossD Γ xa kb f = 0 ∧ fitCountM Γ xa kb f ≠ ⊤ :=
  n_one_done

theorem m_loss_requires_second : ∀ {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ}, lossD Γ xa kb f ≠ 0 → stepU xa kb f < firstSteps Γ (xa f) ∧ (∀ j ≤ 0, lossAt Γ xa kb f j ≠ 0) ∧ lossAt Γ xa kb f 0 = lossD Γ xa kb f :=
  @loss_requires_second

theorem m_rounds_same_of_among : ∀ {Γ : LangS}, ImageAmong Γ → (∀ (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ), lossAt Γ xa kb f i = lossD Γ xa kb f) ∧ (∀ (n : ℕ) (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ), RoundTaskOpen Γ G S xa kb (i + 1) ↔ RoundTaskOpen Γ G S xa kb i) :=
  @rounds_same_of_among

theorem m_roundTask_same_cnf_of_among : ∀ {n : ℕ} (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ), RoundTaskOpen cnfLangS G S xa kb (i + 1) ↔ RoundTaskOpen cnfLangS G S xa kb i :=
  @roundTask_same_cnf_of_among

theorem m_fullRange_target : ∀ k0 : SyntacticTerm ℒₒᵣ, FullRange (targetData k0).1 (targetData k0).2.1 :=
  fullRange_target

theorem m_fullRange_exs : ∀ (m : ℕ) (k0 τ : SyntacticTerm ℒₒᵣ), m ∉ k0.freeVariables → FullRange (exsData &m (Rew.bShift k0) τ).1 (exsData &m (Rew.bShift k0) τ).2.1 :=
  fullRange_exs

theorem m_loss_nonempty_at : ∀ {Γ : LangS}, ExpKept Γ → ∀ {xa kb : (ℕ → ℕ) → ℕ}, FullRange xa kb → ∀ (g : ℕ → ℕ) (M : ℕ), ∃ f, kb f = kb g ∧ M ≤ varCount (xa f) ∧ lossD Γ xa kb f ≠ 0 :=
  @loss_nonempty_at

theorem m_fitRuleM_none : ∀ {Γ : LangS}, ExpKept Γ → ∀ {xa kb : (ℕ → ℕ) → ℕ}, FullRange xa kb → ∀ c : (ℕ → ℕ) → ℕ, ¬ FitRuleM Γ xa kb c :=
  @fitRuleM_none

theorem m_one_le_stepU : ∀ (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ), 1 ≤ stepU xa kb f :=
  one_le_stepU

theorem m_fitRuleM_small_input : ∀ (Γ : LangS) (xa kb c : (ℕ → ℕ) → ℕ), (∀ f, inputLen (xa f) ≤ 1) → meets xa kb c → FitRuleM Γ xa kb c :=
  fitRuleM_small_input

theorem m_loss_under_clay : Millennium.ClayPVersusNP → ∀ k M : ℕ, ¬ SpaceMerges envOfSat ∧ ∃ f : ℕ → ℕ, M ≤ varCount (f 0) ∧ lossD envOfSat (fun f => f 0) (fun _ => k) f ≠ 0 :=
  loss_under_clay

theorem m_no_last_round_target : ∀ k M : ℕ, ∃ f : ℕ → ℕ, M ≤ varCount (f 0) ∧ fitCountM envOfSat (fun f => f 0) (fun _ => k) f = ⊤ :=
  no_last_round_target

theorem m_chainM : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) :=
  chainM

theorem m_verumM : ClayDerivesRuleM ⊤ :=
  verumM

theorem m_nae_blockedM : ∀ (k : ℕ) (c : (ℕ → ℕ) → ℕ), ¬ FitRuleM naeLangS (fun f => f 0) (fun _ => k) c :=
  nae_blockedM

theorem m_threeSAT_blockedM : ∀ (k : ℕ) (c : (ℕ → ℕ) → ℕ), ¬ FitRuleM envOfSat (fun f => f 0) (fun _ => k) c :=
  threeSAT_blockedM

theorem m_six_freeM : ∃ k₀, ∀ k, k₀ ≤ k → ∀ (c : (ℕ → ℕ) → ℕ), meets (fun f => f 0) (fun _ => k) c → FitRuleM twoLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM hornLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM dualHornLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM xorLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM onesLangS (fun f => f 0) (fun _ => k) c ∧ FitRuleM zerosLangS (fun f => f 0) (fun _ => k) c :=
  six_freeM

theorem m_twoSAT_freeM : ∃ k₀, ∀ k, k₀ ≤ k → ∀ (c : (ℕ → ℕ) → ℕ), meets (fun f => f 0) (fun _ => k) c → FitRuleM envOf2Sat (fun f => f 0) (fun _ => k) c :=
  twoSAT_freeM

theorem m_chain_composite : ∀ (hCon : Entailment.Consistent 𝗣𝗔), (∀ φ : CNF ℕ, φ.Satisfiable ↔ ∃ t : Fin (varC φ) → Bool, φ.eval (extendA φ t) = true) ∧ (∀ x, SatNat x ↔ ∃ t : Fin (varCount x) → Bool, verdict x t = true) ∧ (∀ x t, verdictCells x t = 1) ∧ (∀ {m : ℕ} (t : Fin m → Bool), candCells t = m) ∧ (∀ x t, candTotalCells x t = varCount x + 1) ∧ (∀ Γ x, firstSteps Γ x = (varCount x + 1) * (keptCands Γ (varCount x)).card) ∧ (∀ x, spaceAmount x = 2 ^ varCount x) ∧ (∀ x, varCount x ≤ inputLen x) ∧ ImageAmong envOfSat ∧ (∀ m : ℕ, keptCands envOfSat m = Finset.univ) ∧ ¬ SpaceMerges envOfSat ∧ ¬ SpaceMerges naeLangS ∧ (∀ x, firstSteps envOfSat x = (varCount x + 1) * 2 ^ varCount x) ∧ (∀ (xa kb : (ℕ → ℕ) → ℕ) f, lossD envOfSat xa kb f = (varCount (xa f) + 1) * 2 ^ varCount (xa f) - stepU xa kb f) ∧ (∀ (xa kb : (ℕ → ℕ) → ℕ) f, lossD envOfSat xa kb f ≠ 0 → stepU xa kb f < firstSteps envOfSat (xa f) ∧ (∀ j ≤ 0, lossAt envOfSat xa kb f j ≠ 0)) ∧ (Millennium.ClayPVersusNP → ∀ k M : ℕ, ∃ f : ℕ → ℕ, M ≤ varCount (f 0) ∧ lossD envOfSat (fun f => f 0) (fun _ => k) f ≠ 0) ∧ ((∀ (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ), lossAt envOfSat xa kb f i = lossD envOfSat xa kb f) ∧ (∀ (n : ℕ) (G S : Set (Fin n → Bool)) (xa kb : (ℕ → ℕ) → ℕ) (i : ℕ), RoundTaskOpen envOfSat G S xa kb (i + 1) ↔ RoundTaskOpen envOfSat G S xa kb i)) ∧ (∀ k M : ℕ, ∃ f : ℕ → ℕ, M ≤ varCount (f 0) ∧ fitCountM envOfSat (fun f => f 0) (fun _ => k) f = ⊤) ∧ ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) ∧ (SpaceMerges twoLangS ∧ SpaceMerges hornLangS ∧ SpaceMerges dualHornLangS ∧ SpaceMerges xorLangS ∧ SpaceMerges onesLangS ∧ SpaceMerges zerosLangS) ∧ SpaceMerges envOf2Sat ∧ (∀ m : ℕ, (keptCands twoLangS m).card ≤ m + 2 ∧ (keptCands hornLangS m).card ≤ m + 1 ∧ (keptCands dualHornLangS m).card ≤ m + 1 ∧ (keptCands xorLangS m).card ≤ m + 1 ∧ (keptCands onesLangS m).card ≤ m + 1 ∧ (keptCands zerosLangS m).card ≤ m + 1) ∧ (∀ m : ℕ, (keptCands envOf2Sat m).card ≤ m + 2) ∧ (∀ Γ : LangS, (∀ m, (keptCands Γ m).card ≤ m + 2) → ∀ xa : (ℕ → ℕ) → ℕ, OwnKFit Γ xa) ∧ (∀ k0 : SyntacticTerm ℒₒᵣ, ¬ OwnKFit envOfSat (targetData k0).1) ∧ (∀ x c : ℕ, ∃ k, FitRuleM envOfSat (fun _ => x) (fun _ => k) (fun _ => c)) ∧ (∀ (xa kb : (ℕ → ℕ) → ℕ) f, inputLen (xa f) = 1 → lossD envOfSat xa kb f = 0 ∧ fitCountM envOfSat xa kb f ≠ ⊤) ∧ ClayDerivesRuleM ⊤ :=
  chain_composite

theorem aux_m_unbounded_n_unbounded : ∀ {D : ℕ → Prop}, (∀ N, ∃ x, D x ∧ N ≤ varCount x) → ∀ N, ∃ x, D x ∧ N ≤ inputLen x :=
  @m_unbounded_n_unbounded

theorem aux_repeat_clause_n_grows : ∀ N : ℕ, varC (List.replicate N [((0, true) : Literal ℕ)]) ≤ 1 ∧ N ≤ (encCNF (List.replicate N [((0, true) : Literal ℕ)])).length :=
  repeat_clause_n_grows

theorem aux_long_name_n_grows : ∀ N : ℕ, varC [[((2 ^ N, true) : Literal ℕ)]] = 1 ∧ N ≤ (encCNF [[((2 ^ N, true) : Literal ℕ)]]).length :=
  long_name_n_grows

theorem aux_finite_canon : ∀ M : ℕ, {φ : CNF ℕ | NoRepeat φ ∧ ∀ v ∈ φ.vars, v < M}.Finite :=
  finite_canon

theorem aux_n_unbounded_iff_m_unbounded : ∀ {P : CNF ℕ → Prop}, (∀ φ, P φ → NoRepeat φ ∧ CanonNames φ) → ((∀ N, ∃ φ, P φ ∧ N ≤ (encCNF φ).length) ↔ (∀ N, ∃ φ, P φ ∧ N ≤ varC φ)) :=
  @n_unbounded_iff_m_unbounded

/-! m + 1 cells per candidate (rule 1.1: the candidate written out, m cells, plus its 1-bit verdict). -/

theorem pa_candCells_def : ∀ {m : ℕ} (t : Fin m → Bool), candCells t = ((List.ofFn t).map Encoding.encBool).flatten.length :=
  by intros; rfl

theorem pa_candTotalCells_def : ∀ (x : ℕ) (t : Fin (varCount x) → Bool), candTotalCells x t = candCells t + verdictCells x t :=
  by intros; rfl

theorem m_candCells_eq : ∀ {m : ℕ} (t : Fin m → Bool), candCells t = m :=
  @candCells_eq

theorem m_candTotalCells_eq : ∀ (x : ℕ) (t : Fin (varCount x) → Bool), candTotalCells x t = varCount x + 1 :=
  candTotalCells_eq

/-! review 2.4(e) probe: witness-evaluated data for the target-negating step (not a rule, not in the chain). -/

end NewRulesStatements


section CandidatesByEnvStatements

/-! what the environment's own operations leave (`Reach`, `minCover`, `keptCands`), per-class bounds, the k = 0 obstruction. -/

theorem pa_CoversSet_def : ∀ (Γ : LangS) {m : ℕ} (B S : Finset (Fin m → Bool)), CoversSet Γ B S = (B ⊆ S ∧ ∀ cs : List (Cons m), InstOf Γ cs → (∃ t, Clo Γ (↑S : Set (Fin m → Bool)) t ∧ t ∈ solSet cs) → ∃ t, Clo Γ (↑B : Set (Fin m → Bool)) t ∧ t ∈ solSet cs) :=
  by intros; rfl

theorem pa_Reach_base : ∀ (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) (t : Fin m → Bool), t ∈ B → Reach Γ B t :=
  fun _ _ _ _ h => Reach.base h

theorem pa_Reach_op : ∀ (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) {r : ℕ} (f : (Fin r → Bool) → Bool) (s : Fin r → Fin m → Bool), ClosedS Γ f → MergesCandidates f → (∀ i, Reach Γ B (s i)) → Reach Γ B (colApply f s) :=
  fun _ _ _ _ f s hf hm h => Reach.op f s hf hm h

theorem pa_Reach_cases : ∀ (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) (t : Fin m → Bool), Reach Γ B t → t ∈ B ∨ ∃ (r : ℕ) (f : (Fin r → Bool) → Bool) (s : Fin r → Fin m → Bool), ClosedS Γ f ∧ MergesCandidates f ∧ (∀ i, Reach Γ B (s i)) ∧ colApply f s = t :=
  by
    intro _ _ _ _ h
    cases h with
    | base h => exact Or.inl h
    | op f s hf hm h => exact Or.inr ⟨_, f, s, hf, hm, h, rfl⟩

theorem pa_coverCard_def : ∀ (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)), coverCard Γ S = (open Classical in Nat.find (exists_cover Γ S)) :=
  by intros; rfl

theorem pa_unitC_def : ∀ {m : ℕ} (i : Fin m), unitC i = fun j => decide (j = i) :=
  by intros; rfl

theorem pa_coUnitC_def : ∀ {m : ℕ} (i : Fin m), coUnitC i = fun j => decide (j ≠ i) :=
  by intros; rfl

theorem pa_andBase_def : ∀ m : ℕ, andBase m = insert (fun _ => true) (Finset.univ.image coUnitC) :=
  by intros; rfl

theorem pa_orBase_def : ∀ m : ℕ, orBase m = insert (fun _ => false) (Finset.univ.image unitC) :=
  by intros; rfl

theorem pa_majBase_def : ∀ m : ℕ, majBase m = insert (fun _ => true) (orBase m) :=
  by intros; rfl

theorem x_reach_trans : ∀ {Γ : LangS} {m : ℕ} {B B' : Set (Fin m → Bool)} (hB : ∀ t ∈ B, Reach Γ B' t) {t : Fin m → Bool} (h : Reach Γ B t), Reach Γ B' t :=
  @reach_trans

theorem x_reach_noMerge : ∀ {Γ : LangS} (hΓ : ¬ SpaceMerges Γ) {m : ℕ} {B : Set (Fin m → Bool)} {t : Fin m → Bool} (h : Reach Γ B t), t ∈ B :=
  @reach_noMerge

theorem x_reach_empty_const : ∀ {Γ : LangS} {m : ℕ} {t : Fin m → Bool} (h : Reach Γ (∅ : Set (Fin m → Bool)) t), ∀ j j', t j = t j' :=
  @reach_empty_const

theorem x_coversSet_self : ∀ (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)), CoversSet Γ S S :=
  @coversSet_self

theorem x_minCover_spec : ∀ (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)), CoversSet Γ (minCover Γ S) S ∧ (minCover Γ S).card = coverCard Γ S :=
  @minCover_spec

theorem x_coverCard_le : ∀ (Γ : LangS) {m : ℕ} {B S : Finset (Fin m → Bool)} (h : CoversSet Γ B S), (minCover Γ S).card ≤ B.card :=
  @coverCard_le

theorem x_minCover_idem : ∀ (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)), minCover Γ (minCover Γ S) = minCover Γ S :=
  @minCover_idem

theorem x_merges_of_points : ∀ {r : ℕ} (f : (Fin r → Bool) → Bool) (h : ∀ i : Fin r, ∃ t t' : Fin r → Bool, t i = t' i ∧ f t ≠ f t'), MergesCandidates f :=
  @merges_of_points

theorem x_opAnd_merges : MergesCandidates opAnd :=
  @opAnd_merges

theorem x_opOr_merges : MergesCandidates opOr :=
  @opOr_merges

theorem x_opMin_merges : MergesCandidates opMin :=
  @opMin_merges

theorem x_opMaj_merges : MergesCandidates opMaj :=
  @opMaj_merges

theorem x_reach_all_of_step : ∀ {Γ : LangS} {m : ℕ} (B : Set (Fin m → Bool)) (b : Bool) (h0 : Reach Γ B (fun _ => !b)) (hstep : ∀ (t : Fin m → Bool) (i : Fin m), t i = b → Reach Γ B (Function.update t i (!b)) → Reach Γ B t), ∀ t, Reach Γ B t :=
  @reach_all_of_step

theorem x_card_andBase : ∀ (m : ℕ), (andBase m).card ≤ m + 1 :=
  @card_andBase

theorem x_card_orBase : ∀ (m : ℕ), (orBase m).card ≤ m + 1 :=
  @card_orBase

theorem x_card_majBase : ∀ (m : ℕ), (majBase m).card ≤ m + 2 :=
  @card_majBase

theorem x_reach_and : ∀ {Γ : LangS} (h : ClosedS Γ opAnd) {m : ℕ} (t : Fin m → Bool), Reach Γ (↑(andBase m) : Set (Fin m → Bool)) t :=
  @reach_and

theorem x_reach_or : ∀ {Γ : LangS} (h : ClosedS Γ opOr) {m : ℕ} (t : Fin m → Bool), Reach Γ (↑(orBase m) : Set (Fin m → Bool)) t :=
  @reach_or

theorem x_reach_min : ∀ {Γ : LangS} (h : ClosedS Γ opMin) {m : ℕ} (t : Fin m → Bool), Reach Γ (↑(orBase m) : Set (Fin m → Bool)) t :=
  @reach_min

theorem x_reach_maj : ∀ {Γ : LangS} (h : ClosedS Γ opMaj) {m : ℕ} (t : Fin m → Bool), Reach Γ (↑(majBase m) : Set (Fin m → Bool)) t :=
  @reach_maj

theorem x_roundCands_same : ∀ (Γ : LangS) (m i : ℕ), roundCands Γ m i = keptCands Γ m :=
  @roundCands_same

theorem x_keptCands_card_le : ∀ {Γ : LangS} {m : ℕ} (B : Finset (Fin m → Bool)) (h : ∀ t, Reach Γ (↑B : Set (Fin m → Bool)) t), (keptCands Γ m).card ≤ B.card :=
  @keptCands_card_le

theorem x_kept_and : ∀ {Γ : LangS} (h : ClosedS Γ opAnd) (m : ℕ), (keptCands Γ m).card ≤ m + 1 :=
  @kept_and

theorem x_kept_or : ∀ {Γ : LangS} (h : ClosedS Γ opOr) (m : ℕ), (keptCands Γ m).card ≤ m + 1 :=
  @kept_or

theorem x_kept_min : ∀ {Γ : LangS} (h : ClosedS Γ opMin) (m : ℕ), (keptCands Γ m).card ≤ m + 1 :=
  @kept_min

theorem x_kept_maj : ∀ {Γ : LangS} (h : ClosedS Γ opMaj) (m : ℕ), (keptCands Γ m).card ≤ m + 2 :=
  @kept_maj

theorem x_kept_nonempty : ∀ {Γ : LangS} (hΓ : ∀ f : (Fin 0 → Bool) → Bool, ¬ ClosedS Γ f) (m : ℕ), (keptCands Γ m).Nonempty :=
  @kept_nonempty

theorem x_firstSteps_fit : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2), ∃ k₀, ∀ k, k₀ ≤ k → ∀ x, firstSteps Γ x ≤ polyBound x k :=
  @firstSteps_fit

theorem x_fitRuleM_of_bound : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2), ∃ k₀, ∀ {xa kb c : (ℕ → ℕ) → ℕ}, (∀ f, k₀ ≤ kb f) → (FitRuleM Γ xa kb c ↔ meets xa kb c) :=
  @fitRuleM_of_bound

theorem x_fitRuleM_k_zero_blocked : ∀ {Γ : LangS} (hΓ : ∀ f : (Fin 0 → Bool) → Bool, ¬ ClosedS Γ f) {xa kb c : (ℕ → ℕ) → ℕ} (h : ∃ f, kb f = 0 ∧ 2 ≤ varCount (xa f)), ¬ FitRuleM Γ xa kb c :=
  @fitRuleM_k_zero_blocked

theorem x_empty_kept : ∀ (m : ℕ), (keptCands (∅ : LangS) m).card ≤ m + 2 :=
  @empty_kept

theorem x_target_fitRule : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (k0 : SyntacticTerm ℒₒᵣ), OwnKFit Γ (targetData k0).1 :=
  @target_fitRule

theorem x_target_k_zero_blocked : ∀ {Γ : LangS} (hΓ : ∀ f : (Fin 0 → Bool) → Bool, ¬ ClosedS Γ f) (k0 : SyntacticTerm ℒₒᵣ) (c : (ℕ → ℕ) → ℕ) (h : ∃ g, (targetData k0).2.1 g = 0), ¬ FitRuleM Γ (targetData k0).1 (targetData k0).2.1 c :=
  @target_k_zero_blocked

theorem x_targetData_fvar_zero : ∀ (a : ℕ), ∃ g, (targetData (&a : SyntacticTerm ℒₒᵣ)).2.1 g = 0 :=
  @targetData_fvar_zero

theorem x_ones_and : ClosedS onesLangS opAnd :=
  @ones_and

theorem x_zeros_and : ClosedS zerosLangS opAnd :=
  @zeros_and

theorem x_six_kept : ∀ (m : ℕ), (keptCands twoLangS m).card ≤ m + 2 ∧ (keptCands hornLangS m).card ≤ m + 1 ∧ (keptCands dualHornLangS m).card ≤ m + 1 ∧ (keptCands xorLangS m).card ≤ m + 1 ∧ (keptCands onesLangS m).card ≤ m + 1 ∧ (keptCands zerosLangS m).card ≤ m + 1 :=
  @six_kept

theorem x_envOf2Sat_kept : ∀ (m : ℕ), (keptCands envOf2Sat m).card ≤ m + 2 :=
  @envOf2Sat_kept

theorem x_six_kept2 : (∀ m, (keptCands twoLangS m).card ≤ m + 2) ∧ (∀ m, (keptCands hornLangS m).card ≤ m + 2) ∧ (∀ m, (keptCands dualHornLangS m).card ≤ m + 2) ∧ (∀ m, (keptCands xorLangS m).card ≤ m + 2) ∧ (∀ m, (keptCands onesLangS m).card ≤ m + 2) ∧ (∀ m, (keptCands zerosLangS m).card ≤ m + 2) :=
  @six_kept2

theorem x_twoSAT_k_zero_blocked : ∀ (c : (ℕ → ℕ) → ℕ), ¬ FitRuleM twoLangS (fun f => f 0) (fun _ => 0) c :=
  @twoSAT_k_zero_blocked

end CandidatesByEnvStatements


section OwnKStatements

/-! The target-negating step at the machine's own fixed k. -/

theorem pa_OwnKFit_def : ∀ (Γ : LangS) (xa : (ℕ → ℕ) → ℕ), OwnKFit Γ xa = ∃ k : ℕ, FitRuleM Γ xa (fun _ => k) (fun f => polyBound (xa f) k) :=
  by intros; rfl

theorem x_exists_k_quad : ∃ k₀, ∀ k n : ℕ, k₀ ≤ k → (n + 1) * (n + 2) ≤ n ^ k + k :=
  @exists_k_quad

theorem x_polyBound_mono : ∀ (x : ℕ) {k k' : ℕ} (h : k ≤ k'), polyBound x k ≤ polyBound x k' :=
  @polyBound_mono

theorem x_ownKFit_iff : ∀ (Γ : LangS) (xa : (ℕ → ℕ) → ℕ), OwnKFit Γ xa ↔ ∃ k : ℕ, ∀ f, firstSteps Γ (xa f) ≤ polyBound (xa f) k :=
  @ownKFit_iff

theorem x_ownK_mono : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {k k' : ℕ} (h : k ≤ k') (hR : FitRuleM Γ xa (fun _ => k) (fun f => polyBound (xa f) k)), FitRuleM Γ xa (fun _ => k') (fun f => polyBound (xa f) k') :=
  @ownK_mono

theorem x_ownKFit_of_bound : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ), OwnKFit Γ xa :=
  @ownKFit_of_bound

theorem x_ownKFit_none : ∀ {Γ : LangS} (hΓ : ExpKept Γ) {xa : (ℕ → ℕ) → ℕ} (h : ∀ x, ∃ f, xa f = x), ¬ OwnKFit Γ xa :=
  @ownKFit_none

theorem x_targetData_onto : ∀ (k0 : SyntacticTerm ℒₒᵣ), ∀ x, ∃ f, (targetData k0).1 f = x :=
  @targetData_onto

theorem x_fit_uniform : ∃ k₀, ∀ Γ : LangS, (∀ m, (keptCands Γ m).card ≤ m + 2) → ∀ {xa kb c : (ℕ → ℕ) → ℕ}, (∀ f, k₀ ≤ kb f) → (FitRuleM Γ xa kb c ↔ meets xa kb c) :=
  @fit_uniform

theorem x_ownK_contrast : ∀ (k0 : SyntacticTerm ℒₒᵣ), (OwnKFit twoLangS (targetData k0).1 ∧ OwnKFit hornLangS (targetData k0).1 ∧ OwnKFit dualHornLangS (targetData k0).1 ∧ OwnKFit xorLangS (targetData k0).1 ∧ OwnKFit onesLangS (targetData k0).1 ∧ OwnKFit zerosLangS (targetData k0).1 ∧ OwnKFit envOf2Sat (targetData k0).1) ∧ ¬ OwnKFit envOfSat (targetData k0).1 ∧ ¬ OwnKFit naeLangS (targetData k0).1 :=
  @ownK_contrast

end OwnKStatements

/-! stage 1 (`Audit/CandidateObstacle.lean`): OBSTACLE, outside the chain. Under 'R settles the target ∃x' (R meets every nonempty set closed under Γ's operations), only {0,1}^m settles in 3-SAT, Horn, dual-Horn, affine, 2-SAT; one constant candidate settles in full 0-valid and 1-valid. -/
section CandidateObstacleStatements

theorem x_settles_obstacle : ∀ {m : ℕ} (R : Set (Fin m → Bool)), (Settles envOfSat R → R = Set.univ) ∧ (Settles hornLangS R → R = Set.univ) ∧ (Settles dualHornLangS R → R = Set.univ) ∧ (Settles xorLangS R → R = Set.univ) ∧ (Settles twoLangS R → R = Set.univ) :=
  @settles_obstacle

theorem x_valid_settle_one : ∀ (m : ℕ), Settles zeroValidLangS ({fun _ => false} : Set (Fin m → Bool)) ∧ Settles oneValidLangS ({fun _ => true} : Set (Fin m → Bool)) :=
  @valid_settle_one

theorem x_settles_univ : ∀ (Γ : LangS) (m : ℕ), Settles Γ (Set.univ : Set (Fin m → Bool)) :=
  @settles_univ

theorem x_settles_eq_univ_of_idem : ∀ {Γ : LangS} (hI : ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS Γ f → ∀ b, f (fun _ => b) = b) {m : ℕ} {R : Set (Fin m → Bool)} (h : Settles Γ R), R = Set.univ :=
  @settles_eq_univ_of_idem

end CandidateObstacleStatements


section CandidateStageC

/-! stage 1: remaining candidates judged by closure-based settling (Clo, instances built from Γ). -/

theorem pa_Clo_base : ∀ (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) (t : Fin m → Bool), t ∈ B → Clo Γ B t :=
  fun _ _ _ _ h => Clo.base h

theorem pa_Clo_op : ∀ (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) {r : ℕ} (f : (Fin r → Bool) → Bool) (s : Fin r → Fin m → Bool), ClosedS Γ f → (∀ i, Clo Γ B (s i)) → Clo Γ B (colApply f s) :=
  fun _ _ _ _ f s hf h => Clo.op f s hf h

theorem pa_Clo_cases : ∀ (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) (t : Fin m → Bool), Clo Γ B t → t ∈ B ∨ ∃ (r : ℕ) (f : (Fin r → Bool) → Bool) (s : Fin r → Fin m → Bool), ClosedS Γ f ∧ (∀ i, Clo Γ B (s i)) ∧ colApply f s = t :=
  by
    intro _ _ _ _ h
    cases h with
    | base h => exact Or.inl h
    | op f s hf h => exact Or.inr ⟨_, f, s, hf, h, rfl⟩

theorem pa_InstOf_def : ∀ (Γ : LangS) {m : ℕ} (cs : List (Cons m)), InstOf Γ cs = ∀ c ∈ cs, (⟨c.w, c.R⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ Γ :=
  by intros; rfl

theorem pa_solSet_def : ∀ {m : ℕ} (cs : List (Cons m)), solSet cs = {t | ∀ c ∈ cs, c.R (fun j => t (c.sc j)) = true} :=
  by intros; rfl

theorem pa_PointsSolvable_def : ∀ Γ : LangS, PointsSolvable Γ = ∀ (m : ℕ) (t : Fin m → Bool), ∃ cs : List (Cons m), InstOf Γ cs ∧ ∀ u, u ∈ solSet cs ↔ u = t :=
  by intros; rfl

theorem pa_ExpKept_def : ∀ Γ : LangS, ExpKept Γ = ∀ m : ℕ, 2 ^ m ≤ 2 * settleCard Γ m + 2 :=
  by intros; rfl

theorem pa_naePairInst_def : ∀ {m : ℕ} (t : Fin m → Bool) (a b : Fin m), naePairInst t a b = (List.finRange m).map fun j => ⟨3, naeRel, if t j = t a then ![j, b, b] else ![a, j, j]⟩ :=
  by intros; rfl

theorem pa_zeroValidLangS_def : zeroValidLangS = {R | R.2 (fun _ => false) = true} :=
  rfl

theorem pa_oneValidLangS_def : oneValidLangS = {R | R.2 (fun _ => true) = true} :=
  rfl

theorem x_clo_of_reach : ∀ {Γ : LangS} {m : ℕ} {B : Set (Fin m → Bool)} {t : Fin m → Bool} (h : Reach Γ B t), Clo Γ B t :=
  @clo_of_reach

theorem x_sol_closed : ∀ {Γ : LangS} {m : ℕ} {cs : List (Cons m)} (hI : InstOf Γ cs) {r : ℕ} {f : (Fin r → Bool) → Bool} (hf : ClosedS Γ f) {s : Fin r → Fin m → Bool} (hs : ∀ i, s i ∈ solSet cs), colApply f s ∈ solSet cs :=
  @sol_closed

theorem x_clo_sol : ∀ {Γ : LangS} {m : ℕ} {cs : List (Cons m)} (hI : InstOf Γ cs) {B : Set (Fin m → Bool)} (hB : B ⊆ solSet cs) {t : Fin m → Bool} (h : Clo Γ B t), t ∈ solSet cs :=
  @clo_sol

theorem x_clo_only : ∀ {Γ : LangS} (hO : OnlyProjectionsS Γ) {m : ℕ} {B : Set (Fin m → Bool)} {t : Fin m → Bool} (h : Clo Γ B t), t ∈ B :=
  @clo_only

theorem x_clo_empty : ∀ {Γ : LangS} (hΓ : ∀ f : (Fin 0 → Bool) → Bool, ¬ ClosedS Γ f) {m : ℕ} {t : Fin m → Bool} (h : Clo Γ (∅ : Set (Fin m → Bool)) t), False :=
  @clo_empty

theorem x_keptCands_of_points : ∀ {Γ : LangS} (hO : OnlyProjectionsS Γ) (hP : PointsSolvable Γ) (m : ℕ), keptCands Γ m = Finset.univ :=
  @keptCands_of_points

theorem x_expKept_of_univ : ∀ {Γ : LangS} (h : ∀ m, keptCands Γ m = Finset.univ), ExpKept Γ :=
  @expKept_of_univ

theorem x_firstSteps_of_univ : ∀ {Γ : LangS} (h : ∀ m, keptCands Γ m = Finset.univ) (x : ℕ), firstSteps Γ x = (varCount x + 1) * 2 ^ varCount x :=
  @firstSteps_of_univ

theorem x_clauseRel3_const : ∀ (a b : Bool), clauseRel (w := 3) (fun _ => b) (fun _ => a) = (a == b) :=
  @clauseRel3_const

theorem x_cl3_mem : ∀ (b : Bool), (⟨3, clauseRel (fun _ : Fin 3 => b)⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ threeSATLang :=
  @cl3_mem

theorem x_envOfSat_points : PointsSolvable envOfSat :=
  @envOfSat_points

theorem x_keptCands_envOfSat : ∀ (m : ℕ), keptCands envOfSat m = Finset.univ :=
  @keptCands_envOfSat

theorem x_envOfSat_expKept : ExpKept envOfSat :=
  @envOfSat_expKept

theorem x_univ_points : PointsSolvable (Set.univ : LangS) :=
  @univ_points

theorem x_clo_nae : ∀ {m : ℕ} {B : Set (Fin m → Bool)} {t : Fin m → Bool} (h : Clo naeLangS B t), t ∈ B ∨ (fun j => !t j) ∈ B :=
  @clo_nae

theorem x_naePair_inst : ∀ {m : ℕ} (t : Fin m → Bool) (a b : Fin m), InstOf naeLangS (naePairInst t a b) :=
  @naePair_inst

theorem x_naePair_sol : ∀ {m : ℕ} (t : Fin m → Bool) (a b : Fin m) (hab : t a ≠ t b), t ∈ solSet (naePairInst t a b) ∧ ∀ u ∈ solSet (naePairInst t a b), u = t ∨ u = fun j => !t j :=
  @naePair_sol

theorem x_nae_expKept : ExpKept naeLangS :=
  @nae_expKept

theorem x_two_no_const : ∀ (f : (Fin 0 → Bool) → Bool), ¬ ClosedS twoLangS f :=
  @two_no_const

theorem x_kept_const : ∀ {Γ : LangS} (b : Bool) (hv : ∀ R ∈ Γ, R.2 (fun _ => b) = true) (m : ℕ), (keptCands Γ m).card = 0 :=
  @kept_const

theorem x_valid_kept : ∀ (m : ℕ), (keptCands zeroValidLangS m).card = 0 ∧ (keptCands oneValidLangS m).card = 0 ∧ (keptCands zerosLangS m).card = 0 ∧ (keptCands onesLangS m).card = 0 :=
  @valid_kept

theorem x_kept_classes : ∀ (m : ℕ), (keptCands hornLangS m).card ≤ m + 1 ∧ (keptCands dualHornLangS m).card ≤ m + 1 ∧ (keptCands xorLangS m).card ≤ m + 1 ∧ (keptCands twoLangS m).card ≤ m + 2 ∧ (keptCands envOf2Sat m).card ≤ m + 2 ∧ (keptCands zeroValidLangS m).card = 0 ∧ (keptCands oneValidLangS m).card = 0 ∧ keptCands envOfSat m = Finset.univ ∧ 2 ^ m ≤ 2 * (keptCands naeLangS m).card + 2 :=
  @kept_classes

theorem x_valid_ownK : ∀ (xa : (ℕ → ℕ) → ℕ), OwnKFit zeroValidLangS xa ∧ OwnKFit oneValidLangS xa :=
  @valid_ownK

end CandidateStageC


section CandidateStageD

/-! stage 2: the instance-level link (kept_settles) and the window step at the machine's own fixed k. -/

theorem x_exsData_onto : ∀ (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ), ∀ x, ∃ f, (exsData &m k0 τ).1 f = x :=
  @exsData_onto

theorem x_kept_settles : ∀ (Γ : LangS) {m : ℕ} (cs : List (Cons m)) (hI : InstOf Γ cs), (∃ t, t ∈ solSet cs) ↔ ∃ t, Clo Γ (↑(keptCands Γ m) : Set (Fin m → Bool)) t ∧ t ∈ solSet cs :=
  @kept_settles

theorem x_round_settles : ∀ (Γ : LangS) {m : ℕ} (i : ℕ) (cs : List (Cons m)) (hI : InstOf Γ cs), (∃ t, t ∈ solSet cs) ↔ ∃ t, Clo Γ (↑(roundCands Γ m i) : Set (Fin m → Bool)) t ∧ t ∈ solSet cs :=
  @round_settles

end CandidateStageD


section CandidateStageE

/-! stage 3: m + 1 cells per candidate from cslib's encodings (encFintype: m bits; encBool: 1 bit). -/

theorem x_encFintype_cand_length : ∀ {m : ℕ} (t : Fin m → Bool), (Encoding.encFintype (Fin m → Bool) t).length = m :=
  @encFintype_cand_length

theorem x_candCells_official : ∀ {m : ℕ} (t : Fin m → Bool), candCells t = (Encoding.encFintype (Fin m → Bool) t).length :=
  @candCells_official

theorem x_candTotalCells_official : ∀ (φ : CNF ℕ) (t : Fin (varCount (encode (encCNF φ))) → Bool), candTotalCells (encode (encCNF φ)) t = (Encoding.encFintype (Fin (varCount (encode (encCNF φ))) → Bool) t).length + (Encoding.encBool (verdict (encode (encCNF φ)) t)).length ∧ candTotalCells (encode (encCNF φ)) t = varC φ + 1 :=
  @candTotalCells_official

end CandidateStageE


section CandidateStageF

/-! stage 4: rule 1.1 on Env.TuringMachine (one cell per step), Env.tM ≥ cells written; with rule 1.3 the per-datum count of FitRuleM (target-task layer; the run writing the cells is a premise). -/

theorem x_tapeLen_applyDelta : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (M : Env.TuringMachine σ) (c : Env.Config M) (q' : M.Q) (s' : M.Γ) (dir : Env.Dir), tapeLen (Env.applyDelta M c q' s' dir) ≤ tapeLen c + 1 :=
  @tapeLen_applyDelta

theorem x_tapeLen_run : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (M : Env.TuringMachine σ) (w : List σ) (n : ℕ), tapeLen (Env.run M w n) ≤ tapeLen (Env.init M w) + n :=
  @tapeLen_run

theorem x_run_stays : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (M : Env.TuringMachine σ) (w : List σ) {N : ℕ} (hN : (Env.run M w N).IsHalting) (j : ℕ), Env.run M w (N + j) = Env.run M w N :=
  @run_stays

theorem x_cells_le_tM : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (M : Env.TuringMachine σ) (w : List σ) (C : ℕ) (h : ∃ n, tapeLen (Env.init M w) + C ≤ tapeLen (Env.run M w n)), (C : ℕ∞) ≤ Env.tM M w :=
  @cells_le_tM

end CandidateStageF


section Wiring

/-! stage A: wiring (Cook input ↔ datum; kept_settles on cslib CNF data; envOfSat's operations exactly projections; envOf2Sat = twoLangS) -/

theorem x_inputLen_eq_envInput : ∀ (x : ℕ), inputLen x = (envInput x).length :=
  @inputLen_eq_envInput

theorem x_envInput_encode : ∀ (w : List Bool), envInput (encode w) = w :=
  @envInput_encode

theorem x_cook_input_one_one : Function.Injective (fun w : List Bool => (encode w : ℕ)) ∧ (∀ w : List Bool, envInput (encode w) = w ∧ inputLen (encode w) = w.length) ∧ (∀ x, inputLen x = (envInput x).length) :=
  @cook_input_one_one

theorem x_idx_lt : ∀ {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ) (j : Fin c.length), φ.vars.dedup.idxOf (c.get j).1 < varC φ :=
  @idx_lt

theorem x_cnfInst_inst : ∀ {Γ : LangS} {φ : CNF ℕ} (h : InLangS Γ φ), InstOf Γ (cnfInst φ) :=
  @cnfInst_inst

theorem x_cnfInst_sol : ∀ (φ : CNF ℕ) (t : Fin (varC φ) → Bool), t ∈ solSet (cnfInst φ) ↔ φ.eval (extendA φ t) = true :=
  @cnfInst_sol

theorem x_kept_settles_cnf : ∀ (Γ : LangS) (φ : CNF ℕ) (h : InLangS Γ φ), φ.Satisfiable ↔ ∃ t, Clo Γ (↑(keptCands Γ (varC φ)) : Set (Fin (varC φ) → Bool)) t ∧ φ.eval (extendA φ t) = true :=
  @kept_settles_cnf

theorem x_inLang_cnf : ∀ (φ : CNF ℕ), InLangS cnfLangS φ :=
  @inLang_cnf

theorem x_sat_kept_settles : ∀ (φ : CNF ℕ), SatNat (encode (encCNF φ)) ↔ ∃ t, Clo cnfLangS (↑(keptCands cnfLangS (varC φ)) : Set _) t ∧ φ.eval (extendA φ t) = true :=
  @sat_kept_settles

theorem x_satEnv_kept_settles : ∀ (φ : CNF ℕ), SatNat (encode (encCNF φ)) ↔ ∃ t, Clo envOfSat (↑(keptCands envOfSat (varC φ)) : Set _) t ∧ φ.eval (extendA φ t) = true :=
  @satEnv_kept_settles

theorem x_proj_closedS : ∀ (Γ : LangS) {m : ℕ} (i : Fin m), ClosedS Γ (fun t => t i) :=
  @proj_closedS

theorem x_envOfSat_pol_iff : ∀ {m : ℕ} (f : (Fin m → Bool) → Bool), ClosedS envOfSat f ↔ ∃ i, f = fun t => t i :=
  @envOfSat_pol_iff

theorem x_envOfSat_between : ofLang threeSATLang ⊆ envOfSat ∧ envOfSat ⊆ cnfLangS :=
  @envOfSat_between

theorem x_envOfFormula_congr : ∀ {ρ ρ' : ArithmeticSemisentence 1} (h : ∀ x : ℕ, ρ.Evalb ![x] ↔ ρ'.Evalb ![x]), envOfFormula ρ = envOfFormula ρ' :=
  @envOfFormula_congr

theorem x_clause2_mem : ∀ {Γ : LangS} (h : ∀ x, SATΓ twoLangS x ↔ SATΓ Γ x) (s : Fin 2 → Bool), (⟨2, clauseRel s⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ Γ :=
  @clause2_mem

theorem x_two_sub_envOf2Sat : twoLangS ⊆ envOf2Sat :=
  @two_sub_envOf2Sat

theorem x_envOf2Sat_eq_two : envOf2Sat = twoLangS :=
  @envOf2Sat_eq_two

theorem x_envOf2Sat_k_zero_blocked : ∀ (c : (ℕ → ℕ) → ℕ), ¬ FitRuleM envOf2Sat (fun f => f 0) (fun _ => 0) c :=
  @envOf2Sat_k_zero_blocked

end Wiring


section RunPremiseRemoved

/-! stage W: the run premise removed; rules 1.2+1.1+1.3 give the fitting computation's step count on Env objects (fitSteps = C), the bridge holds with no premise -/

theorem x_writer_step : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (C : ℕ) (c : Env.Config (writerTM σ C)) (hc : wval c.state < C) (hl : c.leftRev = []) (hn : ¬ c.IsHalting), wval (Env.step _ c hn).state = wval c.state + 1 ∧ (Env.step _ c hn).leftRev = [] ∧ tapeLen (Env.step _ c hn) = tapeLen c + 1 :=
  @writer_step

theorem x_writer_halting_iff : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (C : ℕ) (c : Env.Config (writerTM σ C)), c.IsHalting ↔ (wval c.state = C ∨ wval c.state = C + 1) :=
  @writer_halting_iff

theorem x_writer_run : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (C : ℕ) (w : List σ) (i : ℕ) (hi : i ≤ C), wval (Env.run (writerTM σ C) w i).state = i ∧ (Env.run (writerTM σ C) w i).leftRev = [] ∧ tapeLen (Env.run (writerTM σ C) w i) = tapeLen (Env.init (writerTM σ C) w) + i :=
  @writer_run

theorem x_writer_tM : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (C : ℕ) (w : List σ), Env.tM (writerTM σ C) w = C :=
  @writer_tM

theorem x_writer_cells : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (C : ℕ) (w : List σ), tapeLen (Env.init (writerTM σ C) w) + C ≤ tapeLen (Env.run (writerTM σ C) w C) :=
  @writer_cells

theorem x_fitSteps_eq : ∀ {σ : Type} [DecidableEq σ] [Fintype σ], ∀ (w : List σ) (C : ℕ), fitSteps σ w C = C :=
  @fitSteps_eq

theorem x_loss_zero_iff_fitSteps : ∀ (Γ : LangS) (x k : ℕ) (f : ℕ → ℕ), lossD Γ (fun _ => x) (fun _ => k) f = 0 ↔ fitSteps Bool (envInput x) (firstSteps Γ x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞) :=
  @loss_zero_iff_fitSteps

theorem x_loss_zero_iff_fitSteps_input : ∀ (Γ : LangS) (w : List Bool) (k : ℕ) (f : ℕ → ℕ), lossD Γ (fun _ => encode w) (fun _ => k) f = 0 ↔ fitSteps Bool w (firstSteps Γ (encode w)) ≤ ((w.length ^ k + k : ℕ) : ℕ∞) :=
  @loss_zero_iff_fitSteps_input

theorem x_ownKFit_iff_env : ∀ (Γ : LangS) (xa : (ℕ → ℕ) → ℕ), OwnKFit Γ xa ↔ ∃ k : ℕ, ∀ f, fitSteps Bool (envInput (xa f)) (firstSteps Γ (xa f)) ≤ (((envInput (xa f)).length ^ k + k : ℕ) : ℕ∞) :=
  @ownKFit_iff_env

theorem x_fitSteps_gt_envOfSat : ∀ (k M0 : ℕ), ∃ x, M0 ≤ varCount x ∧ (((envInput x).length ^ k + k : ℕ) : ℕ∞) < fitSteps Bool (envInput x) (firstSteps envOfSat x) :=
  @fitSteps_gt_envOfSat

end RunPremiseRemoved


section Adequacy

/-! stage B: adequacy (Clo = standard closure; keptCands least settling set, size invariant, unique at 3-SAT; clauses depend on data only through range; window clauses = Clay 1.3 ∃k over Env step counts; candidate width m least) -/

theorem x_clo_closedSet : ∀ (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)), ClosedSet Γ {t | Clo Γ B t} :=
  @clo_closedSet

theorem x_clo_iff_closure : ∀ (Γ : LangS) {m : ℕ} (B : Set (Fin m → Bool)) (t : Fin m → Bool), Clo Γ B t ↔ ∀ S : Set (Fin m → Bool), B ⊆ S → ClosedSet Γ S → t ∈ S :=
  @clo_iff_closure

theorem x_coversSet_univ_iff : ∀ (Γ : LangS) {m : ℕ} (B : Finset (Fin m → Bool)), CoversSet Γ B Finset.univ ↔ SettlesAt Γ B :=
  @coversSet_univ_iff

theorem x_kept_settlesAt : ∀ (Γ : LangS) (m : ℕ), SettlesAt Γ (keptCands Γ m) :=
  @kept_settlesAt

theorem x_kept_least : ∀ (Γ : LangS) {m : ℕ} {B : Finset (Fin m → Bool)} (h : SettlesAt Γ B), (keptCands Γ m).card ≤ B.card :=
  @kept_least

theorem x_least_settling_card : ∀ (Γ : LangS) {m : ℕ} (B : Finset (Fin m → Bool)) (hB : SettlesAt Γ B) (hmin : ∀ B' : Finset (Fin m → Bool), SettlesAt Γ B' → B.card ≤ B'.card), B.card = (keptCands Γ m).card :=
  @least_settling_card

theorem x_firstSteps_least : ∀ (Γ : LangS) (x : ℕ) (B : Finset (Fin (varCount x) → Bool)) (hB : SettlesAt Γ B) (hmin : ∀ B' : Finset (Fin (varCount x) → Bool), SettlesAt Γ B' → B.card ≤ B'.card), firstSteps Γ x = (varCount x + 1) * B.card :=
  @firstSteps_least

theorem x_envOfSat_settles_unique : ∀ {m : ℕ} (B : Finset (Fin m → Bool)) (h : SettlesAt envOfSat B), B = Finset.univ :=
  @envOfSat_settles_unique

theorem x_ownKFit_onto_iff : ∀ (Γ : LangS) {xa : (ℕ → ℕ) → ℕ} (h : ∀ x, ∃ f, xa f = x), OwnKFit Γ xa ↔ ∃ k : ℕ, ∀ x, firstSteps Γ x ≤ polyBound x k :=
  @ownKFit_onto_iff

theorem x_ownKFit_range : ∀ (Γ : LangS) {xa xa' : (ℕ → ℕ) → ℕ} (h : Set.range xa = Set.range xa'), OwnKFit Γ xa ↔ OwnKFit Γ xa' :=
  @ownKFit_range

theorem x_stepData_values : ∀ (m : ℕ) (b : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) (k0 : SyntacticTerm ℒₒᵣ), (∀ f, (exsData &m b τ).1 f = f m) ∧ (∀ f, (targetData k0).1 f = f 0) ∧ Set.range (exsData &m b τ).1 = Set.univ ∧ Set.range (targetData k0).1 = Set.univ :=
  @stepData_values

theorem x_clauses_official : ∀ (Γ : LangS) (m : ℕ) (b : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) (k0 : SyntacticTerm ℒₒᵣ), (OwnKFit Γ (exsData &m b τ).1 ↔ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps Γ x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞)) ∧ (OwnKFit Γ (targetData k0).1 ↔ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps Γ x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞)) :=
  @clauses_official

theorem x_fixed_width_ge : ∀ {m L : ℕ} (e : (Fin m → Bool) → List Bool) (he : Function.Injective e) (hL : ∀ t, (e t).length = L), m ≤ L :=
  @fixed_width_ge

theorem x_encFintype_width_least : ∀ (m : ℕ), (∀ t : Fin m → Bool, (Encoding.encFintype (Fin m → Bool) t).length = m) ∧ ∀ (L : ℕ) (e : (Fin m → Bool) → List Bool), Function.Injective e → (∀ t, (e t).length = L) → m ≤ L :=
  @encFintype_width_least

end Adequacy


section SettlingSetMinimumR

/-! the task's cells as a minimum over settling sets; only the least settling size; keptCands without Classical.choose -/

theorem x_settleCard_eq : ∀ (Γ : LangS) (m : ℕ), settleCard Γ m = (keptCands Γ m).card :=
  @settleCard_eq

theorem x_taskCells_eq : ∀ (Γ : LangS) (x : ℕ), taskCells Γ x = (varCount x + 1) * settleCard Γ (varCount x) :=
  @taskCells_eq

theorem x_roundCells_zero : ∀ (Γ : LangS) (x : ℕ), roundCells Γ x 0 = firstSteps Γ x :=
  @roundCells_zero

theorem x_roundCells_settle : ∀ (Γ : LangS) (x i : ℕ), roundCells Γ x i = (varCount x + 1) * settleCard Γ (varCount x) :=
  @roundCells_settle

theorem x_kept_card_le_settling : ∀ (Γ : LangS) {m : ℕ} {B : Finset (Fin m → Bool)} (h : SettlesAt Γ B), (keptCands Γ m).card ≤ B.card :=
  @kept_card_le_settling

theorem x_sum_candTotalCells : ∀ (x : ℕ) (R : Finset (Fin (varCount x) → Bool)), ∑ t ∈ R, candTotalCells x t = (varCount x + 1) * R.card :=
  @sum_candTotalCells

theorem x_leastSets_nonempty : ∀ (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)), (leastSets Γ S).Nonempty :=
  @leastSets_nonempty

theorem x_minCover_mem : ∀ (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)), minCover Γ S ∈ leastSets Γ S :=
  @minCover_mem

end SettlingSetMinimumR


section SettlingSetMinimum

/-! task cells = min over settling sets; σ_SAT's prefix shape unique, data read off it; reaching the target ⇒ the task is completed (premise-free); variable-width codes; cslib TM rule 1.1; cut-free PA framework adequacy (no equivalence with PA provability) -/

theorem x_firstSteps_min : ∀ (Γ : LangS) (x : ℕ), firstSteps Γ x = sInf {c | ∃ R : Finset (Fin (varCount x) → Bool), SettlesAt Γ R ∧ c = (varCount x + 1) * R.card} :=
  @firstSteps_min

theorem x_firstSteps_settle : ∀ (Γ : LangS) (x : ℕ), firstSteps Γ x = (varCount x + 1) * settleCard Γ (varCount x) :=
  @firstSteps_settle

theorem x_lossAt_settle : ∀ (Γ : LangS) (xa kb : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) (i : ℕ), lossAt Γ xa kb f i = (varCount (xa f) + 1) * settleCard Γ (varCount (xa f)) - stepU xa kb f :=
  @lossAt_settle

theorem x_settleCard_envOfSat : ∀ (m : ℕ), settleCard envOfSat m = 2 ^ m :=
  @settleCard_envOfSat

theorem x_settleCard_le_settling : ∀ (Γ : LangS) {m : ℕ} {B : Finset (Fin m → Bool)} (h : SettlesAt Γ B), settleCard Γ m ≤ B.card :=
  @settleCard_le_settling

theorem x_keptCands_canonical : ∀ (Γ : LangS) (m : ℕ), SettlesAt Γ (keptCands Γ m) ∧ (keptCands Γ m).card = settleCard Γ m ∧ ∀ B ∈ leastSets Γ (Finset.univ : Finset (Fin m → Bool)), candKey (keptCands Γ m) ≤ candKey B :=
  @keptCands_canonical

theorem x_subst_inj_of_inv : ∀ {n k : ℕ} {φ ψ : Semiformula ℒₒᵣ Empty n} (v : Fin n → Semiterm ℒₒᵣ Empty k) (w : Fin k → Semiterm ℒₒᵣ Empty n) (hw : ∀ i, Rew.subst w (v i) = #i) (h : (Rew.subst v ▹ φ) = (Rew.subst v ▹ ψ)), φ = ψ :=
  @subst_inj_of_inv

theorem x_σ_SAT_shape : PrefixShape σ_SAT polyBoundGraph acceptsWithinFormula satFormula :=
  @σ_SAT_shape

theorem x_shape_unique : ∀ {P A : ArithmeticSemisentence 3} {S : ArithmeticSemisentence 1} (h : PrefixShape σ_SAT P A S), P = polyBoundGraph ∧ A = acceptsWithinFormula ∧ S = satFormula :=
  @shape_unique

theorem x_readT_poly : ∀ (x k : ℕ), readT polyBoundGraph x k = polyBound x k :=
  @readT_poly

theorem x_targetData_from_shape : ∀ {P A : ArithmeticSemisentence 3} {S : ArithmeticSemisentence 1} (hs : PrefixShape σ_SAT P A S) (k0 : SyntacticTerm ℒₒᵣ), targetData k0 = shapeTargetData P k0 :=
  @targetData_from_shape

theorem x_exsData_from_shape : ∀ (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (hm : w 0 = &m) (τ : SyntacticTerm ℒₒᵣ), exsData &m (Rew.bShift (w 1)) τ = accessRead w τ :=
  @exsData_from_shape

theorem x_shapeTaskDone_iff : ∀ (e k : ℕ) {P A : ArithmeticSemisentence 3} {S : ArithmeticSemisentence 1} (hs : PrefixShape σ_SAT P A S), ShapeTaskDone P A S e k ↔ ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x :=
  @shapeTaskDone_iff

theorem x_reach_target_done : ∀ (e k : ℕ) (h : ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) {P A : ArithmeticSemisentence 3} {S : ArithmeticSemisentence 1} (hs : PrefixShape σ_SAT P A S), ShapeTaskDone P A S e k :=
  @reach_target_done

theorem x_clay_reach_done : ∀ (h : Millennium.ClayPVersusNP), ∃ e k : ℕ, ∀ (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1), PrefixShape σ_SAT P A S → ShapeTaskDone P A S e k :=
  @clay_reach_done

theorem x_sum_two_pow_lt : ∀ (m : ℕ), ∑ i : Fin m, 2 ^ (i : ℕ) < 2 ^ m :=
  @sum_two_pow_lt

theorem x_exists_long_code : ∀ {m : ℕ} (e : (Fin m → Bool) → List Bool) (he : Function.Injective e), ∃ t, m ≤ (e t).length :=
  @exists_long_code

theorem x_encFintype_minmax : ∀ (m : ℕ), (∀ t : Fin m → Bool, (Encoding.encFintype (Fin m → Bool) t).length = m) ∧ ∀ e : (Fin m → Bool) → List Bool, Function.Injective e → ∃ t, m ≤ (e t).length :=
  @encFintype_minmax

theorem x_cslib_cells_le_time : ∀ {Symbol : Type} [Inhabited Symbol] [Fintype Symbol] (tm : Turing.SingleTapeTM Symbol) (l l' : List Symbol) (t C : ℕ) (h : tm.OutputsWithinTime l l' t) (hC : max 1 l.length + C ≤ l'.length), C ≤ t :=
  @cslib_cells_le_time

theorem x_fitStepsCslib_ge : ∀ {Symbol : Type} [Inhabited Symbol] [Fintype Symbol] (l : List Symbol) (C : ℕ), (C : ℕ∞) ≤ fitStepsCslib Symbol l C :=
  @fitStepsCslib_ge

theorem x_clayDerivesRuleM_sound : ∀ {φ : Sentence ℒₒᵣ} (h : ClayDerivesRuleM φ), 𝗣𝗔 ⊢ φ :=
  @clayDerivesRuleM_sound

theorem x_clayDerivesRuleM_iff_cutFree : ∀ (φ : Sentence ℒₒᵣ), ClayDerivesRuleM φ ↔ ∃ q : 𝗣𝗔.Proof φ, LK.Derivation.IsCutFree q.derivation ∧ ClayStepsRuleM envOfSat q :=
  @clayDerivesRuleM_iff_cutFree

theorem x_provable_cutFree : ∀ {φ : Sentence ℒₒᵣ} (h : 𝗣𝗔 ⊢ φ), ∃ q : 𝗣𝗔.Proof φ, LK.Derivation.IsCutFree q.derivation :=
  @provable_cutFree

end SettlingSetMinimum


section SettlingSetMinimumD

/-! the new definitions, displayed. -/
theorem pa_settleCard_def : ∀ (Γ : LangS) (m : ℕ), settleCard Γ m = sInf {n | ∃ R : Finset (Fin m → Bool), SettlesAt Γ R ∧ R.card = n} :=
  by intros; rfl

theorem pa_taskCells_def : ∀ (Γ : LangS) (x : ℕ), taskCells Γ x = sInf {c | ∃ R : Finset (Fin (varCount x) → Bool), SettlesAt Γ R ∧ c = ∑ t ∈ R, candTotalCells x t} :=
  by intros; rfl

theorem pa_minCover_def : ∀ (Γ : LangS) {m : ℕ} (S : Finset (Fin m → Bool)), minCover Γ S = (ofColex (((leastSets Γ S).image candKey).min' ((leastSets_nonempty Γ S).image _))).map ofLex.toEmbedding :=
  by intros; rfl

theorem pa_PrefixShape_def : ∀ (φ : ArithmeticSentence) (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1), PrefixShape φ P A S = (φ = ∃¹ ∃¹ ∀¹ ∃¹ accessMatrix P A S) :=
  by intros; rfl

theorem pa_readT_def : ∀ (P : ArithmeticSemisentence 3) (x k : ℕ), readT P x k = sInf {t | P.Evalb (t :> ![x, k])} :=
  by intros; rfl

theorem pa_ShapeTaskDone_def : ∀ (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1) (e k : ℕ), ShapeTaskDone P A S e k = ∀ x, (accessMatrix P A S).Evalb (readT P x k :> x :> k :> e :> finZeroElim) :=
  by intros; rfl

end SettlingSetMinimumD


section ReadingOne

/-! reading 1, not reading 2; the n-split. -/
theorem x_count_indep_answer_exs : ∀ (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ), (Millennium.ClayPVersusNP → ¬ OwnKFit envOfSat (exsData &m k0 τ).1) ∧ (¬ Millennium.ClayPVersusNP → ¬ OwnKFit envOfSat (exsData &m k0 τ).1) :=
  @count_indep_answer_exs

theorem x_count_indep_answer_target : ∀ (k0 : SyntacticTerm ℒₒᵣ), (Millennium.ClayPVersusNP → ¬ OwnKFit envOfSat (targetData k0).1) ∧ (¬ Millennium.ClayPVersusNP → ¬ OwnKFit envOfSat (targetData k0).1) :=
  @count_indep_answer_target

theorem x_reading2_settles : ∀ (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ), (OwnKFit envOfSat (exsData &m k0 τ).1 ↔ Millennium.ClayPVersusNP) → ¬ Millennium.ClayPVersusNP :=
  @reading2_settles

theorem x_reading2_iff_not_clay : ∀ (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ), (OwnKFit envOfSat (exsData &m k0 τ).1 ↔ Millennium.ClayPVersusNP) ↔ ¬ Millennium.ClayPVersusNP :=
  @reading2_iff_not_clay

theorem x_ownKFit_envOfSat_of_bounded : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N), OwnKFit envOfSat xa :=
  @ownKFit_envOfSat_of_bounded

theorem x_ownKFit_envOfSat_none_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d), ¬ OwnKFit envOfSat xa :=
  @ownKFit_envOfSat_none_of_growing

theorem x_unitCNF_poly : ∀ (N : ℕ), inputLen (encode (encCNF (unitCNF N))) ≤ (varCount (encode (encCNF (unitCNF N))) + 1) ^ 5 :=
  @unitCNF_poly

theorem x_exsData_growing : ∀ (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ), ∃ d, ∀ M, ∃ f, M ≤ varCount ((exsData &m k0 τ).1 f) ∧ inputLen ((exsData &m k0 τ).1 f) ≤ (varCount ((exsData &m k0 τ).1 f) + 1) ^ d :=
  @exsData_growing

theorem x_bounded_family_exists : ∀ (N : ℕ), ∃ xa : (ℕ → ℕ) → ℕ, (∀ f, inputLen (xa f) ≤ N) ∧ OwnKFit envOfSat xa :=
  @bounded_family_exists

theorem x_n_unbounded_not_enough : (∀ N, ∃ f : ℕ → ℕ, N ≤ inputLen (encode (encCNF (List.replicate (f 0) [((0, true) : Literal ℕ)])))) ∧ OwnKFit envOfSat (fun f => encode (encCNF (List.replicate (f 0) [((0, true) : Literal ℕ)]))) :=
  @n_unbounded_not_enough

end ReadingOne

section ComponentTheorems

/-! structure layer, machine-free requirement, every round the same fit, ClayStepsRuleM on official objects. -/
theorem x_count_of_structure : ∀ {Γ : LangS} (hO : OnlyProjectionsS Γ) (hP : PointsSolvable Γ) (x : ℕ), firstSteps Γ x = (varCount x + 1) * 2 ^ varCount x :=
  @PCNPStep2.count_of_structure

theorem x_count_cslib : ∀ (φ : CNF ℕ), firstSteps envOfSat (encode (encCNF φ)) = (varC φ + 1) * 2 ^ varC φ :=
  @PCNPStep2.count_cslib

theorem x_structure_layer : OnlyProjectionsS envOfSat ∧ ¬ SpaceMerges envOfSat ∧ PointsSolvable envOfSat ∧ (∀ m, keptCands envOfSat m = Finset.univ) ∧ (∀ m, settleCard envOfSat m = 2 ^ m) ∧ (∀ x, firstSteps envOfSat x = (varCount x + 1) * 2 ^ varCount x) ∧ (∀ φ : CNF ℕ, firstSteps envOfSat (encode (encCNF φ)) = (varC φ + 1) * 2 ^ varC φ) :=
  @PCNPStep2.structure_layer

theorem x_structure_contrast_2sat : SpaceMerges envOf2Sat ∧ (∀ m, (keptCands envOf2Sat m).card ≤ m + 2) ∧ ∀ xa : (ℕ → ℕ) → ℕ, OwnKFit envOf2Sat xa :=
  @PCNPStep2.structure_contrast_2sat

theorem x_count_depends_on_m_only : ∀ (Γ : LangS) {x y : ℕ} (h : varCount x = varCount y), firstSteps Γ x = firstSteps Γ y :=
  @PCNPStep2.count_depends_on_m_only

theorem x_count_from_predicate_only : ∀ {ρ : ArithmeticSemisentence 1} (h : ∀ x : ℕ, ρ.Evalb ![x] ↔ satFormula.Evalb ![x]) (x : ℕ), firstSteps (envOfFormula ρ) x = (varCount x + 1) * 2 ^ varCount x :=
  @PCNPStep2.count_from_predicate_only

theorem x_req_one_proposition : ∀ (Γ : LangS) (m : ℕ) (b : SyntacticSemiterm ℒₒᵣ 1) (τ : SyntacticTerm ℒₒᵣ) (k0 : SyntacticTerm ℒₒᵣ), (OwnKFit Γ (exsData &m b τ).1 ↔ ∃ k, ∀ x, firstSteps Γ x ≤ polyBound x k) ∧ (OwnKFit Γ (targetData k0).1 ↔ ∃ k, ∀ x, firstSteps Γ x ≤ polyBound x k) :=
  @PCNPStep2.req_one_proposition

theorem x_req_same_for_every_step_term : ∀ (Γ : LangS) (m m' : ℕ) (b b' : SyntacticSemiterm ℒₒᵣ 1) (τ τ' : SyntacticTerm ℒₒᵣ) (k0 k0' : SyntacticTerm ℒₒᵣ), (OwnKFit Γ (exsData &m b τ).1 ↔ OwnKFit Γ (exsData &m' b' τ').1) ∧ (OwnKFit Γ (targetData k0).1 ↔ OwnKFit Γ (targetData k0').1) ∧ (OwnKFit Γ (exsData &m b τ).1 ↔ OwnKFit Γ (targetData k0).1) :=
  @PCNPStep2.req_same_for_every_step_term

theorem x_req_indep_machine_term : ∀ (Γ : LangS) (w w' : Fin 3 → SyntacticTerm ℒₒᵣ) (m m' : ℕ) (τ τ' : SyntacticTerm ℒₒᵣ) (v v' : Fin 2 → SyntacticTerm ℒₒᵣ), (OwnKFit Γ (exsData &m (Rew.bShift (w 1)) τ).1 ↔ OwnKFit Γ (exsData &m' (Rew.bShift (w' 1)) τ').1) ∧ (OwnKFit Γ (targetData (v 0)).1 ↔ OwnKFit Γ (targetData (v' 0)).1) :=
  @PCNPStep2.req_indep_machine_term

theorem x_req_indep_machine_run : ∀ (k0 : SyntacticTerm ℒₒᵣ) (e k : ℕ), ((∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) → ¬ OwnKFit envOfSat (targetData k0).1) ∧ (¬ (∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) → ¬ OwnKFit envOfSat (targetData k0).1) :=
  @PCNPStep2.req_indep_machine_run

theorem x_roundCells_eq_firstSteps : ∀ (Γ : LangS) (x i : ℕ), roundCells Γ x i = firstSteps Γ x :=
  @PCNPStep2.roundCells_eq_firstSteps

theorem x_roundCells_envOfSat : ∀ (x i : ℕ), roundCells envOfSat x i = (varCount x + 1) * 2 ^ varCount x :=
  @PCNPStep2.roundCells_envOfSat

theorem x_roundFit_iff_ownKFit : ∀ (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) (i : ℕ), (∃ k, ∀ f, roundCells Γ (xa f) i ≤ polyBound (xa f) k) ↔ OwnKFit Γ xa :=
  @PCNPStep2.roundFit_iff_ownKFit

theorem x_roundFit_succ_iff : ∀ (Γ : LangS) (xa : (ℕ → ℕ) → ℕ) (i : ℕ), (∃ k, ∀ f, roundCells Γ (xa f) (i + 1) ≤ polyBound (xa f) k) ↔ (∃ k, ∀ f, roundCells Γ (xa f) i ≤ polyBound (xa f) k) :=
  @PCNPStep2.roundFit_succ_iff

theorem x_rounds_read_same_loss : ∀ {Γ : LangS} {xa kb : (ℕ → ℕ) → ℕ} {f : ℕ → ℕ} (h : lossD Γ xa kb f ≠ 0) (i : ℕ), (∀ j ≤ i, lossAt Γ xa kb f j ≠ 0) ∧ roundStepsM Γ xa kb f i = lossD Γ xa kb f :=
  @PCNPStep2.rounds_read_same_loss

theorem x_datum_past_window_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ), ∃ f, polyBound (xa f) k < (varCount (xa f) + 1) * 2 ^ varCount (xa f) :=
  @PCNPStep2.datum_past_window_of_growing

theorem x_no_round_fits_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (i : ℕ), ¬ ∃ k, ∀ f, roundCells envOfSat (xa f) i ≤ polyBound (xa f) k :=
  @PCNPStep2.no_round_fits_of_growing

theorem x_rounds_unbounded_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ), ∃ f, lossD envOfSat xa (fun _ => k) f ≠ 0 ∧ (∀ i, (∀ j ≤ i, lossAt envOfSat xa (fun _ => k) f j ≠ 0) ∧ roundStepsM envOfSat xa (fun _ => k) f i = lossD envOfSat xa (fun _ => k) f) ∧ fitCountM envOfSat xa (fun _ => k) f = ⊤ :=
  @PCNPStep2.rounds_unbounded_of_growing

theorem x_ownKFit_none_via_rounds : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d), ¬ OwnKFit envOfSat xa :=
  @PCNPStep2.ownKFit_none_via_rounds

theorem x_targetData_growing : ∀ (k0 : SyntacticTerm ℒₒᵣ), ∃ d, ∀ M, ∃ f, M ≤ varCount ((targetData k0).1 f) ∧ inputLen ((targetData k0).1 f) ≤ (varCount ((targetData k0).1 f) + 1) ^ d :=
  @PCNPStep2.targetData_growing

theorem x_clayStepsRuleM_iff_rounds : ∀ (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ), ClayStepsRuleM Γ p ↔ ((∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m → ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄), StepOf (LK.Derivation.exs d) p.derivation → ∀ i, ∃ k, ∀ f, roundCells Γ ((exsData &m (Rew.bShift (w 1)) τ).1 f) i ≤ polyBound ((exsData &m (Rew.bShift (w 1)) τ).1 f) k) ∧ (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄), StepOf (LK.Derivation.exs d) p.derivation → ∀ i, ∃ k, ∀ f, roundCells Γ ((targetData (w 0)).1 f) i ≤ polyBound ((targetData (w 0)).1 f) k)) :=
  @PCNPStep2.clayStepsRuleM_iff_rounds

theorem x_chainM_rounds : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) :=
  @PCNPStep2.chainM_rounds

theorem x_chainM_loop : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) :=
  @PCNPStep2.chainM_loop

theorem x_window_clay_iff : (∃ e k, ∀ x, acceptsWithin e x (polyBound x k) ↔ SatNat x) ↔ Millennium.ClayPVersusNP :=
  @PCNPStep2.window_clay_iff

theorem x_steps_occur : ∀ (hCon : Entailment.Consistent 𝗣𝗔), (∀ q : 𝗣𝗔.Proof σ_SAT, LK.Derivation.IsCutFree q.derivation → ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧ ∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄, StepOf (LK.Derivation.exs d) q.derivation) ∧ (∀ q : 𝗣𝗔.Proof (∼σ_SAT), LK.Derivation.IsCutFree q.derivation → ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄), StepOf (LK.Derivation.exs d) q.derivation) :=
  @PCNPStep2.steps_occur

theorem x_clayStepsRuleM_official : ∀ (Γ : LangS) {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ), ClayStepsRuleM Γ p ↔ (((∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧ ∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄, StepOf (LK.Derivation.exs d) p.derivation) → ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps Γ x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞)) ∧ ((∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄), StepOf (LK.Derivation.exs d) p.derivation) → ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps Γ x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞))) :=
  @PCNPStep2.clayStepsRuleM_official

theorem x_clayDerives_sat_official : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ClayDerivesRuleM σ_SAT ↔ (𝗣𝗔 ⊢ σ_SAT ∧ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps envOfSat x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞)) :=
  @PCNPStep2.clayDerives_sat_official

theorem x_clayDerives_negSat_official : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ClayDerivesRuleM (∼σ_SAT) ↔ (𝗣𝗔 ⊢ ∼σ_SAT ∧ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps envOfSat x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞)) :=
  @PCNPStep2.clayDerives_negSat_official

theorem x_official_window_none : ¬ ∃ k : ℕ, ∀ x, fitSteps Bool (envInput x) (firstSteps envOfSat x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞) :=
  @PCNPStep2.official_window_none

theorem x_accessForm_eval : ∀ (w : Fin 3 → SyntacticTerm ℒₒᵣ) (τ : SyntacticTerm ℒₒᵣ) (f : ℕ → ℕ), Semiformula.Evalf (M := ℕ) f (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔ σ_SAT_matrix.Evalb (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ :> Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0) :> Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1) :> Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2) :> finZeroElim) :=
  @PCNPStep2.accessForm_eval

theorem x_accessForm_official : ∀ (w : Fin 3 → SyntacticTerm ℒₒᵣ) (τ : SyntacticTerm ℒₒᵣ) (f : ℕ → ℕ), Semiformula.Evalf (M := ℕ) f (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔ (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ = polyBound (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0)) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)) ∧ (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2)) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0)) (polyBound (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0)) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1))) ↔ SatNat (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0)))) :=
  @PCNPStep2.accessForm_official

theorem x_negTargetBody_eval : ∀ (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (f : ℕ → ℕ), Semiformula.Evalf (M := ℕ) f ((negTargetBody w)/[x]) ↔ ¬ ∃ t, σ_SAT_matrix.Evalb (t :> Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x :> Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0) :> Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1) :> finZeroElim) :=
  @PCNPStep2.negTargetBody_eval

theorem x_negTargetBody_official : ∀ (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (f : ℕ → ℕ), Semiformula.Evalf (M := ℕ) f ((negTargetBody w)/[x]) ↔ ¬ (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x) (polyBound (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0))) ↔ SatNat (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x)) :=
  @PCNPStep2.negTargetBody_official

theorem x_deliveryStep_official : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (q : 𝗣𝗔.Proof σ_SAT) (hq : LK.Derivation.IsCutFree q.derivation), ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧ m ∉ (w 1).freeVariables ∧ (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄, StepOf (LK.Derivation.exs d) q.derivation) ∧ FullRange (exsData &m (Rew.bShift (w 1)) τ).1 (exsData &m (Rew.bShift (w 1)) τ).2.1 ∧ exsData &m (Rew.bShift (w 1)) τ = accessRead w τ ∧ ∀ f : ℕ → ℕ, (Semiformula.Evalf (M := ℕ) f (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔ ((exsData &m (Rew.bShift (w 1)) τ).2.2 f = polyBound ((exsData &m (Rew.bShift (w 1)) τ).1 f) ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) ∧ (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2)) ((exsData &m (Rew.bShift (w 1)) τ).1 f) (polyBound ((exsData &m (Rew.bShift (w 1)) τ).1 f) ((exsData &m (Rew.bShift (w 1)) τ).2.1 f)) ↔ SatNat ((exsData &m (Rew.bShift (w 1)) τ).1 f)))) :=
  @PCNPStep2.deliveryStep_official

theorem x_targetStep_official : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (q : 𝗣𝗔.Proof (∼σ_SAT)) (hq : LK.Derivation.IsCutFree q.derivation), ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ), (∃ d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄, StepOf (LK.Derivation.exs d) q.derivation) ∧ FullRange (targetData (w 0)).1 (targetData (w 0)).2.1 ∧ ∀ f : ℕ → ℕ, (Semiformula.Evalf (M := ℕ) f ((negTargetBody w)/[x]) ↔ ¬ (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x) (polyBound (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 0))) ↔ SatNat (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f x))) :=
  @PCNPStep2.targetStep_official

theorem x_components_official : (∀ (P A : ArithmeticSemisentence 3) (S : ArithmeticSemisentence 1), PrefixShape σ_SAT P A S ↔ (P = polyBoundGraph ∧ A = acceptsWithinFormula ∧ S = satFormula)) ∧ (∀ x k : ℕ, readT polyBoundGraph x k = polyBound x k) ∧ (∀ x : ℕ, satFormula.Evalb ![x] ↔ SatNat x) ∧ (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.Satisfiable) ∧ (∀ t x k e : ℕ, σ_SAT_matrix.Evalb (t :> x :> k :> e :> finZeroElim) ↔ t = polyBound x k ∧ (acceptsWithin e x (polyBound x k) ↔ SatNat x)) :=
  @PCNPStep2.components_official

end ComponentTheorems

section TaskLoop

/-! the loop on task identity, round counts arbitrary; chainL. -/
theorem x_roundOpenL_same_of_among : ∀ {Γ : LangS} (h : ImageAmong Γ) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ), RoundOpenL Γ x R0 (i + 1) ↔ RoundOpenL Γ x R0 i :=
  @PCNPStep2.roundOpenL_same_of_among

theorem x_roundOpenL_same_envOfSat : ∀ (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ), RoundOpenL envOfSat x R0 (i + 1) ↔ RoundOpenL envOfSat x R0 i :=
  @PCNPStep2.roundOpenL_same_envOfSat

theorem x_rounds_open_envOfSat : ∀ {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} (h0 : RoundOpenL envOfSat x R0 0), ∀ i, RoundOpenL envOfSat x R0 i :=
  @PCNPStep2.rounds_open_envOfSat

theorem x_roundOpenL_zero_envOfSat : ∀ (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)), RoundOpenL envOfSat x R0 0 ↔ R0 ≠ Finset.univ :=
  @PCNPStep2.roundOpenL_zero_envOfSat

theorem x_fitCountL_top : ∀ {Γ : LangS} {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} {c : ℕ → ℕ} (hall : ∀ i, RoundOpenL Γ x R0 i) (hc : ∀ i, 1 ≤ c i), fitCountL Γ x R0 c = ⊤ :=
  @PCNPStep2.fitCountL_top

theorem x_fitCountL_of_closed : ∀ {Γ : LangS} {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} {c : ℕ → ℕ} (h0 : ¬ RoundOpenL Γ x R0 0), fitCountL Γ x R0 c = (((varCount x + 1) * R0.card : ℕ) : ℕ∞) :=
  @PCNPStep2.fitCountL_of_closed

theorem x_fitRuleL_envOfSat_iff : ∀ (xa kb : (ℕ → ℕ) → ℕ), FitRuleL envOfSat xa kb ↔ ∀ f, (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ stepU xa kb f :=
  @PCNPStep2.fitRuleL_envOfSat_iff

theorem x_ownKFitL_envOfSat_iff : ∀ (xa : (ℕ → ℕ) → ℕ), OwnKFitL envOfSat xa ↔ ∃ k, ∀ f, (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ polyBound (xa f) k :=
  @PCNPStep2.ownKFitL_envOfSat_iff

theorem x_round_counts_do_not_decide : ∀ (x U : ℕ) (hU : U < (varCount x + 1) * 2 ^ varCount x) (R0 : Finset (Fin (varCount x) → Bool)) (hR0 : (varCount x + 1) * R0.card ≤ U), (∀ i, RoundOpenL envOfSat x R0 i) ∧ (∀ c : ℕ → ℕ, (∀ i, 1 ≤ c i) → fitCountL envOfSat x R0 c = ⊤) ∧ fitCountL envOfSat x R0 (fun _ => 1) = ⊤ ∧ fitCountL envOfSat x R0 (fun _ => U + 1) = ⊤ :=
  @PCNPStep2.round_counts_do_not_decide

theorem x_ownKFitL_none_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d), ¬ OwnKFitL envOfSat xa :=
  @PCNPStep2.ownKFitL_none_of_growing

theorem x_ownKFitL_envOfSat_of_bounded : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N), OwnKFitL envOfSat xa :=
  @PCNPStep2.ownKFitL_envOfSat_of_bounded

theorem x_ownKFitL_of_bound : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ), OwnKFitL Γ xa :=
  @PCNPStep2.ownKFitL_of_bound

theorem x_chainL : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesRuleL σ_SAT ∧ ¬ ClayDerivesRuleL (∼σ_SAT) :=
  @PCNPStep2.chainL

theorem x_verumL : ClayDerivesRuleL ⊤ :=
  @PCNPStep2.verumL

theorem x_ownKFitL_iff_ownKFit_envOfSat : ∀ (xa : (ℕ → ℕ) → ℕ), OwnKFitL envOfSat xa ↔ OwnKFit envOfSat xa :=
  @PCNPStep2.ownKFitL_iff_ownKFit_envOfSat

end TaskLoop

section AttachedSlot

/-! a slot for an attached structure; the compensation task is read off the target; chainW_of_among; blocking_needs_exclusion. -/
theorem x_roundStepW_empty : ∀ {n : ℕ} (Γ : LangS) (S : Set (Fin n → Bool)), roundStepW Γ ∅ S = roundStep Γ S :=
  @PCNPStep2.roundStepW_empty

theorem x_roundSetW_empty : ∀ {n : ℕ} (Γ : LangS) (S : Set (Fin n → Bool)) (i : ℕ), roundSetW Γ ∅ S i = roundSet Γ S i :=
  @PCNPStep2.roundSetW_empty

theorem x_subset_roundSetW : ∀ {n : ℕ} (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)) (i : ℕ), S ⊆ roundSetW Γ A S i :=
  @PCNPStep2.subset_roundSetW

theorem x_roundStepsW_congr : ∀ {Γ : LangS} {A : OpsS} {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} {c : ℕ → ℕ} {Γ' : LangS} (h : ∀ j, RoundOpenW Γ A x R0 j ↔ RoundOpenL Γ' x R0 j) (i : ℕ), roundStepsW Γ A x R0 c i = roundStepsL Γ' x R0 c i :=
  @PCNPStep2.roundStepsW_congr

theorem x_roundOpenW_empty : ∀ (Γ : LangS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ), RoundOpenW Γ ∅ x R0 i ↔ RoundOpenL Γ x R0 i :=
  @PCNPStep2.roundOpenW_empty

theorem x_fitCountW_empty : ∀ (Γ : LangS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (c : ℕ → ℕ), fitCountW Γ ∅ x R0 c = fitCountL Γ x R0 c :=
  @PCNPStep2.fitCountW_empty

theorem x_ownKFitW_empty : ∀ (Γ : LangS) (xa : (ℕ → ℕ) → ℕ), OwnKFitW Γ ∅ xa ↔ OwnKFitL Γ xa :=
  @PCNPStep2.ownKFitW_empty

theorem x_compTask_envOfSat : ∀ (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ), compTask envOfSat x R0 i = (↑(Finset.univ \ R0) : Set (Fin (varCount x) → Bool)) :=
  @PCNPStep2.compTask_envOfSat

theorem x_roundOpenW_envOfSat_iff : ∀ (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ), RoundOpenW envOfSat A x R0 i ↔ ¬ compTask envOfSat x R0 0 ⊆ roundSetW envOfSat A ↑R0 i :=
  @PCNPStep2.roundOpenW_envOfSat_iff

theorem x_compTask_indep : ∀ (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i i' : ℕ), RoundOpenW envOfSat A x R0 i ↔ ¬ compTask envOfSat x R0 i' ⊆ roundSetW envOfSat A ↑R0 i :=
  @PCNPStep2.compTask_indep

theorem x_amongOps_empty : AmongOps ∅ :=
  @PCNPStep2.amongOps_empty

theorem x_roundStepW_envOfSat_of_among : ∀ {n : ℕ} {A : OpsS} (hA : AmongOps A) (S : Set (Fin n → Bool)), roundStepW envOfSat A S = S :=
  @PCNPStep2.roundStepW_envOfSat_of_among

theorem x_roundSetW_envOfSat_of_among : ∀ {n : ℕ} {A : OpsS} (hA : AmongOps A) (S : Set (Fin n → Bool)) (i : ℕ), roundSetW envOfSat A S i = S :=
  @PCNPStep2.roundSetW_envOfSat_of_among

theorem x_roundOpenW_envOfSat_of_among : ∀ {A : OpsS} (hA : AmongOps A) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ), RoundOpenW envOfSat A x R0 i ↔ RoundOpenL envOfSat x R0 i :=
  @PCNPStep2.roundOpenW_envOfSat_of_among

theorem x_ownKFitW_envOfSat_of_among : ∀ {A : OpsS} (hA : AmongOps A) (xa : (ℕ → ℕ) → ℕ), OwnKFitW envOfSat A xa ↔ OwnKFitL envOfSat xa :=
  @PCNPStep2.ownKFitW_envOfSat_of_among

theorem x_chainW_of_among : ∀ (hCon : Entailment.Consistent 𝗣𝗔) {A : OpsS} (hA : AmongOps A), ¬ ClayDerivesRuleW A σ_SAT ∧ ¬ ClayDerivesRuleW A (∼σ_SAT) :=
  @PCNPStep2.chainW_of_among

theorem x_unitCand_injective : ∀ {m : ℕ}, Function.Injective (unitCand (m := m)) :=
  @PCNPStep2.unitCand_injective

theorem x_roundSetW_all_units : ∀ (Γ : LangS) (m : ℕ), roundSetW Γ Set.univ (Set.range (unitCand (m := m))) 1 = Set.univ :=
  @PCNPStep2.roundSetW_all_units

theorem x_roundOpenW_all_units_one : ∀ (Γ : LangS) (x : ℕ), ¬ RoundOpenW Γ Set.univ x (Finset.univ.image (unitCand (m := varCount x))) 1 :=
  @PCNPStep2.roundOpenW_all_units_one

theorem x_ownKFitW_all : ∀ (Γ : LangS) (xa : (ℕ → ℕ) → ℕ), OwnKFitW Γ Set.univ xa :=
  @PCNPStep2.ownKFitW_all

theorem x_blocking_needs_exclusion : ∀ (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ k1 : SyntacticTerm ℒₒᵣ), ((∃ d, ∀ M, ∃ f, M ≤ varCount ((exsData &m k0 τ).1 f) ∧ inputLen ((exsData &m k0 τ).1 f) ≤ (varCount ((exsData &m k0 τ).1 f) + 1) ^ d) ∧ ¬ OwnKFitW envOfSat ∅ (exsData &m k0 τ).1 ∧ OwnKFitW envOfSat Set.univ (exsData &m k0 τ).1) ∧ ((∃ d, ∀ M, ∃ f, M ≤ varCount ((targetData k1).1 f) ∧ inputLen ((targetData k1).1 f) ≤ (varCount ((targetData k1).1 f) + 1) ^ d) ∧ ¬ OwnKFitW envOfSat ∅ (targetData k1).1 ∧ OwnKFitW envOfSat Set.univ (targetData k1).1) :=
  @PCNPStep2.blocking_needs_exclusion

end AttachedSlot

section LossCount

/-! the loss (the target's required 1-bit computation per candidate) counted (rule 1.2, least count lossRound_eq_leastSteps); chainC for every attached A. -/
theorem x_roundStepW_eq_apps : ∀ {n : ℕ} (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)), roundStepW Γ A S = S ∪ {t | ∃ a, AppOn Γ A S a ∧ t = appOut a} :=
  @PCNPStep2.roundStepW_eq_apps

theorem x_lossRound_le_steps : ∀ {n : ℕ} (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)) (L : List (AppS n)) (hcov : roundStepW Γ A S ⊆ S ∪ {t | ∃ a ∈ L, t = appOut a}), (roundStepW Γ A S \ S).ncard ≤ L.length :=
  @PCNPStep2.lossRound_le_steps

theorem x_exists_steps_eq_lossRound : ∀ {n : ℕ} (Γ : LangS) (A : OpsS) (S : Set (Fin n → Bool)), ∃ L : List (AppS n), (∀ a ∈ L, AppOn Γ A S a) ∧ roundStepW Γ A S ⊆ S ∪ {t | ∃ a ∈ L, t = appOut a} ∧ L.length = (roundStepW Γ A S \ S).ncard :=
  @PCNPStep2.exists_steps_eq_lossRound

theorem x_lossRound_eq_leastSteps : ∀ (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ), (∀ L : List (AppS (varCount x)), roundSetW Γ A ↑R0 (i + 1) ⊆ roundSetW Γ A ↑R0 i ∪ {t | ∃ a ∈ L, t = appOut a} → lossRoundW Γ A x R0 i ≤ L.length) ∧ ∃ L : List (AppS (varCount x)), (∀ a ∈ L, AppOn Γ A (roundSetW Γ A ↑R0 i) a) ∧ roundSetW Γ A ↑R0 (i + 1) ⊆ roundSetW Γ A ↑R0 i ∪ {t | ∃ a ∈ L, t = appOut a} ∧ L.length = lossRoundW Γ A x R0 i :=
  @PCNPStep2.lossRound_eq_leastSteps

theorem x_iSup_sum_top : ∀ {g : ℕ → ℕ} (h : ∀ i, 1 ≤ g i), (⨆ M : ℕ, ((∑ i ∈ Finset.range M, g i : ℕ) : ℕ∞)) = ⊤ :=
  @PCNPStep2.iSup_sum_top

theorem x_fitCountC_of_closed : ∀ {Γ : LangS} {A : OpsS} {x : ℕ} {R0 : Finset (Fin (varCount x) → Bool)} {c : ℕ → ℕ} (h0 : ¬ RoundOpenW Γ A x R0 0), fitCountC Γ A x R0 c = (((varCount x + 1) * R0.card : ℕ) : ℕ∞) :=
  @PCNPStep2.fitCountC_of_closed

theorem x_ncard_roundSetW_le : ∀ (Γ : LangS) (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ), (roundSetW Γ A (↑R0 : Set (Fin (varCount x) → Bool)) i).ncard ≤ R0.card + ∑ j ∈ Finset.range i, lossRoundW Γ A x R0 j :=
  @PCNPStep2.ncard_roundSetW_le

theorem x_fitCountC_ge_envOfSat : ∀ (A : OpsS) (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (c : ℕ → ℕ) (hc : ∀ i, 1 ≤ c i), ((2 ^ varCount x : ℕ) : ℕ∞) ≤ fitCountC envOfSat A x R0 c :=
  @PCNPStep2.fitCountC_ge_envOfSat

theorem x_datum_past_two_pow_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ), ∃ f, polyBound (xa f) k < 2 ^ varCount (xa f) :=
  @PCNPStep2.datum_past_two_pow_of_growing

theorem x_ownKFitC_none_of_growing : ∀ (A : OpsS) {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d), ¬ OwnKFitC envOfSat A xa :=
  @PCNPStep2.ownKFitC_none_of_growing

theorem x_ownKFitC_envOfSat_of_bounded : ∀ (A : OpsS) {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N), OwnKFitC envOfSat A xa :=
  @PCNPStep2.ownKFitC_envOfSat_of_bounded

theorem x_ownKFitC_of_bound : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (A : OpsS) (xa : (ℕ → ℕ) → ℕ), OwnKFitC Γ A xa :=
  @PCNPStep2.ownKFitC_of_bound

theorem x_ownKFitC_envOfSat_of_among : ∀ {A : OpsS} (hA : AmongOps A) (xa : (ℕ → ℕ) → ℕ), OwnKFitC envOfSat A xa ↔ OwnKFitL envOfSat xa :=
  @PCNPStep2.ownKFitC_envOfSat_of_among

theorem x_chainC : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (A : OpsS), ¬ ClayDerivesRuleC A σ_SAT ∧ ¬ ClayDerivesRuleC A (∼σ_SAT) :=
  @PCNPStep2.chainC

theorem x_verumC : ∀ (A : OpsS), ClayDerivesRuleC A ⊤ :=
  @PCNPStep2.verumC

theorem x_charge_closes_gap : ∀ (m : ℕ) (k0 : SyntacticSemiterm ℒₒᵣ 1) (τ k1 : SyntacticTerm ℒₒᵣ), (OwnKFitW envOfSat Set.univ (exsData &m k0 τ).1 ∧ ¬ OwnKFitC envOfSat Set.univ (exsData &m k0 τ).1) ∧ (OwnKFitW envOfSat Set.univ (targetData k1).1 ∧ ¬ OwnKFitC envOfSat Set.univ (targetData k1).1) :=
  @PCNPStep2.charge_closes_gap

end LossCount

section FoldDerived

/-! folds must be derived as part of the original task; the loop as a theorem (foldDerived_iff_readDerived); chainF. -/
theorem x_subset_envClosure : ∀ (Γ : LangS) {n : ℕ} (R : Set (Fin n → Bool)), R ⊆ envClosure Γ R :=
  @PCNPStep2.subset_envClosure

theorem x_envClosure_envOfSat : ∀ {n : ℕ} (R : Set (Fin n → Bool)), envClosure envOfSat R = R :=
  @PCNPStep2.envClosure_envOfSat

theorem x_rest_eq_compTask : ∀ (x : ℕ) (R0 : Finset (Fin (varCount x) → Bool)) (i : ℕ), (↑(keptCands envOfSat (varCount x)) : Set (Fin (varCount x) → Bool)) \ envClosure envOfSat ↑R0 = compTask envOfSat x R0 i :=
  @PCNPStep2.rest_eq_compTask

theorem x_readDerived_mono : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (h : ReadDerived Γ xa b G), ∀ {b2 : (ℕ → ℕ) → ℕ} {G2 : TaskF xa}, (∀ f, b f ≤ b2 f) → (∀ f, G2 f ⊆ G f) → ReadDerived Γ xa b2 G2 :=
  @PCNPStep2.readDerived_mono

theorem x_readDerived_union : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b1 b2 : (ℕ → ℕ) → ℕ} {H1 H2 : TaskF xa} (h1 : ReadDerived Γ xa b1 H1) (h2 : ReadDerived Γ xa b2 H2), ReadDerived Γ xa (fun f => b1 f + b2 f) (fun f => H1 f ∪ H2 f) :=
  @PCNPStep2.readDerived_union

theorem x_readDerived_of_foldDerived : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (h : FoldDerived Γ xa b G), ReadDerived Γ xa b G :=
  @PCNPStep2.readDerived_of_foldDerived

theorem x_foldDerived_of_readDerived : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (h : ReadDerived Γ xa b G), FoldDerived Γ xa b G :=
  @PCNPStep2.foldDerived_of_readDerived

theorem x_foldDerived_iff_readDerived : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}, FoldDerived Γ xa b G ↔ ReadDerived Γ xa b G :=
  @PCNPStep2.foldDerived_iff_readDerived

theorem x_readDerived_envOfSat_bound : ∀ {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (h : ReadDerived envOfSat xa b G), ∀ f, (varCount (xa f) + 1) * (G f).ncard ≤ b f :=
  @PCNPStep2.readDerived_envOfSat_bound

theorem x_foldDerived_envOfSat_le : ∀ {xa : (ℕ → ℕ) → ℕ} (k : ℕ) (h : FoldDerived envOfSat xa (fun f => polyBound (xa f) k)
      (fun f => (↑(keptCands envOfSat (varCount (xa f))) : Set (Fin (varCount (xa f)) → Bool)))) (f : ℕ → ℕ), (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ polyBound (xa f) k :=
  @PCNPStep2.foldDerived_envOfSat_le

theorem x_ownKFitF_envOfSat_iff : ∀ (xa : (ℕ → ℕ) → ℕ), OwnKFitF envOfSat xa ↔ ∃ k, ∀ f, (varCount (xa f) + 1) * 2 ^ varCount (xa f) ≤ polyBound (xa f) k :=
  @PCNPStep2.ownKFitF_envOfSat_iff

theorem x_ownKFitF_none_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d), ¬ OwnKFitF envOfSat xa :=
  @PCNPStep2.ownKFitF_none_of_growing

theorem x_ownKFitF_envOfSat_of_bounded : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N), OwnKFitF envOfSat xa :=
  @PCNPStep2.ownKFitF_envOfSat_of_bounded

theorem x_ownKFitF_of_bound : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ), OwnKFitF Γ xa :=
  @PCNPStep2.ownKFitF_of_bound

theorem x_chainF : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesRuleF σ_SAT ∧ ¬ ClayDerivesRuleF (∼σ_SAT) :=
  @PCNPStep2.chainF

theorem x_verumF : ClayDerivesRuleF ⊤ :=
  @PCNPStep2.verumF

end FoldDerived

section ReadStepCount

/-! the read step counts the target's required 1-bit computation per candidate on the official model (readStepsG); folds add nothing; chainG. -/
theorem x_verdictStep_pos : ∀ (x : ℕ) (t : Fin (varCount x) → Bool), (1 : ℕ∞) ≤ fitSteps Bool (envInput x) (verdictCells x t) :=
  @PCNPStep2.verdictStep_pos

theorem x_readSteps_le_tM : ∀ (x : ℕ) (R : Finset (Fin (varCount x) → Bool)) (M : Env.TuringMachine Bool) (h : ∃ n, tapeLen (Env.init M (envInput x)) + ∑ t ∈ R, verdictCells x t ≤ tapeLen (Env.run M (envInput x) n)), (R.card : ℕ∞) ≤ Env.tM M (envInput x) :=
  @PCNPStep2.readSteps_le_tM

theorem x_readStepsG_eq : ∀ (x : ℕ) (R : Finset (Fin (varCount x) → Bool)), readStepsG x R = R.card :=
  @PCNPStep2.readStepsG_eq

theorem x_readCostG_iff : ∀ (x : ℕ) (R : Finset (Fin (varCount x) → Bool)) (c d : ℕ), readStepsG x R + (c : ℕ∞) ≤ (d : ℕ∞) ↔ R.card + c ≤ d :=
  @PCNPStep2.readCostG_iff

theorem x_readDerivedG_mono : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (h : ReadDerivedG Γ xa b G), ∀ {b2 : (ℕ → ℕ) → ℕ} {G2 : TaskF xa}, (∀ f, b f ≤ b2 f) → (∀ f, G2 f ⊆ G f) → ReadDerivedG Γ xa b2 G2 :=
  @PCNPStep2.readDerivedG_mono

theorem x_readDerivedG_union : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b1 b2 : (ℕ → ℕ) → ℕ} {H1 H2 : TaskF xa} (h1 : ReadDerivedG Γ xa b1 H1) (h2 : ReadDerivedG Γ xa b2 H2), ReadDerivedG Γ xa (fun f => b1 f + b2 f) (fun f => H1 f ∪ H2 f) :=
  @PCNPStep2.readDerivedG_union

theorem x_readDerivedG_of_foldDerivedG : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (h : FoldDerivedG Γ xa b G), ReadDerivedG Γ xa b G :=
  @PCNPStep2.readDerivedG_of_foldDerivedG

theorem x_foldDerivedG_of_readDerivedG : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (h : ReadDerivedG Γ xa b G), FoldDerivedG Γ xa b G :=
  @PCNPStep2.foldDerivedG_of_readDerivedG

theorem x_foldDerivedG_iff_readDerivedG : ∀ {Γ : LangS} {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa}, FoldDerivedG Γ xa b G ↔ ReadDerivedG Γ xa b G :=
  @PCNPStep2.foldDerivedG_iff_readDerivedG

theorem x_readDerivedG_envOfSat_bound : ∀ {xa : (ℕ → ℕ) → ℕ} {b : (ℕ → ℕ) → ℕ} {G : TaskF xa} (h : ReadDerivedG envOfSat xa b G), ∀ f, (G f).ncard ≤ b f :=
  @PCNPStep2.readDerivedG_envOfSat_bound

theorem x_foldDerivedG_envOfSat_le : ∀ {xa : (ℕ → ℕ) → ℕ} (k : ℕ) (h : FoldDerivedG envOfSat xa (fun f => polyBound (xa f) k)
      (fun f => (↑(keptCands envOfSat (varCount (xa f))) : Set (Fin (varCount (xa f)) → Bool)))) (f : ℕ → ℕ), 2 ^ varCount (xa f) ≤ polyBound (xa f) k :=
  @PCNPStep2.foldDerivedG_envOfSat_le

theorem x_ownKFitG_envOfSat_iff : ∀ (xa : (ℕ → ℕ) → ℕ), OwnKFitG envOfSat xa ↔ ∃ k, ∀ f, 2 ^ varCount (xa f) ≤ polyBound (xa f) k :=
  @PCNPStep2.ownKFitG_envOfSat_iff

theorem x_datum_past_count_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ), ∃ f, polyBound (xa f) k < 2 ^ varCount (xa f) :=
  @PCNPStep2.datum_past_count_of_growing

theorem x_ownKFitG_none_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d), ¬ OwnKFitG envOfSat xa :=
  @PCNPStep2.ownKFitG_none_of_growing

theorem x_ownKFitG_envOfSat_of_bounded : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N), OwnKFitG envOfSat xa :=
  @PCNPStep2.ownKFitG_envOfSat_of_bounded

theorem x_ownKFitG_of_bound : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ), OwnKFitG Γ xa :=
  @PCNPStep2.ownKFitG_of_bound

theorem x_chainG : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesRuleG σ_SAT ∧ ¬ ClayDerivesRuleG (∼σ_SAT) :=
  @PCNPStep2.chainG

theorem x_verumG : ClayDerivesRuleG ⊤ :=
  @PCNPStep2.verumG

end ReadStepCount

section LossTheorem

/-! the loss as a theorem (target-sensitivity, settlesAt_envOfSat_iff); the rule names the task by the target (OwnKFitH); chainH. -/
theorem x_ptCons_inst : ∀ {m : ℕ} (t : Fin m → Bool), InstOf envOfSat (ptCons t) :=
  @PCNPStep2.ptCons_inst

theorem x_offCons_inst : ∀ {m : ℕ} (t : Fin m → Bool) (j0 : Fin m), InstOf envOfSat (offCons t j0) :=
  @PCNPStep2.offCons_inst

theorem x_mem_solSet_ptCons : ∀ {m : ℕ} (t u : Fin m → Bool), u ∈ solSet (ptCons t) ↔ u = t :=
  @PCNPStep2.mem_solSet_ptCons

theorem x_not_mem_solSet_offCons : ∀ {m : ℕ} (t : Fin m → Bool) (j0 : Fin m) (u : Fin m → Bool), u ∉ solSet (offCons t j0) :=
  @PCNPStep2.not_mem_solSet_offCons

theorem x_targetSensitive_envOfSat : ∀ {m : ℕ} (j0 : Fin m) (t : Fin m → Bool), ∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ (∀ u, u ≠ t → u ∉ solSet cs ∧ u ∉ solSet cs') ∧ t ∈ solSet cs ∧ t ∉ solSet cs' ∧ (∃ u, u ∈ solSet cs) ∧ ¬ (∃ u, u ∈ solSet cs') :=
  @PCNPStep2.targetSensitive_envOfSat

theorem x_notSupplied_envOfSat : ∀ {m : ℕ} (t : Fin m → Bool), ¬ Clo envOfSat ((Set.univ : Set (Fin m → Bool)) \ {t}) t :=
  @PCNPStep2.notSupplied_envOfSat

theorem x_settlesAt_envOfSat_iff : ∀ {m : ℕ} (B : Finset (Fin m → Bool)), SettlesAt envOfSat B ↔ B = Finset.univ :=
  @PCNPStep2.settlesAt_envOfSat_iff

theorem x_targetRequires_envOfSat : ∀ {m : ℕ} (t : Fin m → Bool), TargetRequires envOfSat t :=
  @PCNPStep2.targetRequires_envOfSat

theorem x_required_subset_kept : ∀ (Γ : LangS) {m : ℕ} {t : Fin m → Bool} (h : TargetRequires Γ t), t ∈ keptCands Γ m :=
  @PCNPStep2.required_subset_kept

open Classical in
theorem x_keptCands_envOfSat_eq_required : ∀ (m : ℕ), keptCands envOfSat m = Finset.univ.filter (fun t : Fin m → Bool => TargetRequires envOfSat t) :=
  @PCNPStep2.keptCands_envOfSat_eq_required

theorem x_settle_readSteps_envOfSat : ∀ (x : ℕ) {R : Finset (Fin (varCount x) → Bool)} (h : SettlesAt envOfSat R), readStepsG x R = 2 ^ varCount x :=
  @PCNPStep2.settle_readSteps_envOfSat

theorem x_foldDerivedH_envOfSat_le : ∀ {xa : (ℕ → ℕ) → ℕ} (k : ℕ) (S : ∀ f, Finset (Fin (varCount (xa f)) → Bool)) (hS : ∀ f, SettlesAt envOfSat (S f)) (h : FoldDerivedG envOfSat xa (fun f => polyBound (xa f) k)
      (fun f => (↑(S f) : Set (Fin (varCount (xa f)) → Bool)))) (f : ℕ → ℕ), 2 ^ varCount (xa f) ≤ polyBound (xa f) k :=
  @PCNPStep2.foldDerivedH_envOfSat_le

theorem x_ownKFitH_envOfSat_iff : ∀ (xa : (ℕ → ℕ) → ℕ), OwnKFitH envOfSat xa ↔ ∃ k, ∀ f, 2 ^ varCount (xa f) ≤ polyBound (xa f) k :=
  @PCNPStep2.ownKFitH_envOfSat_iff

theorem x_ownKFitH_none_of_growing : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d), ¬ OwnKFitH envOfSat xa :=
  @PCNPStep2.ownKFitH_none_of_growing

theorem x_ownKFitH_envOfSat_of_bounded : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ N, ∀ f, inputLen (xa f) ≤ N), OwnKFitH envOfSat xa :=
  @PCNPStep2.ownKFitH_envOfSat_of_bounded

open Classical in
theorem x_required_card_le_of_bound : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (m : ℕ), (Finset.univ.filter (fun t : Fin m → Bool => TargetRequires Γ t)).card ≤ m + 2 :=
  @PCNPStep2.required_card_le_of_bound

theorem x_ownKFitH_of_bound : ∀ {Γ : LangS} (hΓ : ∀ m, (keptCands Γ m).card ≤ m + 2) (xa : (ℕ → ℕ) → ℕ), OwnKFitH Γ xa :=
  @PCNPStep2.ownKFitH_of_bound

theorem x_chainH : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesRuleH σ_SAT ∧ ¬ ClayDerivesRuleH (∼σ_SAT) :=
  @PCNPStep2.chainH

theorem x_verumH : ClayDerivesRuleH ⊤ :=
  @PCNPStep2.verumH

end LossTheorem

section DatumSettles

/-! datum-own settling conditions; two-sided blocks 3-SAT and 2-SAT alike, one-sided blocks nothing; no new main chain. -/
theorem x_unsatCNF_vars : ∀ (N : ℕ), (unsatCNF N).vars = 0 :: List.range (N + 1) :=
  @PCNPStep2.unsatCNF_vars

theorem x_varC_unsatCNF : ∀ (N : ℕ), varC (unsatCNF N) = N + 1 :=
  @PCNPStep2.varC_unsatCNF

theorem x_unsatCNF_unit : ∀ (N : ℕ), ∀ c ∈ unsatCNF N, c.length = 1 :=
  @PCNPStep2.unsatCNF_unit

theorem x_not_satisfiable_unsatCNF : ∀ (N : ℕ), ¬ (unsatCNF N).Satisfiable :=
  @PCNPStep2.not_satisfiable_unsatCNF

theorem x_length_unsatCNF : ∀ (N : ℕ), (encCNF (unsatCNF N)).length ≤ (encCNF (unitCNF (N + 1))).length + 100 :=
  @PCNPStep2.length_unsatCNF

theorem x_unsatCNF_poly : ∀ (N : ℕ), inputLen (encode (encCNF (unsatCNF N))) ≤ (varCount (encode (encCNF (unsatCNF N))) + 1) ^ 7 :=
  @PCNPStep2.unsatCNF_poly

theorem x_verdict_unsatData : ∀ (N : ℕ) (t : Fin (varCount (encode (encCNF (unsatCNF N)))) → Bool), verdict (encode (encCNF (unsatCNF N))) t = false :=
  @PCNPStep2.verdict_unsatData

theorem x_unsatData_growing : ∃ d : ℕ, ∀ M : ℕ, ∃ f : ℕ → ℕ, M ≤ varCount (encode (encCNF (unsatCNF (f 0)))) ∧ inputLen (encode (encCNF (unsatCNF (f 0)))) ≤ (varCount (encode (encCNF (unsatCNF (f 0)))) + 1) ^ d :=
  @PCNPStep2.unsatData_growing

theorem x_settlesOwn2_univ_of_idem : ∀ {Γ : LangS} (hI : IdemOps Γ) {x : ℕ} (hx : ¬ SatNat x) {B : Finset (Fin (varCount x) → Bool)} (hB : SettlesOwn2 Γ x B), B = Finset.univ :=
  @PCNPStep2.settlesOwn2_univ_of_idem

theorem x_idem_of_consts : ∀ {Γ : LangS} (h : ∀ b : Bool, ∃ w, ∃ R : (Fin w → Bool) → Bool, ⟨w, R⟩ ∈ Γ ∧ ∀ a, R (fun _ => a) = (a == b)), IdemOps Γ :=
  @PCNPStep2.idem_of_consts

theorem x_idem_envOfSat : IdemOps envOfSat :=
  @PCNPStep2.idem_envOfSat

theorem x_clauseRel2_const : ∀ (a b : Bool), clauseRel (w := 2) (fun _ => b) (fun _ => a) = (a == b) :=
  @PCNPStep2.clauseRel2_const

theorem x_idem_twoLangS : IdemOps twoLangS :=
  @PCNPStep2.idem_twoLangS

theorem x_perInput2_readSteps : ∀ {Γ : LangS} (hI : IdemOps Γ) (N : ℕ) {B : Finset (Fin (varCount (encode (encCNF (unsatCNF N)))) → Bool)} (hB : SettlesOwn2 Γ (encode (encCNF (unsatCNF N))) B), readStepsG (encode (encCNF (unsatCNF N))) B = 2 ^ varCount (encode (encCNF (unsatCNF N))) :=
  @PCNPStep2.perInput2_readSteps

theorem x_perInput2_none_of_idem : ∀ {Γ : LangS} (hI : IdemOps Γ), ¬ ∃ k, ∀ N, ∃ B, SettlesOwn2 Γ (encode (encCNF (unsatCNF N))) B ∧ readStepsG (encode (encCNF (unsatCNF N))) B ≤ (polyBound (encode (encCNF (unsatCNF N))) k : ℕ∞) :=
  @PCNPStep2.perInput2_none_of_idem

theorem x_perInput2_blocks_envOfSat : ¬ ∃ k, ∀ N, ∃ B, SettlesOwn2 envOfSat (encode (encCNF (unsatCNF N))) B ∧ readStepsG (encode (encCNF (unsatCNF N))) B ≤ (polyBound (encode (encCNF (unsatCNF N))) k : ℕ∞) :=
  @PCNPStep2.perInput2_blocks_envOfSat

theorem x_perInput2_blocks_twoLangS : ¬ ∃ k, ∀ N, ∃ B, SettlesOwn2 twoLangS (encode (encCNF (unsatCNF N))) B ∧ readStepsG (encode (encCNF (unsatCNF N))) B ≤ (polyBound (encode (encCNF (unsatCNF N))) k : ℕ∞) :=
  @PCNPStep2.perInput2_blocks_twoLangS

theorem x_settlesOwn1_card_le_one : ∀ (x : ℕ), ∃ B, B.card ≤ 1 ∧ SettlesOwn1 x B :=
  @PCNPStep2.settlesOwn1_card_le_one

theorem x_perInput1_fits_envOfSat : ∃ k, ∀ x, ∃ B, SettlesOwn1 x B ∧ readStepsG x B ≤ (polyBound x k : ℕ∞) :=
  @PCNPStep2.perInput1_fits_envOfSat

end DatumSettles

section SettlesPerInstance

/-! SettlesAt = per instance + the same read set at every instance; the latter is not derived from M, k and the environment being fixed for all inputs (instRule_small, selRule_fits, gap_envOfSat). -/
theorem x_envSupplies_all_inst : ∀ {Γ : LangS} {r : ℕ} {f : (Fin r → Bool) → Bool} (hf : ClosedS Γ f) {m : ℕ}, ∀ cs : List (Cons m), InstOf Γ cs → ∀ s : Fin r → Fin m → Bool, (∀ i, s i ∈ solSet cs) → colApply f s ∈ solSet cs :=
  @PCNPStep2.envSupplies_all_inst

theorem x_envOfSat_supplies_nothing : ∀ {m : ℕ} (B : Set (Fin m → Bool)) (t : Fin m → Bool), Clo envOfSat B t ↔ t ∈ B :=
  @PCNPStep2.envOfSat_supplies_nothing

theorem x_settlesAt_iff_oblivious : ∀ (Γ : LangS) {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool)), ((∀ cs, InstOf Γ cs → SettlesInst Γ cs (sel cs)) ∧ ∀ cs cs', sel cs = sel cs') ↔ (SettlesAt Γ (sel []) ∧ ∀ cs, sel cs = sel []) :=
  @PCNPStep2.settlesAt_iff_oblivious

theorem x_instRule_small : ∀ (Γ : LangS) (m : ℕ), ∃ sel : List (Cons m) → Finset (Fin m → Bool), ∀ cs, (sel cs).card ≤ 1 ∧ SettlesInst Γ cs (sel cs) :=
  @PCNPStep2.instRule_small

theorem x_gap_envOfSat : ∀ (m : ℕ), (∀ sel : List (Cons m) → Finset (Fin m → Bool), (∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs)) → (∀ cs cs', sel cs = sel cs') → ∀ cs, (sel cs).card = 2 ^ m) ∧ ∃ sel : List (Cons m) → Finset (Fin m → Bool), ∀ cs, (sel cs).card ≤ 1 ∧ SettlesInst envOfSat cs (sel cs) :=
  @PCNPStep2.gap_envOfSat

theorem x_oblivious_twoLangS : ∀ (m : ℕ), ∃ C : Finset (Fin m → Bool), C.card ≤ m + 2 ∧ ∀ cs, InstOf twoLangS cs → SettlesInst twoLangS cs C :=
  @PCNPStep2.oblivious_twoLangS

theorem x_selRule_spec : ∀ (x : ℕ), (selRule x).card ≤ 1 ∧ SettlesOwn1 x (selRule x) :=
  @PCNPStep2.selRule_spec

theorem x_selRule_fits : ∀ (x : ℕ), readStepsG x (selRule x) ≤ (polyBound x 1 : ℕ∞) :=
  @PCNPStep2.selRule_fits

end SettlesPerInstance

section RequiredTask

/-! necessity of the compensation for 3-SAT for any rule reading fewer than 2^m (secondCompression_necessary_envOfSat); 2-SAT control; the compensation task is the target task at every round (chainI); neither end. -/
theorem x_settlesInst_ptCons_iff : ∀ {m : ℕ} (t : Fin m → Bool) (B : Finset (Fin m → Bool)), SettlesInst envOfSat (ptCons t) B ↔ t ∈ B :=
  @PCNPStep2.settlesInst_ptCons_iff

theorem x_readSet_point : ∀ {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool)) (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs)) (t : Fin m → Bool), t ∈ sel (ptCons t) :=
  @PCNPStep2.readSet_point

theorem x_envOfSat_cannot_supply : ∀ {m : ℕ} (C : Finset (Fin m → Bool)) (t : Fin m → Bool) (ht : t ∉ C), ¬ SettlesInst envOfSat (ptCons t) C :=
  @PCNPStep2.envOfSat_cannot_supply

theorem x_secondCompression_necessary_envOfSat : ∀ {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool)) (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs)) (hsmall : ∃ cs0, InstOf envOfSat cs0 ∧ (sel cs0).card < 2 ^ m), (∃ cs cs', InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ sel cs ≠ sel cs') ∧ ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → ∃ t, t ∉ C ∧ ¬ SettlesInst envOfSat (ptCons t) C ∧ SettlesInst envOfSat (ptCons t) (sel (ptCons t)) ∧ t ∈ sel (ptCons t) :=
  @PCNPStep2.secondCompression_necessary_envOfSat

theorem x_lt_two_pow_of_three : ∀ {m : ℕ} (hm : 3 ≤ m), m + 2 < 2 ^ m :=
  @PCNPStep2.lt_two_pow_of_three

theorem x_control_twoLangS : ∀ {m : ℕ} (hm : 3 ≤ m), ∃ C : Finset (Fin m → Bool), C.card ≤ m + 2 ∧ C.card < 2 ^ m ∧ ∀ cs, InstOf twoLangS cs → SettlesInst twoLangS cs C :=
  @PCNPStep2.control_twoLangS

theorem x_compTaskI_same : ∀ {m : ℕ} (C : Finset (Fin m → Bool)) (i : ℕ), compTaskI C i = compTaskI C 0 :=
  @PCNPStep2.compTaskI_same

theorem x_compTaskI_iff_target : ∀ {m : ℕ} (C : Finset (Fin m → Bool)) (i : ℕ) (t : Fin m → Bool), t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C :=
  @PCNPStep2.compTaskI_iff_target

theorem x_compTaskI_open : ∀ {m : ℕ} {C : Finset (Fin m → Bool)} (hc : C.card < 2 ^ m) (i : ℕ), (compTaskI C i).Nonempty :=
  @PCNPStep2.compTaskI_open

theorem x_chainI : ∀ {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool)) (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs)) (hsmall : ∃ cs0, InstOf envOfSat cs0 ∧ (sel cs0).card < 2 ^ m), (∃ cs cs', InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ sel cs ≠ sel cs') ∧ ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧ (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧ ∀ i t, t ∈ compTaskI C i → t ∈ sel (ptCons t) :=
  @PCNPStep2.chainI

theorem x_verumI : ClayDerivesRuleH ⊤ :=
  @PCNPStep2.verumI

theorem x_requiredTask_necessary_envOfSat : ∀ {m : ℕ} (sel : List (Cons m) → Finset (Fin m → Bool)) (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (sel cs)) (hsmall : ∃ cs0, InstOf envOfSat cs0 ∧ (sel cs0).card < 2 ^ m), (∃ cs cs', InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ sel cs ≠ sel cs') ∧ ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → ∃ t, t ∉ C ∧ ¬ SettlesInst envOfSat (ptCons t) C ∧ SettlesInst envOfSat (ptCons t) (sel (ptCons t)) ∧ t ∈ sel (ptCons t) :=
  @PCNPStep2.requiredTask_necessary_envOfSat

end RequiredTask

section SearchFromDecision

/-! search from a decider correct on every input; its read sets settle the target at every 3-SAT instance (premise of readSet_point / chainI), {t} at ptCons t; m questions, each of length at most 8n^2+12n; unsatisfiable instances require nothing; chainJ; neither end. -/
theorem x_vars_append : ∀ (φ ψ : CNF ℕ), (φ ++ ψ).vars = φ.vars ++ ψ.vars :=
  @PCNPStep2.vars_append

theorem x_vars_fixCNF : ∀ (ls : List (ℕ × Bool)), (fixCNF ls).vars = ls.map Prod.fst :=
  @PCNPStep2.vars_fixCNF

theorem x_fixCNF_append : ∀ (a b : List (ℕ × Bool)), fixCNF (a ++ b) = fixCNF a ++ fixCNF b :=
  @PCNPStep2.fixCNF_append

theorem x_restricts_refl : ∀ (φ : CNF ℕ), Restricts φ φ :=
  @PCNPStep2.restricts_refl

theorem x_dedup_vars_restrict : ∀ {φ : CNF ℕ} {ls : List (ℕ × Bool)} (hv : ∀ l ∈ ls, l.1 ∈ φ.vars.dedup) (v : ℕ), v ∈ (φ ++ fixCNF ls).vars.dedup ↔ v ∈ φ.vars.dedup :=
  @PCNPStep2.dedup_vars_restrict

theorem x_varC_restrict : ∀ {φ ψ : CNF ℕ} (h : Restricts φ ψ), varC ψ = varC φ :=
  @PCNPStep2.varC_restrict

theorem x_encCNF_cons_length : ∀ (c : Clause ℕ) (l : CNF ℕ), (encCNF (c :: l)).length = (encCNF l).length + 2 * ((Encoding.encList (Turing.MultiTapeTM.encPair Encoding.encNat Encoding.encBool)) c).length + 1 :=
  @PCNPStep2.encCNF_cons_length

theorem x_encCNF_append_length : ∀ (a b : CNF ℕ), (encCNF (a ++ b)).length = (encCNF a).length + (encCNF b).length :=
  @PCNPStep2.encCNF_append_length

theorem x_encClause_singleton_length : ∀ (l : ℕ × Bool), ((Encoding.encList (Turing.MultiTapeTM.encPair Encoding.encNat Encoding.encBool)) [l]).length = 4 * l.1.size + 5 :=
  @PCNPStep2.encClause_singleton_length

theorem x_size_le_encCNF : ∀ {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars), v.size ≤ (encCNF φ).length :=
  @PCNPStep2.size_le_encCNF

theorem x_encCNF_fixCNF_le : ∀ {φ : CNF ℕ} (ls : List (ℕ × Bool)) (hv : ∀ l ∈ ls, l.1 ∈ φ.vars.dedup), (encCNF (fixCNF ls)).length ≤ ls.length * (8 * (encCNF φ).length + 11) :=
  @PCNPStep2.encCNF_fixCNF_le

theorem x_eval_fixCNF : ∀ (σ : ℕ → Bool) (ls : List (ℕ × Bool)), (fixCNF ls).eval σ = true ↔ ∀ l ∈ ls, σ l.1 = l.2 :=
  @PCNPStep2.eval_fixCNF

theorem x_eval_restrict : ∀ (σ : ℕ → Bool) (φ : CNF ℕ) (ls : List (ℕ × Bool)), (φ ++ fixCNF ls).eval σ = true ↔ φ.eval σ = true ∧ ∀ l ∈ ls, σ l.1 = l.2 :=
  @PCNPStep2.eval_restrict

theorem x_srchQueries_length : ∀ (D : ℕ → Bool) (φ : CNF ℕ) (vs : List ℕ) (ls : List (ℕ × Bool)), (srchQueries D φ vs ls).length = vs.length :=
  @PCNPStep2.srchQueries_length

theorem x_srch_fst : ∀ (D : ℕ → Bool) (φ : CNF ℕ) (vs : List ℕ) (ls : List (ℕ × Bool)), (srch D φ vs ls).map Prod.fst = ls.map Prod.fst ++ vs :=
  @PCNPStep2.srch_fst

theorem x_srchQueries_shape : ∀ (D : ℕ → Bool) (φ : CNF ℕ) (vs : List ℕ) (ls : List (ℕ × Bool)), ∀ q ∈ srchQueries D φ vs ls, ∃ L : List (ℕ × Bool), q = qDatum φ L ∧ L.length ≤ ls.length + vs.length ∧ ∀ l ∈ L, l ∈ ls ∨ l.1 ∈ vs :=
  @PCNPStep2.srchQueries_shape

theorem x_srch_sat : ∀ {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ) (vs : List ℕ) (ls : List (ℕ × Bool)) (h : (φ ++ fixCNF ls).Satisfiable), (φ ++ fixCNF (srch D φ vs ls)).Satisfiable :=
  @PCNPStep2.srch_sat

theorem x_srchCand_spec : ∀ {D : ℕ → Bool} (φ : CNF ℕ) (h : (φ ++ fixCNF (srchPairs D φ)).Satisfiable), ∃ σ : ℕ → Bool, (φ ++ fixCNF (srchPairs D φ)).eval σ = true ∧ ∀ i, srchCand D φ i = σ (φ.vars.dedup.get i) :=
  @PCNPStep2.srchCand_spec

theorem x_srchCand_eq_of_mem : ∀ {D : ℕ → Bool} (φ : CNF ℕ) (h : (φ ++ fixCNF (srchPairs D φ)).Satisfiable) (i : Fin (varC φ)) (b : Bool) (hb : (φ.vars.dedup.get i, b) ∈ srchPairs D φ), srchCand D φ i = b :=
  @PCNPStep2.srchCand_eq_of_mem

theorem x_srch_sound : ∀ {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ) (hφ : φ.Satisfiable), φ.eval (extendA φ (srchCand D φ)) = true :=
  @PCNPStep2.srch_sound

theorem x_srch_queries_eq : ∀ (D : ℕ → Bool) (φ : CNF ℕ), (srchQueries D φ φ.vars.dedup []).length = varC φ :=
  @PCNPStep2.srch_queries_eq

theorem x_srch_queryLen_le : ∀ (D : ℕ → Bool) (φ : CNF ℕ), ∀ q ∈ srchQueries D φ φ.vars.dedup [], inputLen q ≤ 8 * inputLen (encode (encCNF φ)) ^ 2 + 12 * inputLen (encode (encCNF φ)) :=
  @PCNPStep2.srch_queryLen_le

theorem x_machineD_decides : ∀ {e k : ℕ} (h : FitsWith SatNat e k), DecidesSat (machineD e k) :=
  @PCNPStep2.machineD_decides

theorem x_decider_settles : ∀ {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ), (φ.Satisfiable → ∃ t ∈ deciderRead D φ, φ.eval (extendA φ t) = true) ∧ (¬ φ.Satisfiable → ∀ t : Fin (varC φ) → Bool, φ.eval (extendA φ t) = false) :=
  @PCNPStep2.decider_settles

theorem x_pointCNF_eq_fix : ∀ (m : ℕ) (t : Fin m → Bool), pointCNF m t = fixCNF ((List.finRange m).map fun j : Fin m => ((j : ℕ), t j)) :=
  @PCNPStep2.pointCNF_eq_fix

theorem x_vars_pointCNF : ∀ (m : ℕ) (t : Fin m → Bool), (pointCNF m t).vars = List.range m :=
  @PCNPStep2.vars_pointCNF

theorem x_varC_pointCNF : ∀ (m : ℕ) (t : Fin m → Bool), varC (pointCNF m t) = m :=
  @PCNPStep2.varC_pointCNF

theorem x_pointCNF_sol_iff : ∀ (m : ℕ) (t : Fin m → Bool) (u : Fin (varC (pointCNF m t)) → Bool), (pointCNF m t).eval (extendA _ u) = true ↔ ∀ i, u i = t (Fin.cast (varC_pointCNF m t) i) :=
  @PCNPStep2.pointCNF_sol_iff

theorem x_decider_yields_point : ∀ {D : ℕ → Bool} (hD : DecidesSat D) (m : ℕ) (t : Fin m → Bool), ∀ i, srchCand D (pointCNF m t) i = t (Fin.cast (varC_pointCNF m t) i) :=
  @PCNPStep2.decider_yields_point

theorem x_clauseRel_of_cnf : ∀ {m : ℕ} (c : Cons m) (h : (⟨c.w, c.R⟩ : Σ w : ℕ, (Fin w → Bool) → Bool) ∈ cnfLangS), ∃ s : Fin c.w → Bool, c.R = clauseRel s :=
  @PCNPStep2.clauseRel_of_cnf

theorem x_consClause_eval : ∀ {m : ℕ} (c : Cons m) (hc : ∃ s : Fin c.w → Bool, c.R = clauseRel s) (σ : ℕ → Bool), Clause.eval σ (consClause c) = c.R (fun j => σ (c.sc j)) :=
  @PCNPStep2.consClause_eval

theorem x_consCNF_eval : ∀ {m : ℕ} {cs : List (Cons m)} (hI : InstOf envOfSat cs) (σ : ℕ → Bool), (consCNF cs).eval σ = true ↔ (fun j : Fin m => σ j) ∈ solSet cs :=
  @PCNPStep2.consCNF_eval

theorem x_deciderSel_card : ∀ (D : ℕ → Bool) {m : ℕ} (cs : List (Cons m)), (deciderSel D cs).card = 1 :=
  @PCNPStep2.deciderSel_card

theorem x_deciderSel_settles : ∀ {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (cs : List (Cons m)) (hI : InstOf envOfSat cs), SettlesInst envOfSat cs (deciderSel D cs) :=
  @PCNPStep2.deciderSel_settles

theorem x_unsat_requires_nothing : ∀ (Γ : LangS) {m : ℕ} (cs : List (Cons m)) (h : ¬ ∃ t, t ∈ solSet cs) (B : Finset (Fin m → Bool)), SettlesInst Γ cs B :=
  @PCNPStep2.unsat_requires_nothing

theorem x_deciderSel_ptCons : ∀ {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (t : Fin m → Bool), deciderSel D (ptCons t) = {t} :=
  @PCNPStep2.deciderSel_ptCons

theorem x_targetD_decides : DecidesSat targetD :=
  @PCNPStep2.targetD_decides

theorem x_chainJ : ∀ {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (hm : 1 ≤ m), (∀ cs : List (Cons m), InstOf envOfSat cs → SettlesInst envOfSat cs (deciderSel D cs)) ∧ (∀ cs : List (Cons m), (deciderSel D cs).card = 1) ∧ (∀ t : Fin m → Bool, deciderSel D (ptCons t) = {t}) ∧ (∀ φ : CNF ℕ, (srchQueries D φ φ.vars.dedup []).length = varC φ ∧ ∀ q ∈ srchQueries D φ φ.vars.dedup [], inputLen q ≤ 8 * inputLen (encode (encCNF φ)) ^ 2 + 12 * inputLen (encode (encCNF φ))) ∧ (∀ (cs : List (Cons m)) (B : Finset (Fin m → Bool)), (¬ ∃ t, t ∈ solSet cs) → SettlesInst envOfSat cs B) ∧ ((∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ deciderSel D cs ≠ deciderSel D cs') ∧ ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧ (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧ ∀ i t, t ∈ compTaskI C i → t ∈ deciderSel D (ptCons t)) :=
  @PCNPStep2.chainJ

theorem x_chainJ_target : ∀ {m : ℕ} (hm : 1 ≤ m), (∀ cs : List (Cons m), InstOf envOfSat cs → SettlesInst envOfSat cs (deciderSel targetD cs)) ∧ ∀ t : Fin m → Bool, deciderSel targetD (ptCons t) = {t} :=
  @PCNPStep2.chainJ_target

theorem x_chainJ_machine : ∀ {e k m : ℕ} (hfit : FitsWith SatNat e k) (hm : 1 ≤ m), (∀ φ : CNF ℕ, ∀ q ∈ srchQueries (machineD e k) φ φ.vars.dedup [], (machineD e k q = true ↔ acceptsWithin e q (polyBound q k)) ∧ (acceptsWithin e q (polyBound q k) ↔ SatNat q)) ∧ ∀ t : Fin m → Bool, deciderSel (machineD e k) (ptCons t) = {t} :=
  @PCNPStep2.chainJ_machine

theorem x_verumJ : ClayDerivesRuleH ⊤ :=
  @PCNPStep2.verumJ

end SearchFromDecision

section SearchMachine

/-! the search as one official machine (srchK_machine: one e', one K, |x|^K+K official steps, output meets the formula on satisfiable inputs when e fits SatNat at k, stated not claimed); faithful translation of every constraint instance of every environment (consCNFAll_eval); chainK; neither end. -/
theorem x_poly_vars : Turing.MultiTapeTM.ComputableInPolyTime (fun φ : CNF ℕ => φ.vars) encCNF (Encoding.encList Encoding.encNat) :=
  @PCNPStep2.poly_vars

theorem x_poly_stepK : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ), Turing.MultiTapeTM.ComputableInPolyTime (fun p : (CNF ℕ × List (ℕ × Bool)) × ℕ => stepK d k p.1.1 p.1.2 p.2) (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encCNF encPairs) Encoding.encNat) encPairs :=
  @PCNPStep2.poly_stepK

theorem x_encPairs_snoc_length : ∀ (ls : List (ℕ × Bool)) (v : ℕ) (b : Bool), (encPairs (ls ++ [(v, b)])).length = (encPairs ls).length + 4 * v.size + 5 :=
  @PCNPStep2.encPairs_snoc_length

theorem x_stepK_growth : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ) (φ : CNF ℕ) (ls : List (ℕ × Bool)) (v : ℕ) (hv : v ∈ φ.vars), (encPairs (stepK d k φ ls v)).length ≤ (encPairs ls).length + (4 * (encCNF φ).length + 5) :=
  @PCNPStep2.stepK_growth

theorem x_poly_srchK : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ), Turing.MultiTapeTM.ComputableInPolyTime (srchK d k) encCNF encPairs :=
  @PCNPStep2.poly_srchK

theorem x_poly_srchBits : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ), Turing.MultiTapeTM.ComputableInPolyTime (srchBits d k) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
  @PCNPStep2.poly_srchBits

theorem x_srchK_machine : ∀ (d : Turing.MultiTapeTM.Universal.Desc) (k : ℕ), ∃ e' K : ℕ, ∀ w : List Bool, outputsWithin e' (encode w) (polyBound (encode w) K) (srchBits d k w) :=
  @PCNPStep2.srchK_machine

theorem x_machineB_iff : ∀ (e k x : ℕ), machineB e k x = true ↔ acceptsWithin e x (polyBound x k) :=
  @PCNPStep2.machineB_iff

theorem x_machineB_decides : ∀ {e k : ℕ} (h : FitsWith SatNat e k), DecidesSat (machineB e k) :=
  @PCNPStep2.machineB_decides

theorem x_accCNF_eq : ∀ {e k : ℕ} {d : Turing.MultiTapeTM.Universal.Desc} (hd : decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d) (ψ : CNF ℕ), accCNF d k ψ = machineB e k (encode (encCNF ψ)) :=
  @PCNPStep2.accCNF_eq

theorem x_foldl_stepK_eq : ∀ {e k : ℕ} {d : Turing.MultiTapeTM.Universal.Desc} (hd : decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d) (φ : CNF ℕ), ∀ (vs : List ℕ) (ls : List (ℕ × Bool)), vs.foldl (stepK d k φ) ls = srch (machineB e k) φ vs ls :=
  @PCNPStep2.foldl_stepK_eq

theorem x_srchK_eq_srch : ∀ {e k : ℕ} {d : Turing.MultiTapeTM.Universal.Desc} (hd : decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d) (φ : CNF ℕ), srchK d k φ = srch (machineB e k) φ φ.vars [] :=
  @PCNPStep2.srchK_eq_srch

theorem x_lookup_mem : ∀ (L : List (ℕ × Bool)) (v : ℕ) (h : v ∈ L.map Prod.fst), ∃ b, L.lookup v = some b ∧ (v, b) ∈ L :=
  @PCNPStep2.lookup_mem

theorem x_eval_asgOf : ∀ {φ : CNF ℕ} {L : List (ℕ × Bool)} (hs : (φ ++ fixCNF L).Satisfiable) (hcov : ∀ v ∈ φ.vars, v ∈ L.map Prod.fst), φ.eval (asgOf L) = true :=
  @PCNPStep2.eval_asgOf

theorem x_srch_asg : ∀ {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ) (hφ : φ.Satisfiable), φ.eval (asgOf (srch D φ φ.vars [])) = true :=
  @PCNPStep2.srch_asg

theorem x_srchK_sound : ∀ {e k : ℕ} {d : Turing.MultiTapeTM.Universal.Desc} (hfit : FitsWith SatNat e k) (hd : decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d) (φ : CNF ℕ) (hφ : φ.Satisfiable), φ.eval (asgOf (srchK d k φ)) = true :=
  @PCNPStep2.srchK_sound

theorem x_srchK_questions_le : ∀ (φ : CNF ℕ), φ.vars.length ≤ (encCNF φ).length :=
  @PCNPStep2.srchK_questions_le

theorem x_mem_allVec : ∀ (w : ℕ) (u : Fin w → Bool), u ∈ allVec w :=
  @PCNPStep2.mem_allVec

theorem x_blockClause_eval : ∀ {m : ℕ} (c : Cons m) (u : Fin c.w → Bool) (σ : ℕ → Bool), Clause.eval σ (blockClause c u) = true ↔ (fun j => σ (c.sc j)) ≠ u :=
  @PCNPStep2.blockClause_eval

theorem x_relCNF_eval : ∀ {m : ℕ} (c : Cons m) (σ : ℕ → Bool), (relCNF c).eval σ = true ↔ c.R (fun j => σ (c.sc j)) = true :=
  @PCNPStep2.relCNF_eval

theorem x_consCNFAll_eval : ∀ {m : ℕ} (cs : List (Cons m)) (σ : ℕ → Bool), (consCNFAll cs).eval σ = true ↔ (fun j : Fin m => σ j) ∈ solSet cs :=
  @PCNPStep2.consCNFAll_eval

theorem x_deciderSelK_card : ∀ (D : ℕ → Bool) {m : ℕ} (cs : List (Cons m)), (deciderSelK D cs).card = 1 :=
  @PCNPStep2.deciderSelK_card

theorem x_deciderSelK_settles : ∀ {D : ℕ → Bool} (hD : DecidesSat D) (Γ : LangS) {m : ℕ} (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK D cs) :=
  @PCNPStep2.deciderSelK_settles

theorem x_deciderSelK_ptCons : ∀ {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (t : Fin m → Bool), deciderSelK D (ptCons t) = {t} :=
  @PCNPStep2.deciderSelK_ptCons

theorem x_chainK : ∀ {e k m : ℕ} (hfit : FitsWith SatNat e k) (hm : 1 ≤ m), ∃ d : Turing.MultiTapeTM.Universal.Desc, decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d ∧ (∃ e' K : ℕ, ∀ φ : CNF ℕ, outputsWithin e' (encode (encCNF φ)) (polyBound (encode (encCNF φ)) K) (encPairs (srchK d k φ)) ∧ (φ.Satisfiable → φ.eval (asgOf (srchK d k φ)) = true) ∧ srchK d k φ = srch (machineB e k) φ φ.vars [] ∧ φ.vars.length ≤ (encCNF φ).length) ∧ (∀ (Γ : LangS) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK (machineB e k) cs)) ∧ (∀ t : Fin m → Bool, deciderSelK (machineB e k) (ptCons t) = {t}) ∧ ((∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ deciderSelK (machineB e k) cs ≠ deciderSelK (machineB e k) cs') ∧ ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧ (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧ ∀ i t, t ∈ compTaskI C i → t ∈ deciderSelK (machineB e k) (ptCons t)) :=
  @PCNPStep2.chainK

theorem x_chainK_machine : ∀ {e k : ℕ} (hfit : FitsWith SatNat e k), ∃ (d : Turing.MultiTapeTM.Universal.Desc) (e' K : ℕ), decode (α := Turing.MultiTapeTM.Universal.Desc) e = some d ∧ ∀ φ : CNF ℕ, outputsWithin e' (encode (encCNF φ)) (polyBound (encode (encCNF φ)) K) (encPairs (srchK d k φ)) ∧ (φ.Satisfiable → φ.eval (asgOf (srchK d k φ)) = true) :=
  @PCNPStep2.chainK_machine

theorem x_verumK : ClayDerivesRuleH ⊤ :=
  @PCNPStep2.verumK

end SearchMachine

section ReadSetTheorem

/-! the read-set reading as a theorem of the official 1-bit target (srch_iff_sat, satNat_iff_srch, solSet_iff_deciderCand, every_decider_has_readSet, readSet_forced, chainR); neither end. -/
theorem x_srch_iff_sat : ∀ {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ), φ.Satisfiable ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true :=
  @PCNPStep2.srch_iff_sat

theorem x_satNat_iff_srch : ∀ {D : ℕ → Bool} (hD : DecidesSat D) (φ : CNF ℕ), SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true :=
  @PCNPStep2.satNat_iff_srch

theorem x_deciderSelK_eq_cand : ∀ (D : ℕ → Bool) {m : ℕ} (cs : List (Cons m)), deciderSelK D cs = {deciderCand D cs} :=
  @PCNPStep2.deciderSelK_eq_cand

theorem x_solSet_iff_deciderCand : ∀ {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (cs : List (Cons m)), (∃ t, t ∈ solSet cs) ↔ deciderCand D cs ∈ solSet cs :=
  @PCNPStep2.solSet_iff_deciderCand

theorem x_solSet_iff_deciderSelK : ∀ {D : ℕ → Bool} (hD : DecidesSat D) (Γ : LangS) {m : ℕ} (cs : List (Cons m)), (∃ t, t ∈ solSet cs) ↔ ∃ t, Clo Γ (↑(deciderSelK D cs) : Set (Fin m → Bool)) t ∧ t ∈ solSet cs :=
  @PCNPStep2.solSet_iff_deciderSelK

theorem x_every_decider_has_readSet : ∀ {D : ℕ → Bool} (hD : DecidesSat D), (∀ (Γ : LangS) (m : ℕ) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK D cs)) ∧ (∀ (m : ℕ) (t : Fin m → Bool), deciderSelK D (ptCons t) = {t}) ∧ (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true) ∧ (∀ (m : ℕ) (cs : List (Cons m)), (∃ t, t ∈ solSet cs) ↔ deciderCand D cs ∈ solSet cs) :=
  @PCNPStep2.every_decider_has_readSet

theorem x_every_machine_has_readSet : ∀ {e k : ℕ} (hfit : FitsWith SatNat e k), (∀ (Γ : LangS) (m : ℕ) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK (machineB e k) cs)) ∧ (∀ (m : ℕ) (t : Fin m → Bool), deciderSelK (machineB e k) (ptCons t) = {t}) ∧ (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch (machineB e k) φ φ.vars [])) = true) ∧ (∀ (m : ℕ) (cs : List (Cons m)), (∃ t, t ∈ solSet cs) ↔ deciderCand (machineB e k) cs ∈ solSet cs) :=
  @PCNPStep2.every_machine_has_readSet

theorem x_target_has_readSet : (∀ (Γ : LangS) (m : ℕ) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK targetD cs)) ∧ (∀ (m : ℕ) (t : Fin m → Bool), deciderSelK targetD (ptCons t) = {t}) ∧ (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch targetD φ φ.vars [])) = true) :=
  @PCNPStep2.target_has_readSet

theorem x_readSet_forced : ∀ {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (hm : 1 ≤ m), (∀ (Γ : LangS) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK D cs)) ∧ (∀ t : Fin m → Bool, deciderSelK D (ptCons t) = {t}) ∧ (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true) ∧ (∀ cs : List (Cons m), (∃ t, t ∈ solSet cs) ↔ deciderCand D cs ∈ solSet cs) ∧ (∀ cs : List (Cons m), (∃ t, t ∈ solSet cs) ↔ ∃ t, Clo envOfSat (↑(deciderSelK D cs) : Set (Fin m → Bool)) t ∧ t ∈ solSet cs) ∧ ((∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ deciderSelK D cs ≠ deciderSelK D cs') ∧ ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧ (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧ ∀ i t, t ∈ compTaskI C i → t ∈ deciderSelK D (ptCons t)) :=
  @PCNPStep2.readSet_forced

theorem x_readSet_forced_machine : ∀ {e k m : ℕ} (hfit : FitsWith SatNat e k) (hm : 1 ≤ m), (∀ (Γ : LangS) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK (machineB e k) cs)) ∧ (∀ t : Fin m → Bool, deciderSelK (machineB e k) (ptCons t) = {t}) ∧ (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch (machineB e k) φ φ.vars [])) = true) :=
  @PCNPStep2.readSet_forced_machine

theorem x_chainR : ∀ {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (hm : 1 ≤ m), (∀ (Γ : LangS) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK D cs)) ∧ (∀ t : Fin m → Bool, deciderSelK D (ptCons t) = {t}) ∧ (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true) ∧ ((∃ cs cs' : List (Cons m), InstOf envOfSat cs ∧ InstOf envOfSat cs' ∧ deciderSelK D cs ≠ deciderSelK D cs') ∧ ∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧ (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧ ∀ i t, t ∈ compTaskI C i → t ∈ deciderSelK D (ptCons t)) :=
  @PCNPStep2.chainR

theorem x_verumR : ClayDerivesRuleH ⊤ :=
  @PCNPStep2.verumR

end ReadSetTheorem

section NoLastRound

/-! no last round (nextRound_same_open, rounds_unbounded, no_round_empty); approaching without ending (approach_never_ends); the round-empty correspondence is equivalent to the negated target (roundEmpty_correspondence_iff_target), not proved; neither end. -/
theorem x_nextRound_same_open : ∀ {m : ℕ} {C : Finset (Fin m → Bool)} (hc : C.card < 2 ^ m) (i : ℕ), compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty :=
  @PCNPStep2.nextRound_same_open

theorem x_rounds_unbounded : ∀ {m : ℕ} {C : Finset (Fin m → Bool)} (hc : C.card < 2 ^ m) (N : ℕ), ∃ i, N < i ∧ compTaskI C i = compTaskI C N ∧ (compTaskI C i).Nonempty :=
  @PCNPStep2.rounds_unbounded

theorem x_no_round_empty : ∀ {m : ℕ} {C : Finset (Fin m → Bool)} (hc : C.card < 2 ^ m) (i : ℕ), compTaskI C i ≠ ∅ :=
  @PCNPStep2.no_round_empty

theorem x_approach_never_ends : ∀ {D : ℕ → Bool} (hD : DecidesSat D) {m : ℕ} (hm : 1 ≤ m), (∀ (Γ : LangS) (cs : List (Cons m)), SettlesInst Γ cs (deciderSelK D cs)) ∧ (∀ t : Fin m → Bool, deciderSelK D (ptCons t) = {t}) ∧ (∀ φ : CNF ℕ, SatNat (encode (encCNF φ)) ↔ φ.eval (asgOf (srch D φ φ.vars [])) = true) ∧ (∀ C : Finset (Fin m → Bool), C.card < 2 ^ m → ∀ i : ℕ, compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty ∧ (∀ t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧ (∀ t, t ∈ compTaskI C i → t ∈ deciderSelK D (ptCons t))) ∧ ClayDerivesRuleH ⊤ :=
  @PCNPStep2.approach_never_ends

theorem x_roundEmpty_correspondence_iff : (∀ e k : ℕ, FitsWith SatNat e k → ∃ (m : ℕ) (C : Finset (Fin m → Bool)) (i : ℕ), C.card < 2 ^ m ∧ compTaskI C i = ∅) ↔ ∀ e k : ℕ, ¬ FitsWith SatNat e k :=
  @PCNPStep2.roundEmpty_correspondence_iff

theorem x_roundEmpty_correspondence_iff_target : (∀ e k : ℕ, FitsWith SatNat e k → ∃ (m : ℕ) (C : Finset (Fin m → Bool)) (i : ℕ), C.card < 2 ^ m ∧ compTaskI C i = ∅) ↔ ¬ (ℕ↓[ℒₒᵣ] ⊧ σ_SAT) :=
  @PCNPStep2.roundEmpty_correspondence_iff_target

theorem x_verumS : ClayDerivesRuleH ⊤ :=
  @PCNPStep2.verumS

end NoLastRound

section NeverEmptyBridge

/-! the task empties exactly at the full shared set (compTaskI_empty_iff); the rounds of the connected path read that set, every other shared set leaves the task running (roundCands_closes_task); the two ends with that fact explicit, only hCon (chainT); neither end asserted. -/
theorem x_compTaskI_empty_iff : ∀ {m : ℕ} (C : Finset (Fin m → Bool)) (i : ℕ), compTaskI C i = ∅ ↔ C = Finset.univ :=
  @PCNPStep2.compTaskI_empty_iff

theorem x_roundCands_closes_task : ∀ (m i : ℕ), roundCands envOfSat m i = Finset.univ ∧ compTaskI (roundCands envOfSat m i) i = ∅ ∧ ∀ C : Finset (Fin m → Bool), (compTaskI C i = ∅ ↔ C = roundCands envOfSat m i) ∧ (C ≠ roundCands envOfSat m i → compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty) :=
  @PCNPStep2.roundCands_closes_task

theorem x_chainT : ∀ (hCon : Entailment.Consistent 𝗣𝗔), (¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT)) ∧ (∀ m i : ℕ, ∀ C : Finset (Fin m → Bool), (compTaskI C i = ∅ ↔ C = roundCands envOfSat m i) ∧ (C ≠ roundCands envOfSat m i → compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty)) ∧ (∀ x i : ℕ, roundCells envOfSat x i = (varCount x + 1) * 2 ^ varCount x) ∧ ClayDerivesRuleM ⊤ :=
  @PCNPStep2.chainT

end NeverEmptyBridge

section NeverEmptyEnds

/-! each end derived through the never-empty task: a settling read set leaves the task empty (settling_task_empty), so it has 2^m candidates (settling_full_of_never_empty); at the step's own k as m grows the counted read set has fewer, its task stays nonempty with the same next round (fit_reads_proper_subset); task nonempty against task empty (ownKFit_none_via_open); only hCon (chainO); neither end asserted. -/
theorem x_settling_task_empty : ∀ {m : ℕ} {R : Finset (Fin m → Bool)} (hR : SettlesAt envOfSat R) (i : ℕ), compTaskI R i = ∅ :=
  @PCNPStep2.settling_task_empty

theorem x_settling_full_of_never_empty : ∀ {m : ℕ} {R : Finset (Fin m → Bool)} (hR : SettlesAt envOfSat R), 2 ^ m ≤ R.card :=
  @PCNPStep2.settling_full_of_never_empty

theorem x_fit_reads_proper_subset : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) (k : ℕ) (hk : ∀ f, firstSteps envOfSat (xa f) ≤ polyBound (xa f) k), ∃ f, ∃ R : Finset (Fin (varCount (xa f)) → Bool), SettlesAt envOfSat R ∧ (varCount (xa f) + 1) * R.card ≤ polyBound (xa f) k ∧ R.card < 2 ^ varCount (xa f) ∧ ∀ i, compTaskI R (i + 1) = compTaskI R i ∧ (compTaskI R i).Nonempty ∧ (compTaskI R (i + 1)).Nonempty :=
  @PCNPStep2.fit_reads_proper_subset

theorem x_ownKFit_none_via_open : ∀ {xa : (ℕ → ℕ) → ℕ} (h : ∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d), ¬ OwnKFit envOfSat xa :=
  @PCNPStep2.ownKFit_none_via_open

theorem x_chainO : ∀ (hCon : Entailment.Consistent 𝗣𝗔), ¬ ClayDerivesRuleM σ_SAT ∧ ¬ ClayDerivesRuleM (∼σ_SAT) :=
  @PCNPStep2.chainO

end NeverEmptyEnds

section StepsRuleIff

/-! the iff for ClayStepsRuleM envOfSat (stepsRuleM_envOfSat_iff), and the target's required count read off what the environment cannot supply (firstSteps_cannot_supply); no machine statement; neither end asserted. -/
theorem x_stepsRuleM_envOfSat_iff : ∀ {φ : Sentence ℒₒᵣ} (p : 𝗣𝗔.Proof φ), ClayStepsRuleM envOfSat p ↔ ((∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m → ∀ (d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄), ¬ StepOf (LK.Derivation.exs d) p.derivation) ∧ (∀ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 2 → SyntacticTerm ℒₒᵣ) (x : SyntacticTerm ℒₒᵣ) (d : ⊢ᴸᴷ¹ Δ + ⦃(negTargetBody w)/[x]⦄), ¬ StepOf (LK.Derivation.exs d) p.derivation)) :=
  @PCNPStep2.stepsRuleM_envOfSat_iff

theorem x_firstSteps_cannot_supply : ∀ (x : ℕ), (∀ B : Finset (Fin (varCount x) → Bool), SettlesAt envOfSat B ↔ compTaskI B 0 = ∅) ∧ (∀ (B : Finset (Fin (varCount x) → Bool)) (t : Fin (varCount x) → Bool), t ∈ compTaskI B 0 ↔ ¬ SettlesInst envOfSat (ptCons t) B) ∧ firstSteps envOfSat x = sInf {c | ∃ B : Finset (Fin (varCount x) → Bool), compTaskI B 0 = ∅ ∧ c = (varCount x + 1) * B.card} :=
  @PCNPStep2.firstSteps_cannot_supply

theorem x_past_window : ∀ (k : ℕ), ∃ x, polyBound x k < firstSteps envOfSat x :=
  @PCNPStep2.past_window

theorem x_covered_by_some_k : ∀ (x : ℕ), ∃ k', firstSteps envOfSat x ≤ polyBound x k' :=
  @PCNPStep2.covered_by_some_k

theorem x_race_no_last_move : (∀ k : ℕ, ∃ x, polyBound x k < firstSteps envOfSat x ∧ ∃ k', k < k' ∧ firstSteps envOfSat x ≤ polyBound x k' ∧ ∃ x', polyBound x' k' < firstSteps envOfSat x') ∧ (∀ x : ℕ, ∃ k', firstSteps envOfSat x ≤ polyBound x k') ∧ ¬ ∃ k : ℕ, ∀ x, firstSteps envOfSat x ≤ polyBound x k :=
  @PCNPStep2.race_no_last_move

theorem x_race_and_rounds : (∀ k : ℕ, ∃ x, polyBound x k < firstSteps envOfSat x ∧ ∃ k', k < k' ∧ firstSteps envOfSat x ≤ polyBound x k' ∧ ∃ x', polyBound x' k' < firstSteps envOfSat x') ∧ (∀ (m : ℕ) (C : Finset (Fin m → Bool)), C.card < 2 ^ m → ∀ i : ℕ, compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty) :=
  @PCNPStep2.race_and_rounds

theorem x_count_official : ∀ (φ : CNF ℕ), ∑ t : Fin (varCount (encode (encCNF φ))) → Bool, candTotalCells (encode (encCNF φ)) t = (varC φ + 1) * 2 ^ varC φ :=
  @PCNPStep2.count_official

theorem x_window_exceeded : ∀ (k : ℕ), ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < (varC φ + 1) * 2 ^ varC φ :=
  @PCNPStep2.window_exceeded

theorem x_window_covers : ∀ (φ : CNF ℕ), ∃ k' : ℕ, (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k' :=
  @PCNPStep2.window_covers

theorem x_race_official : (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < (varC φ + 1) * 2 ^ varC φ ∧ ∃ k' : ℕ, k < k' ∧ (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k' ∧ ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < (varC φ' + 1) * 2 ^ varC φ') ∧ (∀ φ : CNF ℕ, ∃ k' : ℕ, (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k') ∧ ¬ ∃ k : ℕ, ∀ φ : CNF ℕ, (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k + k :=
  @PCNPStep2.race_official

theorem x_race_official_and_rounds : (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < (varC φ + 1) * 2 ^ varC φ ∧ ∃ k' : ℕ, k < k' ∧ (varC φ + 1) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k' ∧ ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < (varC φ' + 1) * 2 ^ varC φ') ∧ (∀ (m : ℕ) (C : Finset (Fin m → Bool)), C.card < 2 ^ m → ∀ i : ℕ, compTaskI C (i + 1) = compTaskI C i ∧ (compTaskI C i).Nonempty ∧ (compTaskI C (i + 1)).Nonempty) :=
  @PCNPStep2.race_official_and_rounds

end StepsRuleIff

section OfficialMatch

/-! Official-match theorems for SettlesAt, taskCells, firstSteps (cslib CNF semantics, σ_SAT's predicate, cslib code lengths, official Env machines), and the assembly of chainK with growing m; no new definition; neither end asserted. -/
theorem x_settlesAt_official : ∀ {m : ℕ} (B : Finset (Fin m → Bool)), SettlesAt envOfSat B ↔ ∀ φ : CNF ℕ, varC φ = m → (SatNat (encode (encCNF φ)) ↔ ∃ t ∈ B, φ.eval (extendL φ.vars.dedup t) = true) :=
  @PCNPStep2.settlesAt_official

theorem x_taskCells_official : ∀ (x : ℕ), IsLeast {c | ∃ R : Finset (Fin (varCount x) → Bool), (∀ φ : CNF ℕ, varC φ = varCount x → (SatNat (encode (encCNF φ)) ↔ ∃ t ∈ R, φ.eval (extendL φ.vars.dedup t) = true)) ∧ c = ∑ t ∈ R, ((Encoding.encFintype (Fin (varCount x) → Bool) t).length + (Encoding.encBool (verdict x t)).length)} (taskCells envOfSat x) ∧ ∀ φ : CNF ℕ, taskCells envOfSat (encode (encCNF φ)) = (varC φ + 1) * 2 ^ varC φ :=
  @PCNPStep2.taskCells_official

theorem x_firstSteps_official : ∀ (x : ℕ), IsLeast {c | ∃ R : Finset (Fin (varCount x) → Bool), (∀ φ : CNF ℕ, varC φ = varCount x → (SatNat (encode (encCNF φ)) ↔ ∃ t ∈ R, φ.eval (extendL φ.vars.dedup t) = true)) ∧ c = ∑ t ∈ R, ((Encoding.encFintype (Fin (varCount x) → Bool) t).length + (Encoding.encBool (verdict x t)).length)} (firstSteps envOfSat x) ∧ ∀ k : ℕ, firstSteps envOfSat x ≤ polyBound x k ↔ ∃ M : Env.TuringMachine Bool, (∃ n, tapeLen (Env.init M (envInput x)) + firstSteps envOfSat x ≤ tapeLen (Env.run M (envInput x) n)) ∧ Env.tM M (envInput x) ≤ (((envInput x).length ^ k + k : ℕ) : ℕ∞) :=
  @PCNPStep2.firstSteps_official

theorem x_shortcut_task_as_m_grows : ∀ {e k : ℕ}, FitsWith SatNat e k → ∀ {xa : (ℕ → ℕ) → ℕ}, (∃ d, ∀ M, ∃ f, M ≤ varCount (xa f) ∧ inputLen (xa f) ≤ (varCount (xa f) + 1) ^ d) → (∀ M : ℕ, ∃ f, M ≤ varCount (xa f) ∧ polyBound (xa f) k < firstSteps envOfSat (xa f) ∧ ∀ C : Finset (Fin (varCount (xa f)) → Bool), (varCount (xa f) + 1) * C.card ≤ polyBound (xa f) k → C.card < 2 ^ varCount (xa f) ∧ (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧ (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧ ∀ i t, t ∈ compTaskI C i → t ∈ deciderSelK (machineB e k) (ptCons t)) ∧ ¬ OwnKFit envOfSat xa :=
  @PCNPStep2.shortcut_task_as_m_grows

end OfficialMatch

section DeriveShared

/-! Delivery-step k fixed before ∀x and the shared candidate set it gives (SettlesAt); the per-candidate sum as the length of a fixed-width code of cslib's per-pair codes, and cslib's own list-encoding length (4m + 5 per pair); no definition changed; neither end asserted; nothing stated about any machine. -/
theorem x_deliveryStep_k_fixed : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT) (hp : LK.Derivation.IsCutFree p.derivation), ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧ (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄, StepOf (LK.Derivation.exs d) p.derivation) ∧ (∀ f, (exsData &m (Rew.bShift (w 1)) τ).1 f = f m) ∧ (∀ f x, (exsData &m (Rew.bShift (w 1)) τ).2.1 (Function.update f m x) = (exsData &m (Rew.bShift (w 1)) τ).2.1 f) :=
  @PCNPStep2.deliveryStep_k_fixed

theorem x_shared_iff_settlesAt : ∀ {M i : ℕ} (kb : (ℕ → ℕ) → ℕ) (hk : ∀ f x, kb (Function.update f i x) = kb f) (G : ℕ → Finset (Fin M → Bool)), ((∀ f (φ : CNF ℕ), varC φ = M → f i = encode (encCNF φ) → (SatNat (f i) ↔ ∃ t ∈ G (kb f), φ.eval (extendL φ.vars.dedup t) = true)) ↔ ∀ f, SettlesAt envOfSat (G (kb f))) ∧ ((∀ f, SettlesAt envOfSat (G (kb f))) ↔ ∀ f, G (kb f) = Finset.univ) :=
  @PCNPStep2.shared_iff_settlesAt

theorem x_deliveryStep_shared_iff_settlesAt : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT) (hp : LK.Derivation.IsCutFree p.derivation), ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧ (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄, StepOf (LK.Derivation.exs d) p.derivation) ∧ ∀ (M : ℕ) (G : ℕ → Finset (Fin M → Bool)), ((∀ f (φ : CNF ℕ), varC φ = M → (exsData &m (Rew.bShift (w 1)) τ).1 f = encode (encCNF φ) → (SatNat ((exsData &m (Rew.bShift (w 1)) τ).1 f) ↔ ∃ t ∈ G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f), φ.eval (extendL φ.vars.dedup t) = true)) ↔ ∀ f, G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = Finset.univ) :=
  @PCNPStep2.deliveryStep_shared_iff_settlesAt

theorem x_fixedWidth_pairs : ∀ {m : ℕ}, (∀ l : List ((Fin m → Bool) × Bool), (l.flatMap fun p => Encoding.encFintype (Fin m → Bool) p.1 ++ Encoding.encBool p.2).length = (l.map fun p => (Encoding.encFintype (Fin m → Bool) p.1).length + (Encoding.encBool p.2).length).sum ∧ (l.flatMap fun p => Encoding.encFintype (Fin m → Bool) p.1 ++ Encoding.encBool p.2).length = (m + 1) * l.length) ∧ Function.Injective fun l : List ((Fin m → Bool) × Bool) => l.flatMap fun p => Encoding.encFintype (Fin m → Bool) p.1 ++ Encoding.encBool p.2 :=
  @PCNPStep2.fixedWidth_pairs

theorem x_encList_pairs_length : ∀ {m : ℕ} (l : List ((Fin m → Bool) × Bool)), (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin m → Bool)) Encoding.encBool) l).length = (4 * m + 5) * l.length ∧ (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin m → Bool)) Encoding.encBool) l).length = 4 * (l.map fun p => (Encoding.encFintype (Fin m → Bool) p.1).length + (Encoding.encBool p.2).length).sum + l.length :=
  @PCNPStep2.encList_pairs_length

theorem x_taskCells_fixedWidth : ∀ (x : ℕ), (∀ R : Finset (Fin (varCount x) → Bool), ((R.toList.map fun t => (t, verdict x t)).flatMap fun p => Encoding.encFintype (Fin (varCount x) → Bool) p.1 ++ Encoding.encBool p.2).length = ∑ t ∈ R, candTotalCells x t) ∧ IsLeast {c | ∃ R : Finset (Fin (varCount x) → Bool), SettlesAt envOfSat R ∧ c = ((R.toList.map fun t => (t, verdict x t)).flatMap fun p => Encoding.encFintype (Fin (varCount x) → Bool) p.1 ++ Encoding.encBool p.2).length} (taskCells envOfSat x) :=
  @PCNPStep2.taskCells_fixedWidth

theorem x_taskCells_encList : ∀ (x : ℕ), (∀ R : Finset (Fin (varCount x) → Bool), (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin (varCount x) → Bool)) Encoding.encBool) (R.toList.map fun t => (t, verdict x t))).length = 4 * ∑ t ∈ R, candTotalCells x t + R.card) ∧ IsLeast {c | ∃ R : Finset (Fin (varCount x) → Bool), SettlesAt envOfSat R ∧ c = (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin (varCount x) → Bool)) Encoding.encBool) (R.toList.map fun t => (t, verdict x t))).length} (4 * taskCells envOfSat x + 2 ^ varCount x) ∧ taskCells envOfSat x ≤ 4 * taskCells envOfSat x + 2 ^ varCount x ∧ 4 * taskCells envOfSat x + 2 ^ varCount x ≤ 5 * taskCells envOfSat x :=
  @PCNPStep2.taskCells_encList

end DeriveShared

section SelectionTask

/-! Per-instance selections in σ_SAT's environment: a selection settling every instance contains a solution at every satisfiable instance (the target's own task); the task compTaskI for selections; read = shared part + task part, the task part empty exactly when SettlesAt; the same condition at the delivery step's k value. No definition changed; neither end asserted; nothing stated about any machine. -/
theorem x_settlesInst_envOfSat_iff : ∀ {m : ℕ} (cs : List (Cons m)) (B : Finset (Fin m → Bool)), SettlesInst envOfSat cs B ↔ ((∃ t, t ∈ solSet cs) → ∃ t ∈ B, t ∈ solSet cs) :=
  @PCNPStep2.settlesInst_envOfSat_iff

theorem x_selection_is_task : ∀ {m : ℕ} (S : List (Cons m) → Finset (Fin m → Bool)) (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (S cs)), (∀ cs, InstOf envOfSat cs → (∃ t, t ∈ solSet cs) → ∃ t ∈ S cs, t ∈ solSet cs) ∧ ((∀ cs, (S cs).card ≤ 1) → ∀ cs, InstOf envOfSat cs → (∃ t, t ∈ solSet cs) → ∃ t, S cs = {t} ∧ t ∈ solSet cs) :=
  @PCNPStep2.selection_is_task

theorem x_selection_task_rounds : ∀ {m : ℕ} (S : List (Cons m) → Finset (Fin m → Bool)) (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (S cs)) (C : Finset (Fin m → Bool)) (hC : C.card < 2 ^ m), (∀ i, compTaskI C i = compTaskI C 0) ∧ (∀ i, (compTaskI C i).Nonempty) ∧ (∀ i t, t ∈ compTaskI C i ↔ ¬ SettlesInst envOfSat (ptCons t) C) ∧ ∀ i t, t ∈ compTaskI C i → t ∈ S (ptCons t) :=
  @PCNPStep2.selection_task_rounds

theorem x_selection_decomp : ∀ {m : ℕ} (S : List (Cons m) → Finset (Fin m → Bool)) (hS : ∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (S cs)) (C : Finset (Fin m → Bool)), (∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (C ∪ (S cs \ C))) ∧ (∀ cs t, t ∈ S cs \ C → t ∈ compTaskI C 0) ∧ ((∀ cs, InstOf envOfSat cs → S cs \ C = ∅) ↔ SettlesAt envOfSat C) ∧ (SettlesAt envOfSat C ↔ C = Finset.univ) ∧ (SettlesAt envOfSat C ↔ compTaskI C 0 = ∅) :=
  @PCNPStep2.selection_decomp

theorem x_deliveryStep_read_decomp : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT) (hp : LK.Derivation.IsCutFree p.derivation), ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧ (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄, StepOf (LK.Derivation.exs d) p.derivation) ∧ ∀ (M : ℕ) (G : ℕ → Finset (Fin M → Bool)) (S : List (Cons M) → Finset (Fin M → Bool)), (∀ cs, InstOf envOfSat cs → SettlesInst envOfSat cs (S cs)) → ((∀ f (φ : CNF ℕ), varC φ = M → (exsData &m (Rew.bShift (w 1)) τ).1 f = encode (encCNF φ) → (SatNat ((exsData &m (Rew.bShift (w 1)) τ).1 f) ↔ ∃ t ∈ G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f), φ.eval (extendL φ.vars.dedup t) = true)) ↔ ∀ f, ∀ cs, InstOf envOfSat cs → S cs \ G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = ∅) ∧ ((∀ f, ∀ cs, InstOf envOfSat cs → S cs \ G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = ∅) ↔ ∀ f, G ((exsData &m (Rew.bShift (w 1)) τ).2.1 f) = Finset.univ) :=
  @PCNPStep2.deliveryStep_read_decomp

end SelectionTask

section OfficialK

/-! The cslib list-encoding count in the arithmetic alternation (any count at least the candidate sum, any count within a constant factor of it); the machine and k terms of the delivery ∃-step contain no instance variable, and their values are the official pair (machine, k) of FitsWith / ClayPVersusNP. No definition changed; neither end asserted; nothing stated about any machine's steps. -/
theorem x_race_of_ge : ∀ (c : CNF ℕ → ℕ) (hc : ∀ φ : CNF ℕ, (varC φ + 1) * 2 ^ varC φ ≤ c φ), (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < c φ ∧ ∃ k' : ℕ, k < k' ∧ c φ ≤ (encCNF φ).length ^ k' + k' ∧ ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < c φ') ∧ (∀ φ : CNF ℕ, ∃ k' : ℕ, c φ ≤ (encCNF φ).length ^ k' + k') ∧ ¬ ∃ k : ℕ, ∀ φ : CNF ℕ, c φ ≤ (encCNF φ).length ^ k + k :=
  @PCNPStep2.race_of_ge

theorem x_race_of_sandwich : ∀ (K : ℕ) (c : CNF ℕ → ℕ) (hc : ∀ φ : CNF ℕ, (varC φ + 1) * 2 ^ varC φ ≤ c φ ∧ c φ ≤ K * ((varC φ + 1) * 2 ^ varC φ)), (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < c φ ∧ ∃ k' : ℕ, k < k' ∧ c φ ≤ (encCNF φ).length ^ k' + k' ∧ ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < c φ') ∧ (∀ φ : CNF ℕ, ∃ k' : ℕ, c φ ≤ (encCNF φ).length ^ k' + k') ∧ ¬ ∃ k : ℕ, ∀ φ : CNF ℕ, c φ ≤ (encCNF φ).length ^ k + k :=
  @PCNPStep2.race_of_sandwich

theorem x_race_official_encList : (∀ φ : CNF ℕ, IsLeast {c | ∃ R : Finset (Fin (varCount (encode (encCNF φ))) → Bool), SettlesAt envOfSat R ∧ c = (Encoding.encList (Encoding.encProd (Encoding.encFintype (Fin (varCount (encode (encCNF φ))) → Bool)) Encoding.encBool) (R.toList.map fun t => (t, verdict (encode (encCNF φ)) t))).length} ((4 * varC φ + 5) * 2 ^ varC φ)) ∧ (∀ φ : CNF ℕ, (varC φ + 1) * 2 ^ varC φ ≤ (4 * varC φ + 5) * 2 ^ varC φ ∧ (4 * varC φ + 5) * 2 ^ varC φ ≤ 5 * ((varC φ + 1) * 2 ^ varC φ)) ∧ (∀ k : ℕ, ∃ φ : CNF ℕ, (encCNF φ).length ^ k + k < (4 * varC φ + 5) * 2 ^ varC φ ∧ ∃ k' : ℕ, k < k' ∧ (4 * varC φ + 5) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k' ∧ ∃ φ' : CNF ℕ, (encCNF φ').length ^ k' + k' < (4 * varC φ' + 5) * 2 ^ varC φ') ∧ (∀ φ : CNF ℕ, ∃ k' : ℕ, (4 * varC φ + 5) * 2 ^ varC φ ≤ (encCNF φ).length ^ k' + k') ∧ ¬ ∃ k : ℕ, ∀ φ : CNF ℕ, (4 * varC φ + 5) * 2 ^ varC φ ≤ (encCNF φ).length ^ k + k :=
  @PCNPStep2.race_official_encList

theorem x_deliveryStep_machine_k_fixed : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT) (hp : LK.Derivation.IsCutFree p.derivation), ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧ m ∉ (w 1).freeVariables ∧ m ∉ (w 2).freeVariables ∧ ∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄, StepOf (LK.Derivation.exs d) p.derivation :=
  @PCNPStep2.deliveryStep_machine_k_fixed

theorem x_deliveryStep_official_k : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT) (hp : LK.Derivation.IsCutFree p.derivation), ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧ (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄, StepOf (LK.Derivation.exs d) p.derivation) ∧ (∀ f x, Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 1) = Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)) ∧ (∀ f x, Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 2) = Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2)) ∧ (∀ f : ℕ → ℕ, Semiformula.Evalf (M := ℕ) f (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔ (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f τ = polyBound (f m) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1)) ∧ (acceptsWithin (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 2)) (f m) (polyBound (f m) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] f (w 1))) ↔ SatNat (f m)))) ∧ (∀ g : ℕ → ℕ, (∀ x, Semiformula.Evalf (M := ℕ) (Function.update g m x) (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ)) → FitsWith SatNat (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] g (w 2)) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] g (w 1))) ∧ (∀ e k : ℕ, FitsWith SatNat e k → ∀ φ : CNF ℕ, acceptsWithin e (encode (encCNF φ)) ((encCNF φ).length ^ k + k) ↔ φ.Satisfiable) ∧ ((∃ e k : ℕ, FitsWith SatNat e k) ↔ Millennium.ClayPVersusNP) :=
  @PCNPStep2.deliveryStep_official_k

theorem x_deliveryStep_data_length_free : ∀ (hCon : Entailment.Consistent 𝗣𝗔) (p : 𝗣𝗔.Proof σ_SAT) (hp : LK.Derivation.IsCutFree p.derivation), ∃ (Δ : LK.Sequent ℒₒᵣ) (w : Fin 3 → SyntacticTerm ℒₒᵣ) (m : ℕ) (τ : SyntacticTerm ℒₒᵣ), w 0 = &m ∧ (∃ d : ⊢ᴸᴷ¹ Δ + ⦃accessForm polyBoundGraph acceptsWithinFormula satFormula w τ⦄, StepOf (LK.Derivation.exs d) p.derivation) ∧ (∀ f : ℕ → ℕ, ∃ e k : ℕ, ∀ x : ℕ, Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 2) = e ∧ Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 1) = k ∧ (Semiformula.Evalf (M := ℕ) (Function.update f m x) (accessForm polyBoundGraph acceptsWithinFormula satFormula w τ) ↔ (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) τ = inputLen x ^ k + k ∧ (acceptsWithin e x (inputLen x ^ k + k) ↔ SatNat x)))) ∧ (∀ (X : Type) (G : ℕ → ℕ → X) (f : ℕ → ℕ) (x x' : ℕ), G (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 2)) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x) (w 1)) = G (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x') (w 2)) (Semiterm.val (s := Arithmetic.standardModel ℕ) ![] (Function.update f m x') (w 1))) ∧ (∀ n : ℕ, ∃ x : ℕ, inputLen x = n) :=
  @PCNPStep2.deliveryStep_data_length_free

end OfficialK

end Audit
