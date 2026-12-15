import Audit.CompositeChain
/-! stage 1. Part A (kept as explanation): why R ALONE fails. Part B: the per-class counts under the closure notion now used by `keptCands` (RulesM).
  Part A: "the candidates needed to settle the target ∃x". An OBSTACLE, proved, NOT part of the chain.
  Notion: an instance's solution set is closed under the environment's operations (that is what a
  polymorphism is); a read-set R settles the target in Γ when it meets every nonempty such set (so reading R decides
  "∃ candidate with verdict 1" for every instance, without knowing the instance in advance). Results:
  full 0-valid / 1-valid: one candidate (the constant one) settles; 3-SAT: all 2^m are needed;
  Horn, dual-Horn, affine, 2-SAT (twoLangS): ALSO all 2^m are needed, because their relations include x = 0 and
  x = 1 (for 2-SAT: x ∨ x and ¬x ∨ ¬x), which force every operation to be idempotent, so every single candidate is a
  closed set. Not in the default build.
-/
open FFL FFL.FirstOrder Encodable Cslib Cslib.Complexity Cslib.Logic.PL

namespace PCNPStep2
section CandidateObstacle

/-- S is closed under the environment's operations (applied coordinate-wise). -/
def ClosedSet (Γ : LangS) {m : ℕ} (S : Set (Fin m → Bool)) : Prop :=
  ∀ (r : ℕ) (f : (Fin r → Bool) → Bool) (s : Fin r → Fin m → Bool), ClosedS Γ f → (∀ i, s i ∈ S) → colApply f s ∈ S

/-- reading R settles the target ∃x in Γ: R meets every nonempty closed set. -/
def Settles (Γ : LangS) {m : ℕ} (R : Set (Fin m → Bool)) : Prop :=
  ∀ S : Set (Fin m → Bool), ClosedSet Γ S → S.Nonempty → (R ∩ S).Nonempty

/-- the whole space always settles. -/
theorem settles_univ (Γ : LangS) (m : ℕ) : Settles Γ (Set.univ : Set (Fin m → Bool)) :=
  fun _ _ ⟨t, ht⟩ => ⟨t, Set.mem_univ _, ht⟩

/-- every operation of Γ idempotent ⇒ only the whole space settles (each single candidate is a closed set). -/
theorem settles_eq_univ_of_idem {Γ : LangS} (hI : ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS Γ f →
    ∀ b, f (fun _ => b) = b) {m : ℕ} {R : Set (Fin m → Bool)} (h : Settles Γ R) : R = Set.univ := by
  refine Set.eq_univ_of_forall fun t => ?_
  have hc : ClosedSet Γ ({t} : Set (Fin m → Bool)) := by
    intro r f s hf hs
    have : s = fun _ => t := funext fun i => hs i
    subst this
    simp only [Set.mem_singleton_iff]
    funext j; exact hI r f hf (t j)
  obtain ⟨u, hu, hut⟩ := h _ hc ⟨t, rfl⟩
  rw [Set.mem_singleton_iff.1 hut] at hu; exact hu

/-- a relation of Γ that holds on the constant tuple b and fails on the constant tuple !b makes every operation of Γ
  return b on the constant input b. -/
theorem idem_of_rel {Γ : LangS} (R : Σ w : ℕ, (Fin w → Bool) → Bool) (hR : R ∈ Γ) (b : Bool)
    (h1 : R.2 (fun _ => b) = true) (h2 : R.2 (fun _ => !b) = false) {r : ℕ} (f : (Fin r → Bool) → Bool)
    (hf : ClosedS Γ f) : f (fun _ => b) = b := by
  have := hf R hR (fun _ _ => b) (fun _ => h1)
  by_contra hne
  have e : (fun j : Fin R.1 => f (fun _ : Fin r => b)) = fun _ => !b := by
    funext j; cases b <;> simp_all
  simp only [e] at this; rw [h2] at this; exact absurd this (by decide)

theorem idem_of_two_rels {Γ : LangS} (R1 R0 : Σ w : ℕ, (Fin w → Bool) → Bool) (h1m : R1 ∈ Γ) (h0m : R0 ∈ Γ)
    (a1 : R1.2 (fun _ => true) = true) (a0 : R1.2 (fun _ => false) = false)
    (b0 : R0.2 (fun _ => false) = true) (b1 : R0.2 (fun _ => true) = false) :
    ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS Γ f → ∀ b, f (fun _ => b) = b := by
  intro r f hf b
  cases b
  · exact idem_of_rel R0 h0m false b0 b1 f hf
  · exact idem_of_rel R1 h1m true a1 a0 f hf

theorem horn_idem : ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS hornLangS f → ∀ b, f (fun _ => b) = b :=
  idem_of_two_rels ⟨1, fun t => t 0⟩ ⟨1, fun t => !t 0⟩ ⟨by norm_num, by unfold Closed opAnd; decide⟩
    ⟨by norm_num, by unfold Closed opAnd; decide⟩ rfl rfl rfl rfl

theorem dualHorn_idem : ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS dualHornLangS f → ∀ b, f (fun _ => b) = b :=
  idem_of_two_rels ⟨1, fun t => t 0⟩ ⟨1, fun t => !t 0⟩ ⟨by norm_num, by unfold Closed opOr; decide⟩
    ⟨by norm_num, by unfold Closed opOr; decide⟩ rfl rfl rfl rfl

theorem xor_idem : ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS xorLangS f → ∀ b, f (fun _ => b) = b :=
  idem_of_two_rels ⟨1, parRel 1 true⟩ ⟨1, parRel 1 false⟩ ⟨by norm_num, true, rfl⟩ ⟨by norm_num, false, rfl⟩
    (by simp [parRel, bz]) (by simp [parRel, bz]) (by simp [parRel, bz]) (by simp [parRel, bz])

theorem two_idem : ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS twoLangS f → ∀ b, f (fun _ => b) = b :=
  idem_of_two_rels ⟨2, clauseRel ![true, true]⟩ ⟨2, clauseRel ![false, false]⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    (by decide) (by decide) (by decide) (by decide)

theorem envOfSat_idem : ∀ (r : ℕ) (f : (Fin r → Bool) → Bool), ClosedS envOfSat f → ∀ b, f (fun _ => b) = b := by
  intro r f hf b
  obtain ⟨i, rfl⟩ := envOfSat_only r f hf
  rfl

/-- THE OBSTACLE: in 3-SAT AND in Horn, dual-Horn, affine and 2-SAT, only the whole {0,1}^m settles the target. -/
theorem settles_obstacle {m : ℕ} (R : Set (Fin m → Bool)) :
    (Settles envOfSat R → R = Set.univ) ∧ (Settles hornLangS R → R = Set.univ) ∧
      (Settles dualHornLangS R → R = Set.univ) ∧ (Settles xorLangS R → R = Set.univ) ∧
      (Settles twoLangS R → R = Set.univ) :=
  ⟨settles_eq_univ_of_idem envOfSat_idem, settles_eq_univ_of_idem horn_idem,
   settles_eq_univ_of_idem dualHorn_idem, settles_eq_univ_of_idem xor_idem, settles_eq_univ_of_idem two_idem⟩

/-- the full 0-valid class (every relation holding at the all-0 tuple) and the full 1-valid class. -/
def zeroValidLangS : LangS := {R | R.2 (fun _ => false) = true}
def oneValidLangS : LangS := {R | R.2 (fun _ => true) = true}

/-- a constant operation closed in Γ: the constant candidate alone settles (every nonempty closed set contains it). -/
theorem settles_const {Γ : LangS} (b : Bool) (hc : ClosedS Γ (fun _ : Fin 1 → Bool => b)) (m : ℕ) :
    Settles Γ ({fun _ => b} : Set (Fin m → Bool)) := by
  rintro S hS ⟨t, ht⟩
  exact ⟨fun _ => b, rfl, hS 1 _ (fun _ => t) hc (fun _ => ht)⟩

theorem zeroValid_const : ClosedS zeroValidLangS (fun _ : Fin 1 → Bool => false) :=
  fun _ hR _ _ => hR
theorem oneValid_const : ClosedS oneValidLangS (fun _ : Fin 1 → Bool => true) :=
  fun _ hR _ _ => hR

/-- full 0-valid / 1-valid: one candidate settles. -/
theorem valid_settle_one (m : ℕ) :
    Settles zeroValidLangS ({fun _ => false} : Set (Fin m → Bool)) ∧
      Settles oneValidLangS ({fun _ => true} : Set (Fin m → Bool)) :=
  ⟨settles_const false zeroValid_const m, settles_const true oneValid_const m⟩

/-! ### Part B: per-class counts of `keptCands` under the closure notion (RulesM `Clo`, `CoversSet`) -/

/-- an environment with a constant operation b (arity 0) whose every relation holds at the constant candidate b:
  nothing needs to be read (the operation gives the constant candidate, which meets every instance). -/
theorem kept_const {Γ : LangS} (b : Bool) (hv : ∀ R ∈ Γ, R.2 (fun _ => b) = true) (m : ℕ) :
    (keptCands Γ m).card = 0 := by
  have hc : ClosedS Γ (fun _ : Fin 0 → Bool => b) := fun R hR _ _ => hv R hR
  have hcov : CoversSet Γ (∅ : Finset (Fin m → Bool)) Finset.univ :=
    ⟨Finset.empty_subset _, fun cs hI _ => ⟨colApply (fun _ : Fin 0 → Bool => b) (fun i => i.elim0),
      Clo.op _ _ hc (fun i => i.elim0), fun c hc' => hv _ (hI c hc')⟩⟩
  have := coverCard_le Γ hcov
  unfold keptCands; simpa using this

theorem valid_kept (m : ℕ) :
    (keptCands zeroValidLangS m).card = 0 ∧ (keptCands oneValidLangS m).card = 0 ∧
      (keptCands zerosLangS m).card = 0 ∧ (keptCands onesLangS m).card = 0 :=
  ⟨kept_const false (fun _ hR => hR) m, kept_const true (fun _ hR => hR) m,
   kept_const false (fun R hR => by simp only [zerosLangS, Set.mem_singleton_iff] at hR; subst hR; rfl) m,
   kept_const true (fun R hR => by simp only [onesLangS, Set.mem_singleton_iff] at hR; subst hR; rfl) m⟩

/-- the per-class counts, each from what the class's operations do: Horn (AND), dual-Horn (OR), affine (x⊕y⊕z)
  ≤ m + 1; 2-SAT (majority) ≤ m + 2, read-off 2-SAT too; full 0-valid / 1-valid (constant) 0; 3-SAT (only projections,
  every candidate an instance's only solution) all 2^m; NAE (projections and complements) 2^m ≤ 2·|kept| + 2. -/
theorem kept_classes (m : ℕ) :
    (keptCands hornLangS m).card ≤ m + 1 ∧ (keptCands dualHornLangS m).card ≤ m + 1 ∧
      (keptCands xorLangS m).card ≤ m + 1 ∧ (keptCands twoLangS m).card ≤ m + 2 ∧
      (keptCands envOf2Sat m).card ≤ m + 2 ∧
      (keptCands zeroValidLangS m).card = 0 ∧ (keptCands oneValidLangS m).card = 0 ∧
      keptCands envOfSat m = Finset.univ ∧ 2 ^ m ≤ 2 * (keptCands naeLangS m).card + 2 :=
  ⟨(six_kept m).2.1, (six_kept m).2.2.1, (six_kept m).2.2.2.1, (six_kept m).1, envOf2Sat_kept m,
   (valid_kept m).1, (valid_kept m).2.1, keptCands_envOfSat m, (settleCard_eq naeLangS m ▸ nae_expKept m)⟩

/-- the full 0-valid / 1-valid classes meet the target-negating clause at their own fixed k. -/
theorem valid_ownK (xa : (ℕ → ℕ) → ℕ) : OwnKFit zeroValidLangS xa ∧ OwnKFit oneValidLangS xa :=
  ⟨ownKFit_of_bound (fun m => by have := (valid_kept m).1; omega) xa,
   ownKFit_of_bound (fun m => by have := (valid_kept m).2.1; omega) xa⟩

end CandidateObstacle
end PCNPStep2
