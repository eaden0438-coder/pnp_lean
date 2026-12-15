/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Live stack alphabets of a `FinTM2`

A `FinTM2` only requires a `Fintype` instance on the input-stack alphabet. Internal stacks
may have infinite types. In any actual run, every stack symbol is either an input symbol or
the image of a `push` function in the finite control. Those symbols form a finite set per
stack, which is the live alphabet used by the cslib simulation.
-/

open Turing Turing.TM2

/-- The set of symbols that a statement can push onto stack `k`. -/
noncomputable def stmtPushImage {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    [Fintype σ] [∀ k, DecidableEq (Γ k)] :
    Turing.TM2.Stmt Γ Λ σ → (k : K) → Finset (Γ k)
  | .push k' f q, k =>
      let rest := stmtPushImage q k
      if h : k' = k then rest ∪ Finset.univ.image fun s => h ▸ f s else rest
  | .peek _ _ q, k => stmtPushImage q k
  | .pop _ _ q, k => stmtPushImage q k
  | .load _ q, k => stmtPushImage q k
  | .branch _ q₁ q₂, k => stmtPushImage q₁ k ∪ stmtPushImage q₂ k
  | .goto _, _ => ∅
  | .halt, _ => ∅

/-- All substatements of a TM2 statement, including the statement itself. -/
def substmts {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    Turing.TM2.Stmt Γ Λ σ → List (Turing.TM2.Stmt Γ Λ σ)
  | q@(.push _ _ r) => q :: substmts r
  | q@(.peek _ _ r) => q :: substmts r
  | q@(.pop _ _ r) => q :: substmts r
  | q@(.load _ r) => q :: substmts r
  | q@(.branch _ r₁ r₂) => q :: (substmts r₁ ++ substmts r₂)
  | q@(.goto _) => [q]
  | q@(.halt) => [q]

theorem self_mem_substmts {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (q : Turing.TM2.Stmt Γ Λ σ) : q ∈ substmts q := by
  cases q <;> simp [substmts]

theorem substmts_subset_of_mem {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {q r : Turing.TM2.Stmt Γ Λ σ} (h : q ∈ substmts r) :
    substmts q ⊆ substmts r := by
  induction r with
  | push _ _ r ih =>
      simp only [substmts, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact fun _ hx => hx
      · intro x hx
        exact List.mem_cons_of_mem _ (ih h hx)
  | peek _ _ r ih =>
      simp only [substmts, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact fun _ hx => hx
      · intro x hx
        exact List.mem_cons_of_mem _ (ih h hx)
  | pop _ _ r ih =>
      simp only [substmts, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact fun _ hx => hx
      · intro x hx
        exact List.mem_cons_of_mem _ (ih h hx)
  | load _ r ih =>
      simp only [substmts, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact fun _ hx => hx
      · intro x hx
        exact List.mem_cons_of_mem _ (ih h hx)
  | branch _ r₁ r₂ ih₁ ih₂ =>
      simp only [substmts, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · cases h; exact fun _ hx => hx
      · intro x hx
        exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl (ih₁ h hx)))
      · intro x hx
        exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr (ih₂ h hx)))
  | goto _ =>
      simp only [substmts, List.mem_cons, List.not_mem_nil, or_false] at h
      cases h
      exact fun _ hx => hx
  | halt =>
      simp only [substmts, List.mem_cons, List.not_mem_nil, or_false] at h
      cases h
      exact fun _ hx => hx

theorem mem_substmts_push {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {k : K} {f : σ → Γ k} {q r : Turing.TM2.Stmt Γ Λ σ}
    (h : (.push k f q) ∈ substmts r) : q ∈ substmts r :=
  substmts_subset_of_mem h (List.mem_cons_of_mem _ (self_mem_substmts q))

theorem mem_substmts_peek {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {k : K} {f : σ → Option (Γ k) → σ} {q r : Turing.TM2.Stmt Γ Λ σ}
    (h : (.peek k f q) ∈ substmts r) : q ∈ substmts r :=
  substmts_subset_of_mem h (List.mem_cons_of_mem _ (self_mem_substmts q))

theorem mem_substmts_pop {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {k : K} {f : σ → Option (Γ k) → σ} {q r : Turing.TM2.Stmt Γ Λ σ}
    (h : (.pop k f q) ∈ substmts r) : q ∈ substmts r :=
  substmts_subset_of_mem h (List.mem_cons_of_mem _ (self_mem_substmts q))

theorem mem_substmts_load {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {a : σ → σ} {q r : Turing.TM2.Stmt Γ Λ σ}
    (h : (.load a q) ∈ substmts r) : q ∈ substmts r :=
  substmts_subset_of_mem h (List.mem_cons_of_mem _ (self_mem_substmts q))

theorem mem_substmts_branch_left {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {p : σ → Bool} {q₁ q₂ r : Turing.TM2.Stmt Γ Λ σ}
    (h : (.branch p q₁ q₂) ∈ substmts r) : q₁ ∈ substmts r :=
  substmts_subset_of_mem h
    (List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl (self_mem_substmts q₁))))

theorem mem_substmts_branch_right {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {p : σ → Bool} {q₁ q₂ r : Turing.TM2.Stmt Γ Λ σ}
    (h : (.branch p q₁ q₂) ∈ substmts r) : q₂ ∈ substmts r :=
  substmts_subset_of_mem h
    (List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr (self_mem_substmts q₂))))

/-- A statement that occurs in the finite control of `tm`. -/
def InProgram (tm : FinTM2) (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) : Prop :=
  ∃ l : tm.Λ, q ∈ substmts (tm.m l)

theorem InProgram.of_root (tm : FinTM2) (l : tm.Λ) : InProgram tm (tm.m l) :=
  ⟨l, self_mem_substmts _⟩

theorem InProgram.of_push {tm : FinTM2} {k f q}
    (h : InProgram tm (.push k f q)) : InProgram tm q :=
  h.imp fun _ => mem_substmts_push

theorem InProgram.of_peek {tm : FinTM2} {k f q}
    (h : InProgram tm (.peek k f q)) : InProgram tm q :=
  h.imp fun _ => mem_substmts_peek

theorem InProgram.of_pop {tm : FinTM2} {k f q}
    (h : InProgram tm (.pop k f q)) : InProgram tm q :=
  h.imp fun _ => mem_substmts_pop

theorem InProgram.of_load {tm : FinTM2} {a q}
    (h : InProgram tm (.load a q)) : InProgram tm q :=
  h.imp fun _ => mem_substmts_load

theorem InProgram.of_branch_left {tm : FinTM2} {p q₁ q₂}
    (h : InProgram tm (.branch p q₁ q₂)) : InProgram tm q₁ :=
  h.imp fun _ => mem_substmts_branch_left

theorem InProgram.of_branch_right {tm : FinTM2} {p q₁ q₂}
    (h : InProgram tm (.branch p q₁ q₂)) : InProgram tm q₂ :=
  h.imp fun _ => mem_substmts_branch_right

theorem mem_stmtPushImage_of_push {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} [Fintype σ] [∀ k, DecidableEq (Γ k)]
    {k : K} (f : σ → Γ k) (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) :
    f v ∈ stmtPushImage (.push k f q) k := by
  simp [stmtPushImage, Finset.mem_union, Finset.mem_image]

theorem mem_stmtPushImage_of_mem_substmts {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} [Fintype σ] [∀ k, DecidableEq (Γ k)]
    {q r : Turing.TM2.Stmt Γ Λ σ} (h : q ∈ substmts r) (k : K) :
    stmtPushImage q k ⊆ stmtPushImage r k := by
  induction r with
  | push k' f' r ih =>
      simp only [substmts, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact Finset.Subset.rfl
      · intro x hx
        have hx' : x ∈ stmtPushImage r k := ih h hx
        simp only [stmtPushImage]
        split_ifs
        · exact Finset.mem_union_left _ hx'
        · exact hx'
  | peek _ _ r ih =>
      simp only [substmts, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact Finset.Subset.rfl
      · simpa [stmtPushImage] using ih h
  | pop _ _ r ih =>
      simp only [substmts, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact Finset.Subset.rfl
      · simpa [stmtPushImage] using ih h
  | load _ r ih =>
      simp only [substmts, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact Finset.Subset.rfl
      · simpa [stmtPushImage] using ih h
  | branch _ r₁ r₂ ih₁ ih₂ =>
      simp only [substmts, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · cases h; exact Finset.Subset.rfl
      · intro x hx; exact Finset.mem_union_left _ (ih₁ h hx)
      · intro x hx; exact Finset.mem_union_right _ (ih₂ h hx)
  | goto _ =>
      simp only [substmts, List.mem_cons, List.not_mem_nil, or_false] at h
      cases h
      exact Finset.Subset.rfl
  | halt =>
      simp only [substmts, List.mem_cons, List.not_mem_nil, or_false] at h
      cases h
      exact Finset.Subset.rfl

/-- The full input-stack alphabet, as a finset. -/
noncomputable def inputLive (tm : FinTM2) : Finset (tm.Γ tm.k₀) :=
  letI := tm.Γk₀Fin
  letI : DecidableEq (tm.Γ tm.k₀) := Classical.decEq _
  Finset.univ

theorem mem_inputLive (tm : FinTM2) (x : tm.Γ tm.k₀) : x ∈ inputLive tm := by
  let _ := tm.Γk₀Fin
  let _ : DecidableEq (tm.Γ tm.k₀) := Classical.decEq _
  simp [inputLive]

/-- Symbols that can appear on stack `k` in a run of `tm`: every input symbol, if `k`
is the input stack, and otherwise the images of all `push` functions to that stack. -/
noncomputable def liveSet (tm : FinTM2) (k : tm.K) : Finset (tm.Γ k) :=
  letI := tm.ΛFin
  letI := tm.σFin
  letI : ∀ k, DecidableEq (tm.Γ k) := fun _ => Classical.decEq _
  let pushes := (Finset.univ : Finset tm.Λ).biUnion fun l => stmtPushImage (tm.m l) k
  if h : k = tm.k₀ then h ▸ inputLive tm else pushes

/-- The finite live alphabet of stack `k`. -/
abbrev Live (tm : FinTM2) (k : tm.K) : Type :=
  {x : tm.Γ k // x ∈ liveSet tm k}

noncomputable instance Live.decidableEq (tm : FinTM2) (k : tm.K) : DecidableEq (Live tm k) :=
  Classical.decEq _

noncomputable instance Live.fintype (tm : FinTM2) (k : tm.K) : Fintype (Live tm k) :=
  letI : DecidableEq (tm.Γ k) := Classical.decEq _
  haveI : DecidablePred (· ∈ liveSet tm k) := fun _ => Classical.propDecidable _
  Finset.Subtype.fintype (liveSet tm k)

theorem mem_liveSet_of_push {tm : FinTM2} {k : tm.K} {f q}
    (hq : InProgram tm (.push k f q)) (v : tm.σ) :
    f v ∈ liveSet tm k := by
  obtain ⟨l, hl⟩ := hq
  let _ := tm.ΛFin
  let _ := tm.σFin
  let _ : ∀ k, DecidableEq (tm.Γ k) := fun _ => Classical.decEq _
  have hpush : f v ∈ stmtPushImage (tm.m l) k :=
    mem_stmtPushImage_of_mem_substmts hl k (mem_stmtPushImage_of_push f q v)
  unfold liveSet
  split_ifs with hk
  · subst hk
    exact mem_inputLive tm (f v)
  · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hpush⟩

theorem mem_liveSet_of_input {tm : FinTM2} (x : tm.Γ tm.k₀) :
    x ∈ liveSet tm tm.k₀ := by
  simp [liveSet, mem_inputLive]

/-- Simulated TM2 configuration: a control label, the internal state, and stacks
restricted to the live alphabet. -/
structure SimCfg (tm : FinTM2) where
  lbl : Option tm.Λ
  st : tm.σ
  stk : ∀ k : tm.K, List (Live tm k)

namespace SimCfg

variable {tm : FinTM2}

/-- Forget liveness annotations and recover a `FinTM2` configuration. -/
def toCfg (c : SimCfg tm) : tm.Cfg where
  l := c.lbl
  var := c.st
  stk := fun k => (c.stk k).map Subtype.val

/-- Every symbol of a list over the input alphabet is live. -/
def ofInputList (tm : FinTM2) (xs : List (tm.Γ tm.k₀)) : List (Live tm tm.k₀) :=
  xs.map fun x => ⟨x, mem_liveSet_of_input x⟩

theorem map_val_ofInputList (tm : FinTM2) (xs : List (tm.Γ tm.k₀)) :
    (ofInputList tm xs).map Subtype.val = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change x :: (ofInputList tm xs).map Subtype.val = x :: xs
      rw [ih]

/-- Initial simulated configuration on an input word. -/
noncomputable def init (tm : FinTM2) (xs : List (tm.Γ tm.k₀)) : SimCfg tm where
  lbl := some tm.main
  st := tm.initialState
  stk := fun k =>
    @dite (List (Live tm k)) (k = tm.k₀) (tm.kDecidableEq k tm.k₀)
      (fun h => by rw [h]; exact ofInputList tm xs)
      (fun _ => [])

theorem toCfg_init (tm : FinTM2) (xs : List (tm.Γ tm.k₀)) :
    (init tm xs).toCfg = initList tm xs := by
  refine (Turing.TM2.Cfg.mk.injEq _ _ _ _ _ _).mpr ⟨rfl, rfl, ?_⟩
  funext k
  dsimp [init, toCfg, initList]
  split_ifs with h
  · subst h
    exact map_val_ofInputList tm xs
  · rfl

end SimCfg
