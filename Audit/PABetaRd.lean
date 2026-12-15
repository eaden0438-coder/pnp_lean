import Audit.PABetaEx

/-! # β read-back — a β-code determines the decoded values (purely syntactic LK2). -/

set_option linter.all false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic

namespace PCNPStep2.CU

section RemU
variable {H : Finset (Proposition ℒₒᵣ)}

/-- remainders are unique: `rem(z,B) = y₁`, `rem(z,B) = y₂` ⊢ `y₁ = y₂`. -/
theorem PA_rem_unique {z B y1 y2 : SyntacticTerm ℒₒᵣ} (h1 : Hyp PAm H (remS z B y1)) (h2 : Hyp PAm H (remS z B y2)) :
    Hyp PAm H “!!y1 = !!y2” := by
  refine Hyp.exK (φ := “!!(Rew.bShift z) = #0 * !!(Rew.bShift B) + !!(Rew.bShift y1)” ⋏ “!!(Rew.bShift y1) < !!(Rew.bShift B)”)
    h1 (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := “!!(Rew.shift z) = &0 * !!(Rew.shift B) + !!(Rew.shift y1)” ⋏ “!!(Rew.shift y1) < !!(Rew.shift B)”)
    (by simp) a
  refine Hyp.exK (φ := “!!(Rew.bShift (Rew.shift z)) = #0 * !!(Rew.bShift (Rew.shift B)) + !!(Rew.bShift (Rew.shift y2))” ⋏
      “!!(Rew.bShift (Rew.shift y2)) < !!(Rew.bShift (Rew.shift B))”) (Hyp.conv (by simp [remS]) (s1 h2)) (fun {H2} s2 b => ?_)
  have b' := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift z)) = &0 * !!(Rew.shift (Rew.shift B)) + !!(Rew.shift (Rew.shift y2))” ⋏
    “!!(Rew.shift (Rew.shift y2)) < !!(Rew.shift (Rew.shift B))”) (by simp) b
  have a2 := Hyp.conv (ψ := “!!(Rew.shift (Rew.shift z)) = &1 * !!(Rew.shift (Rew.shift B)) + !!(Rew.shift (Rew.shift y1))” ⋏
    “!!(Rew.shift (Rew.shift y1)) < !!(Rew.shift (Rew.shift B))”) (by simp) (s2 a')
  have u := PA_divmod_unique_syn a2.andR b'.andR (PA_eq_trans_syn (PA_eq_symm_syn a2.andL) b'.andL)
  exact Hyp.conv (by simp) u.andR

/-- congruence of `remS` in the remainder. -/
theorem PA_rem_congr {z B y y' : SyntacticTerm ℒₒᵣ} (e : Hyp PAm H “!!y = !!y'”) (h : Hyp PAm H (remS z B y)) :
    Hyp PAm H (remS z B y') := by
  refine Hyp.exK (φ := “!!(Rew.bShift z) = #0 * !!(Rew.bShift B) + !!(Rew.bShift y)” ⋏ “!!(Rew.bShift y) < !!(Rew.bShift B)”)
    h (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := “!!(Rew.shift z) = &0 * !!(Rew.shift B) + !!(Rew.shift y)” ⋏ “!!(Rew.shift y) < !!(Rew.shift B)”)
    (by simp) a
  have e' := Hyp.conv (ψ := “!!(Rew.shift y) = !!(Rew.shift y')”) (by simp) (s1 e)
  exact Hyp.conv (by simp [remS]) (PA_rem_intro &0
    (PA_eq_trans_syn a'.andL (PA_add_congr_syn (PA_eq_refl_syn _) e')) (PA_lt_congr_syn e' (PA_eq_refl_syn _) a'.andR))

end RemU

section Rd
variable {G : Finset (Proposition ℒₒᵣ)}

/-- unpack a β-code at `i < N`. -/
theorem PA_seqS_at (θ : Semisentence ℒₒᵣ 2) {N m z i : SyntacticTerm ℒₒᵣ} (hs : Hyp 𝗣𝗔 G (seqS θ N m z))
    (hi : Hyp 𝗣𝗔 G “!!i < !!N”) :
    Hyp 𝗣𝗔 G (∃¹ (θF θ (Rew.bShift i) #0 ⋏ remS (Rew.bShift z) (βmod (Rew.bShift m) (Rew.bShift i)) #0)) := by
  have h0 := Hyp.conv (ψ := “!!i < !!N” 🡒 ∃¹ (θF θ (Rew.bShift i) #0 ⋏ remS (Rew.bShift z) (βmod (Rew.bShift m) (Rew.bShift i)) #0))
    (by simp [seqS, βmod]) (Hyp.allE (φ := “#0 < !!(Rew.bShift N)” 🡒 ∃¹ (θF θ #1 #0 ⋏
      remS (Rew.bShift (Rew.bShift z)) (βmod (Rew.bShift (Rew.bShift m)) #1) #0)) hs i)
  exact h0.mp hi

/-- **read-back, value side**: if `z` β-codes `θ` up to `N`, `i < N`, and `y` is the remainder of `z`
modulo `(i+1)m+1`, then `θ(i, y)`. -/
theorem PA_beta_decode (θ : Semisentence ℒₒᵣ 2) {N m z i y : SyntacticTerm ℒₒᵣ} (hs : Hyp 𝗣𝗔 G (seqS θ N m z))
    (hi : Hyp 𝗣𝗔 G “!!i < !!N”) (hr : Hyp 𝗣𝗔 G (remS z (βmod m i) y)) : Hyp 𝗣𝗔 G (θF θ i y) := by
  refine Hyp.exK (PA_seqS_at θ hs hi) (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := θF θ (Rew.shift i) &0 ⋏ remS (Rew.shift z) (βmod (Rew.shift m) (Rew.shift i)) &0)
    (by simp [βmod]) a
  have hr' := Hyp.conv (ψ := remS (Rew.shift z) (βmod (Rew.shift m) (Rew.shift i)) (Rew.shift y)) (by simp [βmod]) (s1 hr)
  have e := up2 (fun _ a b => PA_rem_unique a b) a'.andR hr'
  have := hyp_leib_subst (T := 𝗣𝗔) (fun _ h => PAm_subset_PA h) (Rewriting.emb θ : Semiformula ℒₒᵣ ℕ 2)
    ![Rew.shift i, &0] ![Rew.shift i, Rew.shift y] (fun j => by
      fin_cases j
      · exact up (PA_eq_refl_syn _)
      · simpa using e) a'.andL
  exact Hyp.conv (rew_θF θ Rew.shift i y).symm this

/-- **read-back, code side**: if `θ(i,·)` is functional, then every `y` with `θ(i, y)` is the decoded
remainder of `z` modulo `(i+1)m+1`. -/
theorem PA_beta_decode_rem (θ : Semisentence ℒₒᵣ 2) {N m z i y : SyntacticTerm ℒₒᵣ}
    (hfun : Hyp 𝗣𝗔 G (∀¹ ∀¹ (θF θ (Rew.bShift (Rew.bShift i)) #1 🡒 (θF θ (Rew.bShift (Rew.bShift i)) #0 🡒 “#1 = #0”))))
    (hs : Hyp 𝗣𝗔 G (seqS θ N m z)) (hi : Hyp 𝗣𝗔 G “!!i < !!N”) (hy : Hyp 𝗣𝗔 G (θF θ i y)) :
    Hyp 𝗣𝗔 G (remS z (βmod m i) y) := by
  refine Hyp.exK (PA_seqS_at θ hs hi) (fun {H1} s1 a => ?_)
  have a' := Hyp.conv (ψ := θF θ (Rew.shift i) &0 ⋏ remS (Rew.shift z) (βmod (Rew.shift m) (Rew.shift i)) &0)
    (by simp [βmod]) a
  have hf1 := Hyp.conv (ψ := ∀¹ (θF θ (Rew.bShift (Rew.shift i)) &0 🡒 (θF θ (Rew.bShift (Rew.shift i)) #0 🡒 “&0 = #0”)))
    (by simp) (Hyp.allE (Hyp.conv (ψ := ∀¹ ∀¹ (θF θ (Rew.bShift (Rew.bShift (Rew.shift i))) #1 🡒
      (θF θ (Rew.bShift (Rew.bShift (Rew.shift i))) #0 🡒 “#1 = #0”))) (by simp) (s1 hfun)) &0)
  have hf2 := Hyp.conv (ψ := θF θ (Rew.shift i) &0 🡒 (θF θ (Rew.shift i) (Rew.shift y) 🡒 “&0 = !!(Rew.shift y)”))
    (by simp) (Hyp.allE hf1 (Rew.shift y))
  have hy' := Hyp.conv (ψ := θF θ (Rew.shift i) (Rew.shift y)) (by simp) (s1 hy)
  have e := (hf2.mp a'.andL).mp hy'
  exact Hyp.conv (by simp [βmod]) (up2 (fun _ a b => PA_rem_congr a b) e a'.andR)

/-- **uniqueness of decoded values**: two decoded values at the same `i` coincide, and each satisfies `θ(i,·)`. -/
theorem PA_beta_decode_unique (θ : Semisentence ℒₒᵣ 2) {N m z i y1 y2 : SyntacticTerm ℒₒᵣ}
    (hs : Hyp 𝗣𝗔 G (seqS θ N m z)) (hi : Hyp 𝗣𝗔 G “!!i < !!N”)
    (h1 : Hyp 𝗣𝗔 G (remS z (βmod m i) y1)) (h2 : Hyp 𝗣𝗔 G (remS z (βmod m i) y2)) :
    Hyp 𝗣𝗔 G (“!!y1 = !!y2” ⋏ (θF θ i y1 ⋏ θF θ i y2)) :=
  Hyp.andI (up2 (fun _ a b => PA_rem_unique a b) h1 h2)
    (Hyp.andI (PA_beta_decode θ hs hi h1) (PA_beta_decode θ hs hi h2))

/-- with `θ` functional at `i`: `θ(i, y)` iff `y` is the decoded remainder (both directions as derivations). -/
theorem PA_beta_decode_iff (θ : Semisentence ℒₒᵣ 2) {N m z i y : SyntacticTerm ℒₒᵣ}
    (hfun : Hyp 𝗣𝗔 G (∀¹ ∀¹ (θF θ (Rew.bShift (Rew.bShift i)) #1 🡒 (θF θ (Rew.bShift (Rew.bShift i)) #0 🡒 “#1 = #0”))))
    (hs : Hyp 𝗣𝗔 G (seqS θ N m z)) (hi : Hyp 𝗣𝗔 G “!!i < !!N”) :
    Hyp 𝗣𝗔 G ((θF θ i y 🡒 remS z (βmod m i) y) ⋏ (remS z (βmod m i) y 🡒 θF θ i y)) := by
  refine Hyp.andI (Hyp.impI (Hyp.intro_use (fun h => ?_))) (Hyp.impI (Hyp.intro_use (fun h => ?_)))
  · exact PA_beta_decode_rem θ (Hyp.wkAs' hfun h) (Hyp.wkAs' hs h) (Hyp.wkAs' hi h) h
  · exact PA_beta_decode θ (Hyp.wkAs' hs h) (Hyp.wkAs' hi h) h

end Rd

end PCNPStep2.CU
