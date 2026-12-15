/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.NP
import PCNP.Encoding
import PCNPBridge.ToSingleTapeBound

/-!
# Frontier class names and the intermediate P vs NP comparison

This module is the only place in the project that imports
`Cslib.Complexity.P` and `Cslib.Complexity.NP`. Those classes live in
the `PCNPBridge` lake target so that the default `PCNP` target stays
small enough to kernel-check on a 15 GiB machine.

## Proved in this file

* `polynomiallyBounded_simTime` is imported from `ToSingleTapeBound`.
* `isVerifier_cookCert_of_padding`: the named `IsVerifier.of_padding`
  form of `Env.cookCert_padded_iff`.
* `PeqNP_encWord_of_cslibPeqNP`: if P and NP agree for every encoding,
  then they agree on `encWord σ` for every finite alphabet of size > 1.

## Not claimed in this file

* The membership transfers and class-equality equivalences live in
  later files: `Env.mem_P_iff_mem_cslibP` in `EncodeSimP`,
  `Env.mem_NP_iff_mem_cslibNP` in `EncodeSimNP`, and
  `Env.PeqNP_iff_PeqNP_encWord`, `Env.CslibPeqNP_of_PeqNP_encWord`,
  `Env.PeqNP_iff_CslibPeqNP` in `PeqNPEquiv`.
-/

namespace Env

/-- Membership of a Cook language in frontier `P`, under `encWord`. -/
def InCslibP {σ : Type} [Fintype σ] (L : Language σ) : Prop :=
  L ∈ Cslib.Complexity.P (encWord σ)

/-- Membership of a Cook language in frontier `NP`, under `encWord`. -/
def InCslibNP {σ : Type} [Fintype σ] (L : Language σ) : Prop :=
  L ∈ Cslib.Complexity.NP (encWord σ)

/-- The named `IsVerifier` form of `cookCert_padded_iff`. This is the
length-alignment half of the NP transfer; it does not claim that `V` is
computable in polynomial time. -/
theorem isVerifier_cookCert_of_padding {σ σ₁ : Type} [Fintype σ] [Fintype σ₁]
    {L : Language σ} {k : ℕ} (V : List σ × List Bool → Bool)
    (sound : ∀ w cert,
      cert.length = (cookCertPoly σ₁ k).eval (encWord σ w).length →
        V (w, cert) = true → w ∈ L)
    (complete : ∀ w ∈ L, ∃ y : List σ₁, y.length ≤ w.length ^ k ∧
      ∀ pad, V (w, encWord σ₁ y ++ List.replicate pad false) = true) :
    Cslib.Complexity.IsVerifier (encWord σ) (cookCertPoly σ₁ k) V L := by
  refine Cslib.Complexity.IsVerifier.of_padding sound ?_
  intro w hw
  obtain ⟨y, hy, hV⟩ := complete w hw
  exact ⟨encWord σ₁ y, encWord_cert_length_le w y hy, hV⟩

/-- Equality of frontier `P` and `NP` on every type and encoding. -/
def CslibPeqNP : Prop :=
  ∀ (α : Type) (enc : α ↪ List Bool),
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc

/-- Intermediate comparison: frontier `P` and `NP` agree on `encWord σ`
for every finite alphabet of size at least 2. This is the closest form
of `Env.PeqNP ↔ ∀ α enc, P enc = NP enc`. The biconditional itself
is proved in `PeqNPEquiv`. -/
def PeqNP_encWord : Prop :=
  ∀ (σ : Type) [DecidableEq σ] [Fintype σ],
    1 < Fintype.card σ →
      Cslib.Complexity.P (encWord σ) = Cslib.Complexity.NP (encWord σ)

/-- If frontier `P` and `NP` agree for every encoding, they agree on
every `encWord σ`. The converse is `CslibPeqNP_of_PeqNP_encWord`
in `PeqNPEquiv`. -/
theorem PeqNP_encWord_of_cslibPeqNP (h : CslibPeqNP) : PeqNP_encWord :=
  fun σ _ _ _ => h (List σ) (encWord σ)

end Env
