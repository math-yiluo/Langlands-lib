module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import StacksCore.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Localization and quotients of rings -/

@[expose] public section

variable {A : Type*} [CommRing A] (S : Submonoid A) (I : Ideal A)
variable (A_S : Type*) [CommRing A_S] [Algebra A A_S] [IsLocalization S A_S]

namespace IsLocalization

variable (Q : Type*) [CommRing Q] [Algebra (A ⧸ I) Q]
variable [IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) S) Q]

end IsLocalization

/-- Localizing the submodule `I • ⊤` gives the extended ideal acting on the localized module.

Three Mathlib rewrites in one place — `Submodule.localized'_smul`, `Ideal.localized'_eq_map`,
`Submodule.localized'_top` — which is the idiom Mathlib itself uses at
`RingTheory/Support.lean`'s `Module.support_quotient`. -/
theorem Submodule.localized'_smul_top {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module A X] [Module A Y] [Module A_S Y] [IsScalarTower A A_S Y]
    (φ : X →ₗ[A] Y) [IsLocalizedModule S φ] :
    (I • (⊤ : Submodule A X)).localized' A_S S φ = I.map (algebraMap A A_S) • ⊤ := by
  rw [Submodule.localized'_smul, Ideal.localized'_eq_map, Submodule.localized'_top]

section AddIdeal

variable {B : Type*} [CommRing B] (T : Submonoid B) (J : Ideal B)
variable (B_T : Type*) [CommRing B_T] [Algebra B B_T]

end AddIdeal
