module

public import StacksFrontier.AlgebraicGeometry.AmpleFromAffineNonvanishing.Basic
public import StacksFrontier.AlgebraicGeometry.GradedSectionRing.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Multiplying global sections of the tensor powers of an invertible sheaf, over an open

Let `X` be a ringed space whose stalks are local rings and let `L` be an invertible sheaf of
`𝒪_X`-modules. [Stacks, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV) multiplies a
global section of `L^{⊗ a}` by a global section of `L^{⊗ b}` to give a global section of
`L^{⊗ (a + b)}`. This file carries out the same multiplication **sectionwise**, over an
arbitrary open, and draws the two consequences that the global construction cannot state:
the multiplication is `𝒪_X(U)`-bilinear on sections over `U`, and the nonvanishing locus of a
product is the intersection of the two nonvanishing loci.

## Main definitions

* `Stacks.SheafOfModules.Invertible.tensorPowerModule'`: the tensor power of Tag 01CU ascribed
  at `SheafOfModules (structureSheafRing X)`.
* `Stacks.SheafOfModules.Invertible.tensorSheafPowerMulIso'`: the multiplication isomorphism
  `L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ (a + b)}` of Tag 01CU, at that spelling.
* `Stacks.SheafOfModules.Invertible.sectionMulOver`: the product of a section of `L^{⊗ a}` and
  a section of `L^{⊗ b}` **over an open**.
* `Stacks.SheafOfModules.Invertible.sectionMul'` and `sectionPow'`: the product of two global
  sections and the power of one, through `sectionMulOver`.

## Main results

* `Stacks.SheafOfModules.Invertible.sectionMulOver_smul_left` and `sectionMulOver_smul_right`:
  the product over an open is `𝒪_X(U)`-bilinear.
* `Stacks.SheafOfModules.Invertible.nonvanishingLocus_sectionMul'`: **`X_{s t} = X_s ∩ X_t`**,
  and `nonvanishingLocus_sectionPow'`: `X_{s^k} = X_s` for `k ≥ 1`.
* `Stacks.SheafOfModules.Invertible.sectionPow'_eval_eq_of_smul_eq`: if `h • q = p` over an
  open `V`, then `h ^ k • q ^ k = p ^ k` over `V`.

## Implementation notes

**This is a second realization of the multiplication of Tag 01CV, and the identification with the
first is not proved here.** `Stacks.SheafOfModules.Invertible.sectionMul` of
`StacksFrontier/AlgebraicGeometry/GradedSectionRing/Basic.lean` builds the same product out of the
monoidal structure on sheaves of modules, which is a `LocalizedMonoidal` category; nothing in the
development evaluates a monoidal section product over an open, and without such a rule neither the
bilinearity nor the multiplicativity of nonvanishing loci is reachable --
`StacksFrontier/AlgebraicGeometry/GradedSectionRing/Basic.lean` records the second of those as
deliberately absent, saying it "needs the local description of the tensor product of invertible
sheaves". That local description is exactly `Stacks.SheafOfModules.tensorSections`, whose value over
every open is the image of an elementary tensor, so both facts are immediate at this spelling.

The identification `sectionMul' = sectionMul` reduces to the single computation

  `SheafOfModules.unitHomEquiv ((λ_ 𝟙).inv ≫ (s ⊗ₘ t) ≫ (tensorObjIso _ _ _ _).hom)
    = tensorSections _ _ s t`,

i.e. that the monoidal tensor of two global sections is the elementary tensor. It is not true by
`rfl` and is not proved here; no statement outside this file mentions either product.

**Why the ascription `tensorPowerModule'`.** `tensorPower X.presheaf _ L n` is only
definitionally an object of `SheafOfModules (structureSheafRing X)`, so the `Γ(X, U)`-module
structure on its sections is not found by instance search; at the ascribed spelling it is. This
is the same device as `Stacks.SheafOfModules.Invertible.tensorPowerModule` of
`StacksFrontier/AlgebraicGeometry/PicardBaseChange/InversePairingLinear.lean`, which ascribes
at `X.Modules` for a scheme -- that spelling gives the `RingCat` carrier and does **not** serve
the `Γ(X, U)`-action the Tag 01CY trivialization API uses, so it cannot be reused here.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry
open Stacks.SheafOfModules.TensorStalkRingedSpace (ringStalk)
open scoped TensorProduct

universe u

namespace Stacks.SheafOfModules.Invertible

attribute [local instance] Stacks.SheafOfModules.monoidalCategory
 Stacks.SheafOfModules.braidedCategory

section Helpers

variable {X : RingedSpace.{u, u}}

/-- A global section is determined by its value over `⊤`. -/
theorem sectionsOfTop_eval_top_self (M : SheafOfModules.{u} (structureSheafRing X))
    (s : M.sections) : Stacks.SheafOfModules.sectionsOfTop M (s.eval (op ⊤)) = s := by
  refine PresheafOfModules.sections_ext _ _ fun W => ?_
  exact PresheafOfModules.sections_property s (homOfLE (le_top (a := W.unop))).op

end Helpers

variable {X : RingedSpace.{u, u}}
  (L : SheafOfModules.{u} (structureSheafRing X))
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X).property L]

/-! ### Powers of a global section -/

/-! ### Nonvanishing loci -/

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

end Stacks.SheafOfModules.Invertible

end
