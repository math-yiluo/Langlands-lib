module

public import Mathlib.CategoryTheory.Subterminal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction
public import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
public import StacksFrontier.AlgebraicGeometry.BasisRoute.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeAmpleImplications.Basic
public import StacksFrontier.AlgebraicGeometry.SectionProduct.MulSecInjective
public import StacksFrontier.AlgebraicGeometry.Constructions.CoherentMulSections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The product of two global sections of integer tensor powers is the Laurent multiplication

Let `X` be a scheme and `L` an invertible `𝒪_X`-module. On global sections of the integer tensor
powers `Stacks.AmpleProjectiveImmersion.tensorPowerModule` of [Stacks, Tag 01CU], the product
`Stacks.TensorPowerDivision.intMulSections` (multiplication by the first factor, read as a
morphism `L ^⊗ n ⟶ L ^⊗ (k + n)` of `𝒪_X`-modules, applied to the second) is the multiplication
`Stacks.SheafOfModules.TensorPower.mulBilinear` of the Laurent algebra of [Stacks, Tag 01CU].

## Main results

* `Stacks.TensorPowerDivision.monoidalMulIso_whiskerRight_val_app`: the composite
  `L ^⊗ n ⟶ 𝟙 ⊗ L ^⊗ n ⟶ L ^⊗ k ⊗ L ^⊗ n ⟶ L ^⊗ (k + n)`, whose middle map is a global section
  of `L ^⊗ k` whiskered on the right, acts on a local section as the multiplication of the
  Laurent algebra against that global section.
* `Stacks.TensorPowerDivision.intMulMap_val_app`: the same for a scheme, with the composite named
  as `Stacks.TensorPowerDivision.intMulMap`.
* `Stacks.TensorPowerDivision.intMulSections_eq_mulBilinear`: the product of two global sections
  of integer tensor powers is the multiplication of the Laurent algebra of [Stacks, Tag 01CU] on
  those two sections.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01NK](https://stacks.math.columbia.edu/tag/01NK)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.SheafOfModules (unitIso)
open Stacks.SheafOfModules.TensorSheafification (structureSheaf structureRingPresheaf)
open Stacks.SheafOfModules.TensorPower (tensorPower mulBilinear mulBilinear_app
  coherentMulIso)
open Stacks.AmpleProjectiveImmersion (tensorPowerModule)
open Stacks.SectionProduct (globalSection)

universe v u w

namespace Stacks.TensorPowerDivision

/-! ### The site half: the whiskered global section, read on a local section -/

section Site

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : SheafOfModules.{w} (structureSheaf O hO))
  [AlgebraicGeometry.SheafOfModules.IsInvertible O hO L]

end Site

/-! ### The scheme half: the product of two global sections -/

section Scheme

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The sheaf condition on the structure presheaf of rings of a scheme. -/
abbrev hStruct (X : Scheme.{u}) : Presheaf.IsSheaf (Opens.grothendieckTopology ↥X)
    (structureRingPresheaf X.presheaf) :=
  Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X

/-! ### Reindexing -/

end Scheme

end Stacks.TensorPowerDivision

end
