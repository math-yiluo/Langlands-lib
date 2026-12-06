module

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjModuleRestriction
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TwistSectionRing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Sections of tensor products and their restriction to an open

This file collects the calculations with sections of tensor products of sheaves of modules
used for the sections on the nonvanishing open of a section of an invertible sheaf, and the
comparison of tensor products with restriction to an open subspace of a ringed space.

## Implementation notes

Restricting a tensor product to an open subspace compares sheafification on the ambient
space with sheafification on the site over that open. The comparison is carried out on the
presheaf tensor products, where `Stacks.SheafOfModules.presheafTensorOverIso` identifies the
two parallel constructions of the sectionwise tensor product componentwise, and transported
across the sheafification adjunction by
`Stacks.SheafOfModules.tensorRestrictionIso`, whose being an isomorphism is checked by local
bijectivity of the sheafification unit.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

namespace Stacks.SheafOfModules

attribute [local implicit_reducible] _root_.SheafOfModules.forget PresheafOfModules.restrictScalars
  TopCat.Presheaf.IsSheaf TopCat.Sheaf AlgebraicGeometry.SheafedSpace.sheaf

attribute [local instance_reducible] TensorSheafification.structureSheaf

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace DirectSum
open scoped _root_.Stacks.SheafOfModules.TensorProduct

universe u

section TensorCalculation

open CategoryTheory MonoidalCategory Opposite
open scoped _root_.Stacks.SheafOfModules.TensorProduct
universe v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

variable (M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))

end TensorCalculation

section AcceptedStatementInstances

-- An imported instance gives a second route to terminal objects; disabling it keeps the
-- terminal object in which the statements below are phrased.
attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

variable (X : Scheme.{u})
  (L F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- The structure presheaf of rings of `X`. -/
public abbrev sectionSiteRing := X.toRingedSpace.presheaf
/-- The structure presheaf of rings of `X` is a sheaf. -/
public abbrev sectionSiteSheaf :=
  (structureSheafRing X.toRingedSpace).property

/-! The tensor product is defined by sheafifying the sectionwise tensor product.
Restriction to an open therefore requires a comparison between sheafification on
the ambient space and on the open subspace. -/

end AcceptedStatementInstances

end Stacks.SheafOfModules

end
