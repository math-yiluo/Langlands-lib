module

public import StacksFrontier.Homology.DerivedCategory.MapHomologyIso
public import StacksFrontier.Homology.ExtendScalars.IndependentUniverses
public import StacksFrontier.Homology.KFlat.ChosenResolution
public import StacksFrontier.RingTheory.LocalCohomology.ModelComparison.Noetherian
public import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The base-change comparison for local cohomology with general support

Let `f : A →+* B` be a ring map and `T ⊆ Spec A`, with preimage `T' = (Spec f)⁻¹(T)`. This file
builds the degree-zero change-of-rings map `Γ_T(M) ⊗_A B ⟶ Γ_{T'}(M ⊗_A B)`, right derives it
on the degreewise model of extension of scalars when that functor is left exact, and transports
it to `derivedExtensionScalarsGeneral`, giving the canonical comparison
`derivedSectionsWithSupportInBaseChangeMap`, compatible with the augmentations and natural in
the support.

## Main definitions

* `Stacks.LocalCohomology.sectionsWithSupportInBaseChangeNatTrans` — the degree-zero
  change-of-rings map on supported sections.
* `Stacks.LocalCohomology.derivedSectionsWithSupportInBaseChangeMap` — its right derived
  functor, the canonical base-change comparison on the unbounded derived category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v uB w

namespace Stacks.LocalCohomology

section BaseChange

open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

variable {A : Type u} {B : Type uB} [CommRing A] [CommRing B]

section Exact

/-- For a flat ring map, derived extension of scalars is the degreewise functor read on derived
categories. -/
def derivedExtensionScalarsIsoMapDerivedCategory (f : A →+* B)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, uB, max u uB v} f)] :
    (derivedExtensionScalarsGeneral.{u, v, uB} f).functor ≅
      (ModuleCat.extendScalars.{u, uB, max u uB v} f).mapDerivedCategory := by
  let F := ModuleCat.extendScalars.{u, uB, max u uB v} f
  let D := derivedExtensionScalarsGeneral.{u, v, uB} f
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{max u uB v} A) (ComplexShape.up ℤ))
    F.mapDerivedCategory F.mapDerivedCategoryFactors
  exact Functor.leftDerivedNatIso D.functor F.mapDerivedCategory D.comparison
    F.mapDerivedCategoryFactors.hom
    (HomologicalComplex.quasiIso (ModuleCat.{max u uB v} A) (ComplexShape.up ℤ)) (Iso.refl _)

end Exact

section Canonical

end Canonical

end BaseChange

end Stacks.LocalCohomology

end
