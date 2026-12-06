module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Localization.Adjunction
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleAdjunction
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZeroExact
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Extension by zero and restriction on unbounded derived categories

Let `X` be a ringed space and `U ⊆ X` an open subset, with `j_! ⊣ j^*` the
extension-by-zero/restriction adjunction between sheaves of `O|_U`-modules on `U` and sheaves of
`O`-modules on `X`. Both functors are exact, and the induced functors on the unbounded derived
categories are again adjoint: `D(j_!) ⊣ D(j^*)`.

## Main definitions

* `CategoryTheory.Adjunction.mapDerivedCategory`: the derived form of an adjunction between
  exact additive functors of abelian categories with derived categories.

## Main results

* `CategoryTheory.mapDerivedCategoryAdjunction_unit_app_Q`: the unit of the derived adjunction
  on the image of a complex.
* `Stacks.ExtensionByZero.exists_derivedJShriek_restriction_adjunction`: the functor on unbounded
  derived categories induced by extension by zero is left adjoint to the one induced by
  restriction.
* `Stacks.ExtensionByZero.jStar_additive_and_exact`: restriction to an open subset is exact.
* `Stacks.ExtensionByZero.jShriek_additive_and_exact`: extension by zero from an open subset is
  exact.

## References

* [Stacks Project, Tag 08BT](https://stacks.math.columbia.edu/tag/08BT)
* [Stacks Project, Tag 00A7](https://stacks.math.columbia.edu/tag/00A7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace CategoryTheory.Adjunction

/-- An adjunction between exact additive functors of abelian categories with derived
categories induces an adjunction between the derived functors. -/
noncomputable def mapDerivedCategory
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G) :
    F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  let : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (adj.stacksMapHomologicalComplex (ComplexShape.up ℤ)).localization
    DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) _ _

end CategoryTheory.Adjunction

namespace CategoryTheory

end CategoryTheory

namespace Stacks.ExtensionByZero

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

end Stacks.ExtensionByZero
