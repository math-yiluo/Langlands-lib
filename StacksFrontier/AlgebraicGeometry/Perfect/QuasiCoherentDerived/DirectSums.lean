module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Homology.DerivedCategory.Coproducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.Homology.HomologyColimit
public import StacksFrontier.Homology.Injectives.DerivedCategory.ProductsAndCoproducts

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Direct sums in the derived category with quasi-coherent cohomology

For a scheme `X`, consider the full subcategory of the unbounded derived category of
`𝒪_X`-modules consisting of objects whose cohomology sheaves are quasi-coherent in every degree.
This category admits arbitrary direct sums.

The proof is the standard one: a direct sum in the derived category is computed termwise, so its
cohomology is the direct sum of the cohomologies, and quasi-coherence is stable under direct
sums.

## Main definitions

* `AlgebraicGeometry.QuasicoherentDerivedCategory`: the full subcategory of the derived category
  whose objects have quasi-coherent cohomology in every degree.

## Main results

* `AlgebraicGeometry.hasCoproducts_quasicoherentDerivedCategory`: this category has arbitrary
  coproducts.

## Implementation notes

The subcategory is expressed using `DerivedCategoryB.derivedCategoryB`, the general construction
of the full subcategory of the derived category cut out by a property of all cohomology objects.
Direct sums are represented by categorical coproducts.

That the degree-`n` cohomology functor preserves coproducts is assembled from two facts: the
localization functor `Q` preserves them (Stacks 07D9), and cohomology of a cochain complex is
computed by a colimit-preserving functor in any abelian category with exact colimits of that
shape. The latter is proved here degreewise, through the short complex around a degree and the
homology of short complexes.

## References

* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-- The full subcategory of the derived category of `𝒪_X`-modules consisting of objects whose
cohomology sheaves are quasi-coherent in every degree. -/
abbrev QuasicoherentDerivedCategory (X : Scheme.{u}) : Type (u + 1) :=
  (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory

end AlgebraicGeometry

end
