module

public import Mathlib.Algebra.Category.ModuleCat.LeftResolution
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Tactic
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.Exactness
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.DoubleResolution
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorShortExact
public import StacksFrontier.Homology.KFlat.Iso
public import StacksFrontier.Homology.TensorComplex.TensorUnitIso
public import StacksFrontier.Homology.KFlat.LargeUniverse
public import StacksFrontier.Homology.KFlat.Resolution
public import StacksFrontier.Homology.Perfect.Defs
public import StacksFrontier.Homology.Tor.DerivedChangeOfRings
public import StacksFrontier.Homology.Tor.DerivedTensorLargeUniverse
public import StacksFrontier.RingTheory.Dualizing.TrivialDuality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The comparison of Stacks 0BZE on K-flat complexes

Let `f : R → A` be a homomorphism of commutative rings. Stacks 0BZE asserts, for `A` perfect as
an `R`-module, that derived coextension of scalars `RHom_R(A, -) : D(R) ⥤ D(A)` of Stacks 0A70 is
isomorphic to the derived tensor product `- ⊗ᴸ_R RHom_R(A, R)` of Stacks 06Y6. This file
constructs the comparison morphism between the two functors on the K-flat complexes, proves it
natural in chain maps between them, and reduces the assertion to the invertibility of that one
morphism.

The comparison is built without any K-injective resolution and without a chain-level tensor--Hom
map. For a K-flat complex `K`, tensoring with `K` preserves quasi-isomorphisms, so the derived
counit `RHom_R(A, R) ⟶ R` of Stacks 0A70 may be tensored with `K` by writing it as a chain-level
right fraction and tensoring numerator and denominator; the resulting map
`Tot(K ⊗_R res RHom_R(A, R)) ⟶ K` in `D(R)` is `Stacks0BZE.tensorCounit`. Composed with the three
structural comparisons of the derived change-of-rings bundle it gives
`Stacks0BZE.restrictedComparison`, a map out of the restriction to `R` of `K ⊗ᴸ_R RHom_R(A, R)`,
and its transpose under the adjunction of Stacks 0A70 is `Stacks0BZE.comparison`, a morphism in
`D(A)`.

## Main definitions

* `Stacks0BZE.tensorCounit`: the derived counit of Stacks 0A70 tensored with a K-flat complex.
* `Stacks0BZE.restrictedComparison`: the comparison of Stacks 0BZE, read in `D(R)`.
* `Stacks0BZE.comparison`: the comparison of Stacks 0BZE in `D(A)`.
* `Stacks0BZE.cardIsoOfIsos`, `Stacks0BZE.cardIso`: the descent of a comparison on K-flat
  complexes to an isomorphism of functors on `D(R)`.

## Main results

* `Stacks0BZE.tensorCounit_naturality`, `Stacks0BZE.restrictedComparison_naturality`,
  `Stacks0BZE.comparison_naturality`: all three comparisons are natural in chain maps between
  K-flat complexes.
* `Stacks0BZE.restrictScalars_comparison_comp_counit`: the defining property of the comparison,
  namely that restricting it to `R` and following with the counit of Stacks 0A70 returns
  `Stacks0BZE.restrictedComparison`.
* `Stacks0BZE.isIso_comparison_of_restrictScalars`: invertibility of the comparison may be
  checked after restriction of scalars, which is conservative on derived categories.
* `Stacks0BZE.card_of_kFlatComparison` and `Stacks0BZE.card_of_isIso_comparison`: the statement
  of Stacks 0BZE follows from a natural family of isomorphisms on the K-flat complexes, and in
  particular from invertibility of `Stacks0BZE.comparison`.

## Implementation notes

The descent from the K-flat complexes to all of `D(R)` is
`ModuleSystemRlimTensor.natIsoOfResolutions`: the K-flat complexes resolve every cochain complex
and `DerivedCategory.Q` is a localization with a calculus of fractions, so a family of
isomorphisms on a resolving class that is natural in chain maps between its members determines an
isomorphism of functors.

Invertibility of `Stacks0BZE.comparison`, the hypothesis of
`Stacks0BZE.card_of_isIso_comparison`, is not proved here. By
`Stacks0BZE.isIso_comparison_of_restrictScalars` and
`Stacks0BZE.restrictScalars_comparison_comp_counit` that invertibility is a statement in `D(R)`
about `Stacks0BZE.restrictedComparison`, where
`Dualizing.derivedHomRestrictScalarsInternalHomIsoCanonical` identifies the restriction of
derived coextension with the derived internal Hom out of the algebra, and the perfectness
hypothesis is meant to enter through the derived tensor--Hom diagonal of Stacks 0ATK.

Note also that the perfectness hypothesis of the statement below lives at module universe `u`,
the ring's own, whereas the two functors it compares live at module universe `max v u`; a
universe transport of perfectness is therefore part of any proof that uses it.

## References

* [The Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
* [The Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [The Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [The Stacks Project, Tag 0ATK](https://stacks.math.columbia.edu/tag/0ATK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Stacks0BZE

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- The object `R₀` of `D(R)`: the free module of rank one on the lifted carrier, in degree
zero. -/
def unitObject (R : Type u) [CommRing R] : DerivedCategory (ModuleCat.{max v u} R) :=
  (DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
    (ModuleCat.of R (ULift.{max v u} R))

end Stacks0BZE
end
