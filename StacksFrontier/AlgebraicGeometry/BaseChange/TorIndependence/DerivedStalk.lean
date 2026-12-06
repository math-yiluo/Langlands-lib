module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import StacksFrontier.CategoryTheory.Localization.LeftDerivedByResolutions
public import StacksFrontier.Homology.KFlat.ScalarBaseChange
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Unconditional
public import StacksFrontier.Topology.Sheaves.Cohomology.KFlat.OnARingedSpace
public import StacksFrontier.Topology.Sheaves.Cohomology.KFlat.StalkCriterion
public import StacksFrontier.Topology.Sheaves.Functors.Module.SemilinearStalk
public import StacksFrontier.Topology.Sheaves.Modules.StalkAcyclic
public import StacksFrontier.Topology.Sheaves.Modules.StalkExactness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Stalks of the derived pullback of sheaves of modules on a scheme

Let `f : X ⟶ Y` be a morphism of schemes and `x : X`. The stalk functor
`Stacks.ModuleSkyscraper.modulesStalkFunctor X x : X.Modules ⥤ ModuleCat 𝒪_{X,x}` is exact, so
it induces a functor `derivedStalkFunctor x` on unbounded derived categories, and the stalk
formula for the underived pullback (Stacks 0098) lifts to a comparison

`L f^* ⋙ (−)_x  ≅  (−)_{f x} ⋙ (𝒪_{X,x} ⊗ᴸ_{𝒪_{Y,f x}} −)`

between the derived pullback followed by the stalk at `x` and the stalk at `f x` followed by
derived extension of scalars along `f^♯_x`. The comparison is determined by its compatibility
with the two derived-functor counits.

## Main definitions

* `AlgebraicGeometry.derivedStalkFunctor`: the stalk functor on unbounded derived categories of
  sheaves of modules on a scheme.
* `AlgebraicGeometry.pullbackComparisonOnComplex`: the canonical map from the derived pullback
  of a complex to the degreewise pullback of that complex.
* `AlgebraicGeometry.derivedPullbackStalkIso`: the derived stalk comparison.

## Main results

* `AlgebraicGeometry.kFlat_modulesStalkFunctor`: the degreewise stalk of a K-flat complex of
  `𝒪_X`-modules is K-flat over the local ring at the point.
* `AlgebraicGeometry.exists_unique_derivedPullbackStalkIso`: the derived stalk comparison exists
  and is the unique natural isomorphism compatible with the two derived-functor counits.
* `AlgebraicGeometry.derivedPullbackStalkIso_comp_comparison`: that compatibility, as an
  equation.

## Implementation notes

Two spellings of the stalk of a sheaf of modules occur, and they are kept apart deliberately.
`AlgebraicGeometry.SheafOfModules.stalkFunctor` takes modules over the `RingCat`-valued stalk of
the ring sheaf, which is the ring the K-flatness criterion of Stacks 06YB is stated over;
`Stacks.ModuleSkyscraper.modulesStalkFunctor` takes modules over the `CommRingCat`-valued stalk
`𝒪_{X,x}`, which is the ring `AlgebraicGeometry.Scheme.Hom.stalkMap` and
`ModuleCat.extendScalars` are stated over. `restrictScalarsStalkIso` is the comparison between
them, and `stalkComplexIso` its degreewise form; everything downstream of
`kFlat_modulesStalkFunctor` uses the second spelling only.

The model of the derived category is free: the statements below take
`[HasDerivedCategory.{w} ·]` for each of the four categories involved as a binder rather than
fixing `HasDerivedCategory.standard`. A statement proved for one model says nothing about
another, the two derived categories being merely equivalent and not equal, and both the locally
small model with morphisms in `Type u` and the standard model with morphisms in `Type (u + 1)`
are wanted here. `hasDerivedCategory_ringedSpaceModules` carries such a binder between the two
spellings `X.Modules` and `SheafOfModules (structureSheafRing X.toSheafedSpace)` of one and the
same category, the second being the one the derived pullback of a morphism of ringed spaces is
stated in.

The uniqueness statement is obtained by running the universal property of a left derived functor
twice: the K-flat complexes resolve every complex of `𝒪_Y`-modules (Stacks 06YF), both sides of
the comparison are isomorphic to degreewise pullback on them, and a natural transformation
between left derived functors is determined by its restriction to the resolving class.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u w

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (x : X)

/-! ### The two spellings of the stalk ring -/

/-! ### Exactness of the stalk functor -/

/-- The stalk functor `Stacks.ModuleSkyscraper.modulesStalkFunctor X x` preserves finite
limits. -/
instance modulesStalkFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (Stacks.ModuleSkyscraper.modulesStalkFunctor X x) := by
  have h : PreservesFiniteLimits (Stacks.ModuleSkyscraper.modulesStalkFunctor X x ⋙
      forget₂ (ModuleCat.{u} (ToType (X.presheaf.stalk x))) AddCommGrpCat.{u}) := by
    change PreservesFiniteLimits (Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
    exact comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_reflects_of_preserves
    (Stacks.ModuleSkyscraper.modulesStalkFunctor X x)
    (forget₂ (ModuleCat.{u} (ToType (X.presheaf.stalk x))) AddCommGrpCat.{u})

/-- The stalk functor `Stacks.ModuleSkyscraper.modulesStalkFunctor X x` is additive. -/
instance modulesStalkFunctor_additive :
    (Stacks.ModuleSkyscraper.modulesStalkFunctor X x).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (Stacks.ModuleSkyscraper.modulesStalkFunctor X x)
  Functor.additive_of_preservesBinaryBiproducts _

/-! ### K-flatness of the stalk complex -/

/-! ### The derived stalk functor -/

end AlgebraicGeometry

end
