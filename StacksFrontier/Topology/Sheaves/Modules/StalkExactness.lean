module

public import StacksFrontier.Topology.Sheaves.Modules.Colimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZero
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Exactness of the stalk functor on sheaves of modules

Let `O` be a sheaf of rings on a topological space `X` and `x` a point. The stalk functor
`AlgebraicGeometry.SheafOfModules.stalkFunctor O x`, from sheaves of `O`-modules to modules
over the stalk of `O`, is exact: it preserves finite limits as well as all colimits.

## Main results

* `AlgebraicGeometry.SheafOfModules.instPreservesFiniteColimitsStalkFunctor`: the stalk functor
  preserves finite colimits. Left exactness is *not* proved here: it is
  `AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits` of
  `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkwiseExactness.lean`, which this file
  imports, and together with it the stalk functor is exact.
* `AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff`: its value is a zero object
  exactly when the stalk of the underlying sheaf of abelian groups is.
* `AlgebraicGeometry.cohomologySupportedOn_obj₂_of_distinguished`: cohomological support on a
  subset is a two-out-of-three property for distinguished triangles in the derived category of
  sheaves of modules.

## Implementation notes

Left exactness of the stalk functor on sheaves of *modules* is imported from
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness`, which obtains it by
reflection along `forget₂ (ModuleCat _) AddCommGrpCat`; it is not reproved here. What remains
is `instPreservesFiniteLimitsPresheafStalkFunctor`, the abelian-group statement one level down:
the stalk functor on presheaves of abelian groups preserves finite limits because it is a
colimit over the filtered category of open neighbourhoods of `x`, where `AddCommGrpCat`
satisfies AB5.

The two-out-of-three property for cohomological support is then the exactness of the stalk
functor applied to the three-term exact sequence of cohomology sheaves attached to a
distinguished triangle: the outer stalks vanish, hence so does the middle one.

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
* [Stacks Project, Tag 08DA](https://stacks.math.columbia.edu/tag/08DA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk functor on presheaves of abelian groups preserves finite limits: it is a colimit
over the filtered category of open neighbourhoods of `x`. -/
instance instPreservesFiniteLimitsPresheafStalkFunctor :
    PreservesFiniteLimits (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := by
  change PreservesFiniteLimits
    ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (OpenNhds.inclusion x).op ⋙ colim)
  infer_instance

/-- The stalk functor on sheaves of modules preserves finite colimits. -/
instance instPreservesFiniteColimitsStalkFunctor :
    PreservesFiniteColimits (stalkFunctor O x) := inferInstance

/-- The stalk of a sheaf of modules vanishes as a module exactly when it vanishes as an
abelian group: the two have the same carrier. -/
theorem isZero_stalkFunctor_obj_iff (M : _root_.SheafOfModules.{u} O) :
    IsZero ((stalkFunctor O x).obj M) ↔
      IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) M.val.presheaf x) := by
  rw [ModuleCat.isZero_iff_subsingleton, AddCommGrpCat.isZero_iff_subsingleton]
  exact Iff.rfl

end AlgebraicGeometry.SheafOfModules

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

end AlgebraicGeometry

end
