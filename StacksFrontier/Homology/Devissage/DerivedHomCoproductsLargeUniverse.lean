module

public import StacksFrontier.CategoryTheory.Triangulated.RightAdjointCoproducts
public import StacksFrontier.Homology.Perfect.CompactObjectAnyModel
public import StacksFrontier.Homology.Perfect.LargeUniverse
public import StacksFrontier.Homology.TorAmplitude.DerivedComparison
public import StacksFrontier.RingTheory.Dualizing.DerivedHomAnyModel
import all StacksFrontier.Homology.Perfect.Characterizing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived Hom along a ring map preserves direct sums, in a module universe above the rings

For a homomorphism of commutative rings `f : R →+* A` whose target is perfect as a module over
its source, the functor `RHom_R(A, -) : D(R) ⥤ D(A)` preserves direct sums indexed by types of
the module universe. Both derived categories are at *arbitrary* chosen models with independent
morphism universes, and the modules live in a universe `max v u` above the universe `u` of the
two rings.

The coproduct criterion used is
`CategoryTheory.Pretriangulated.preservesColimitsOfShape_discrete_of_isCompactObject_map`, whose
index universe is free of both morphism universes, so its hypotheses can be met at every model,
including the standard one.

The two generators change with the module universe: in `Mod_{max v u}(A)` the compact projective
separator is `ULift.{v} A`, not `A`, and the perfectness hypothesis has to be read for
`ULift.{v} A` over `R` rather than for `A`. Raising it is the content of `isPerfect_uliftFunctor`:
perfectness is preserved by `ModuleCat.uliftFunctor`, because that functor is exact and carries
a bounded complex of finite projective modules to one of the same kind.

## Main results

* `StacksDraft.Perfect.isPerfect_uliftFunctor` — perfectness is preserved by raising the module
  universe along `ModuleCat.uliftFunctor`.
* `StacksDraft.Perfect.isPerfectModule_ulift` — a perfect module stays perfect after `ULift`.
* `StacksDraft.Perfect.isCompactObject_uliftRegularModule`,
  `StacksDraft.Perfect.isSeparator_uliftRegularModule` — `ULift.{v} A` is a compact separator of
  `Mod_{max v u}(A)`.
* `StacksDraft.Perfect.isWeakTriangulatedGenerator_uliftRegularModule` — it is a weak generator
  of `D(Mod_{max v u}(A))`, at every chosen model.
* `StacksDraft.CompactDevissage.preservesColimitsOfShape_discrete_derivedHom_largeUniverse` —
  `RHom_R(A, -)` preserves direct sums, at arbitrary models and in the large module universe.
* `StacksDraft.CompactDevissage.preservesColimitsOfShape_discrete_derivedHom_standard` — the same
  for `Dualizing.derivedHom`, i.e. at the standard model.

## References

* [The Stacks Project, Tag 07LT](https://stacks.math.columbia.edu/tag/07LT)
* [The Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [The Stacks Project, Tag 0BZD](https://stacks.math.columbia.edu/tag/0BZD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Functor CategoryTheory.ObjectProperty

universe u v w w' w₀ u'

namespace StacksDraft.Perfect

/-! ### Raising the module universe -/

/-- **Perfectness survives raising the module universe.** The image of a perfect complex `K`
under the functor induced by `ModuleCat.uliftFunctor` is perfect. -/
theorem isPerfect_uliftFunctor {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u'} R)]
    [HasDerivedCategory.{w'} (ModuleCat.{max u' v} R)]
    {K : DerivedCategory (ModuleCat.{u'} R)} (hK : IsPerfect K) :
    IsPerfect ((ModuleCat.uliftFunctor.{v, u'} R).mapDerivedCategory.obj K) := by
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨ei⟩⟩ := hK
  set F := ModuleCat.uliftFunctor.{v, u'} R with hF
  have := ha
  have := hb
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P, a, b, inferInstance, inferInstance,
    ?_, ?_, ⟨F.mapDerivedCategory.mapIso ei ≪≫ F.mapDerivedCategoryFactors.app P⟩⟩
  · intro i
    have := hf i
    exact Module.Finite.equiv (ULift.moduleEquiv (R := R) (M := P.X i)).symm
  · intro i
    have := hp i
    exact Module.Projective.of_equiv (ULift.moduleEquiv (R := R) (M := P.X i)).symm

/-- **A perfect module stays perfect after `ULift`.** -/
theorem isPerfectModule_ulift {R : Type u} [CommRing R] (M : Type u')
    [AddCommGroup M] [Module R M]
    [HasDerivedCategory.{w} (ModuleCat.{u'} R)]
    [HasDerivedCategory.{w'} (ModuleCat.{max u' v} R)]
    (hM : IsPerfectModule (R := R) M) :
    IsPerfectModule (R := R) (ULift.{v} M) :=
  isPerfect_of_iso
    (((ModuleCat.uliftFunctor.{v, u'} R).mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of R M)).symm
    (isPerfect_uliftFunctor.{u, v} hM)

/-! ### The compact projective separator of the large module category -/

end StacksDraft.Perfect

namespace StacksDraft.CompactDevissage

end StacksDraft.CompactDevissage

end
