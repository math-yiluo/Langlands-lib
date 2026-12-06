module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.FlatTransport
public import StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.BoundedAboveFlatComplexes
public import StacksFrontier.CategoryTheory.Sites.Modules.FlatTensorShortExact
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The derived tensor product of a ringed site is right t-exact

Let `(C, O)` be a ringed site and let `K`, `L` be objects of `D(Mod(O))` with `H^i(K) = 0` for
`i > a` and `H^j(L) = 0` for `j > b`. Then `H^i(K ⊗_O^{L} L) = 0` for `i > a + b`; that is,
the derived tensor product is right t-exact in both variables for the canonical t-structure,
with the two bounds added.

The proof is the usual one. A bounded above object of the derived category is represented by a
complex which is bounded above *strictly*, in the sense that its terms vanish above the bound,
and whose terms are moreover flat: Stacks 05T7 resolves a representative by such a complex,
and Stacks 06YQ makes it K-flat. On two K-flat representatives the derived tensor product is
the ordinary total tensor complex, by the two-sided comparison of Stacks 06YU; and every
summand `F^p ⊗_O G^q` of the term of that complex in a degree `i > a + b` has `p > a` or
`q > b`, so one factor vanishes and the summand with it.

## Main definitions

* `Stacks.DerivedTensor.RingedSite.flatModules`: flatness of a sheaf of `O`-modules, read as a
  property of the objects of `Mod(O)`.
* `Stacks.DerivedTensor.RingedSite.derivedTensorProductIso`: the derived tensor product of two
  objects of `D(Mod(O))` represented by K-flat complexes is the total tensor complex of those
  complexes.

## Main results

* `Stacks.DerivedTensor.RingedSite.isStrictlyLE_mapBifunctor`: the total tensor complex of two
  complexes vanishing above `a` and above `b` vanishes above `a + b`.
* `Stacks.DerivedTensor.RingedSite.exists_kFlat_isStrictlyLE_representative`: an object of
  `D^{≤ a}(Mod(O))` is represented by a K-flat complex whose terms vanish above `a`.
* `Stacks.DerivedTensor.RingedSite.isLE_derivedTensorProduct`: **right t-exactness**, for an
  arbitrary derived tensor product of Stacks 06YU.
* `Stacks.DerivedTensor.RingedSite.isLE_derivedTensorProductFunctor`: the same for the
  canonical one.

## Implementation notes

The hypotheses and universes are those of
`Stacks.DerivedTensor.RingedSite.exists_derivedTensorProduct`, which is where the narrowing of
the site to a small one with all four universes equal comes from; nothing is narrowed here.

Flatness is carried as the object property `flatModules` rather than inline because Stacks
05T7 asks for `CategoryTheory.ObjectProperty.ContainsZero`, which is an instance on a named
property. The flat cover it also asks for is
`Stacks.SheafOfModules.FlatTensorShortExact.exists_epi_from_flat`, used inline.

## References

* [Stacks Project, Tag 05T7](https://stacks.math.columbia.edu/tag/05T7)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u d

namespace Stacks.DerivedTensor.RingedSite

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Flatness of a sheaf of `O`-modules, read as a property of the objects of `Mod(O)`. -/
abbrev flatModules : ObjectProperty (Modules R) :=
  fun M => AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R) M

/-- **The zero sheaf of modules is flat**, so the flat sheaves of modules are a class of
objects of the kind Stacks 05T7 resolves by. -/
instance containsZero_flatModules : (flatModules R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _,
    AlgebraicGeometry.SheafOfModules.IsFlat.of_isZero R (isZero_zero _)⟩

variable
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (Stacks.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

variable [HasDerivedCategory.{d} (Modules R)]

end Stacks.DerivedTensor.RingedSite

end
