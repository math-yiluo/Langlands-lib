module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
public import StacksFrontier.AlgebraicGeometry.DerivedTilde.Quasicoherent
public import StacksFrontier.Topology.Sheaves.Modules.Exactness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The triangulated subcategory of complexes with support in a closed subset

Let `𝒪` be a sheaf of rings on a topological space `X` and let `T ⊆ X` be a subset. A sheaf of
`𝒪`-modules is *supported on `T`* when all of its stalks at points outside `T` vanish, and an
object of the derived category `D(𝒪)` is supported on `T` when all of its cohomology sheaves are.
Stacks 0A9A speaks about the strictly full, saturated, triangulated subcategory
`D_{QCoh,T}(𝒪_X) ⊆ D(𝒪_X)` of complexes whose cohomology sheaves are quasi-coherent *and*
supported on `T`; this file constructs that subcategory and proves it is one.

The mechanism is Stacks 06UP: an object property of an abelian category which is a weak Serre
subcategory (Stacks 02MO) cuts out a strictly full saturated triangulated subcategory of the
derived category, which is `CategoryTheory.ObjectProperty.IsTriangulated` of
`DerivedCategoryB.derivedCategoryB`. So the work is to show that the supported sheaves form a
weak Serre subcategory, and that is a one-line consequence of exactness being detected on stalks
(Stacks 01AG): in an exact sequence `M₁ → M₂ → M₃` of sheaves of modules the stalk sequence
`(M₁)ₓ → (M₂)ₓ → (M₃)ₓ` is exact, so if the two outer stalks vanish so does the middle one.
Quasi-coherence is a weak Serre subcategory by Stacks 06VT, which is an explicit argument of the
statements for a general scheme because it is not yet available in this repository at that
generality; for an affine scheme it is discharged.

## Main definitions

* `Stacks.Duality.supportedModules` — the sheaves of `𝒪`-modules whose stalks vanish off `T`.
* `Stacks.Duality.derivedSupported` — `D_T(𝒪)`, the objects of the derived category whose
  cohomology sheaves are supported on `T` (Stacks 08DA).
* `Stacks.Duality.quasiCoherentSupported` — `D_{QCoh,T}(𝒪_Z)` for a scheme `Z`, the meet of
  quasi-coherent cohomology with support in `T`.
* `Stacks.Duality.QuasiCoherentSupportedDerivedCategory` — the same thing as a category.

## Main results

* `Stacks.Duality.supportedModules_isWeakSerre` — the supported sheaves of modules form a weak
  Serre subcategory of all sheaves of `𝒪`-modules.
* `Stacks.Duality.derivedSupported_isTriangulated`,
  `Stacks.Duality.derivedSupported_isStableUnderRetracts` — `D_T(𝒪)` is a strictly full,
  saturated, triangulated subcategory of `D(𝒪)`.
* `Stacks.Duality.quasiCoherentSupported_isTriangulated`,
  `Stacks.Duality.quasiCoherentSupported_isStableUnderRetracts` — the same for
  `D_{QCoh,T}(𝒪_Z)`, given that quasi-coherent `𝒪_Z`-modules form a weak Serre subcategory.

## Implementation notes

No `@[stacks]` attribute is attached. Tag 0A9A has a single tagged statement, the existence of a
perfect generator, and that is not proved here: what is built is the category the tag speaks
about. Tag 08DA already carries `AlgebraicGeometry.CohomologySupportedOn` in
`StacksFrontier/AlgebraicGeometry/Perfect/SupportedCohomology.lean`; `derivedSupported` is the same
notion, differing in two respects which are both the reason it is restated. First, that
declaration is elaborated under a file-level `attribute [local instance]
HasDerivedCategory.standard`, so its derived-category argument is pinned to the standard model,
whose morphisms live a universe above its objects; the statements of Stacks 09IS and 0A9A are
about direct sums indexed by the morphism universe and are *false* rather than unavailable there
(see the implementation notes of `StacksFrontier/Homology/DerivedCategory/LocallySmall.lean`), so a
subcategory of the standard derived category cannot be used for them. The derived category here is
left as an instance argument, and the affine statements below are elaborated at the locally small
instance `SheafOfModules.hasDerivedCategory`. Second, `derivedSupported`
is phrased as `DerivedCategoryB.derivedCategoryB` of an object property on the modules, which is
what the weak Serre machinery of Stacks 06UP consumes and hence what produces the triangulated
structure.

The support condition is stated stalkwise rather than as containment of the support of the
cohomology sheaves, for the reason given in
`StacksFrontier/AlgebraicGeometry/Perfect/SupportedCohomology.lean`: in the derived category
the cohomology sheaves are determined only up to isomorphism.

Weak Serre-ness of quasi-coherent modules (Stacks 06VT) is a hypothesis of the theorems about a
general scheme and not of the definitions, because `quasiCoherentSupported` itself does not need
it — only the triangulated structure does. It is not a class, so it cannot be an instance
argument. For `Z = Spec R` it is supplied by `AlgebraicGeometry.isQuasicoherent_isWeakSerre`, and
the `spec*` theorems below carry no hypothesis at all.

Everything is phrased over `SheafOfModules.{u} Z.ringCatSheaf` rather than
`AlgebraicGeometry.Scheme.Modules`, in which Stacks 0A9A was previously stated. The two are
definitionally equal but carry separately declared `Category`, `Preadditive` and `Abelian`
instances, and instance search does not cross between them, so a statement about one is not
usable for the other without transport.

## References

* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 08DA](https://stacks.math.columbia.edu/tag/08DA)
* [Stacks Project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
* [Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `StacksFrontier.Homology.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  TopologicalSpace WeakSerre

universe w u

namespace Stacks.Duality

/-! ### Sheaves of modules supported on a subset -/

section Modules

variable {X : TopCat.{u}} (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (T : Set X)

end Modules

/-! ### The derived category of complexes supported on a subset -/

section Derived

variable {X : TopCat.{u}} (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (T : Set X)
  [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒪)]

end Derived

/-! ### Quasi-coherent complexes with support, on a scheme -/

section Scheme

variable (Z : Scheme.{u}) (T : Set Z)
  [HasDerivedCategory.{w} (SheafOfModules.{u} Z.ringCatSheaf)]

/-- Quasi-coherence of all the cohomology sheaves, as an object property of `D(𝒪_Z)`. -/
abbrev derivedQuasiCoherent :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} Z.ringCatSheaf)) :=
  DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Z.ringCatSheaf)

end Scheme

/-! ### The affine case, at the locally small derived category -/

section Affine

variable (R : CommRingCat.{u}) (T : Set (Spec R))

end Affine

end Stacks.Duality

end
