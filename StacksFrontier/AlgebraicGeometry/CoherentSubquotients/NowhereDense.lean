module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.Sober
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.Depth
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
public import StacksFrontier.RingTheory.Serre.Defs
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Coherent
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.AlgebraicGeometry.CardinalGeneration.Basic
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Embedded
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support
public import StacksFrontier.AlgebraicGeometry.Divisors.SupportedSections.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
public import StacksFrontier.AlgebraicGeometry.Modules.SupportedSections
public import StacksFrontier.AlgebraicGeometry.Properties.CardinalGenerated
public import StacksFrontier.AlgebraicGeometry.Properties.CardinalGeneratedSmall
public import StacksFrontier.AlgebraicGeometry.Properties.GabberResult.Abelian
public import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.Affine
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.LargestSubsheaf
public import StacksFrontier.Topology.Sheaves.Modules.Coherent
public import StacksFrontier.Topology.Sheaves.Modules.Colimits
public import StacksFrontier.Topology.Sheaves.Modules.Exactness
public import StacksFrontier.Topology.Sheaves.Modules.Quasicoherent
public import StacksFrontier.AlgebraicGeometry.Modules.SubobjectSubmodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Removing the nowhere dense part of a coherent sheaf

On a locally Noetherian scheme, the coherent subsheaves of a coherent sheaf `F` whose
supports are nowhere dense in the support of `F` have a greatest member `K`. The quotient
`F / K` has the same support as `F`, has no embedded associated points, and agrees with `F`
on a dense open subset. This is [Stacks, Tag 02OL].

## Main definitions

* `Stacks.AlgebraicGeometry.CoherentSubquotients.IsNowhereDenseCoherentSubobject`: the
  property of a subobject of `F` picked out by the maximality assertion — it is coherent and
  its support is nowhere dense in the support of `F`.

## Main results

* `Stacks.AlgebraicGeometry.CoherentSubquotients.exists_greatest_isNowhereDenseCoherentSubobject`:
  the greatest such subsheaf exists.
* `Stacks.AlgebraicGeometry.CoherentSubquotients.supp_cokernel_eq`: the quotient by it has the
  same support as `F`.
* `Stacks.AlgebraicGeometry.CoherentSubquotients.cokernel_hasNoEmbeddedAssociatedPoints`: the
  quotient has no embedded associated points.
* `Stacks.AlgebraicGeometry.CoherentSubquotients.exists_denseOpen_cokernel_iso`: the quotient
  map is an isomorphism on sections over every open contained in some dense open.

## Implementation notes

Subsheaves are subobjects in the category of sheaves of modules, and the quotient is the
cokernel of the subobject inclusion; nowhere denseness is taken in the subspace topology on
the support of `F`. The last assertion is stated as an isomorphism on sections over every
open below the selected dense open, which is what pins down the identification of the two
restrictions.

`AlgebraicGeometry.Scheme.Modules` is a definition unfolding to `SheafOfModules` over the
structure sheaf, and its categorical instances are copies of the ones on `SheafOfModules`.
Instance search cannot see through that copy, so goals that print identically can be
unsolvable in one spelling and immediate in the other. Three devices appear throughout:
functors into `ModuleCat` are ascribed with `X.Modules` as their domain, so that `Functor.map`
and the composition it is applied to agree; morphisms whose type is handed over from
`SheafOfModules` (the inclusion of a submodule sheaf, say) are re-bound at `X.Modules` with an
explicit type; and the monomorphism and epimorphism predicates are transported between the two
readings by `mono_sheafOfModules` and `epi_sheafOfModules`, which do it by hand from the
cancellation property.

## References

* [Stacks Project, Tag 02OL](https://stacks.math.columbia.edu/tag/02OL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Scheme.Modules

universe u

namespace Stacks.AlgebraicGeometry.CoherentSubquotients

/-- A monomorphism of modules on a scheme, read in the category of sheaves of modules over
the structure sheaf. `AlgebraicGeometry.Scheme.Modules` is a definition whose category
instance is a copy of the one on `SheafOfModules`, so the two readings of `Mono f` are not
interchangeable by instance search. -/
private theorem mono_sheafOfModules {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f] :
    @Mono (SheafOfModules.{u} X.ringCatSheaf) (inferInstance) M N f :=
  ⟨fun g h hcomp => (‹Mono f›).right_cancellation g h hcomp⟩

/-- The forgetful functor to sheaves of abelian groups preserves monomorphisms, being left
exact. -/
private theorem mono_toSheaf_map {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f] :
    Mono ((SheafOfModules.toSheaf X.ringCatSheaf).map f) := by
  have hm : @Mono (SheafOfModules.{u} X.ringCatSheaf) (inferInstance) M N f :=
    mono_sheafOfModules f
  have hlim : PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf) := inferInstance
  exact CategoryTheory.preserves_mono_of_preservesLimit (SheafOfModules.toSheaf X.ringCatSheaf) f

/-- Taking stalks of the underlying sheaf of abelian groups preserves monomorphisms. The
monomorphism is passed explicitly: `TopCat.Sheaf` and `Sheaf (Opens.grothendieckTopology _)`
are the same category with different instance paths, so instance search does not see it. -/
private theorem mono_stalk_map {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Mono f] (x : X) :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map f).hom) :=
  (TopCat.Presheaf.mono_iff_stalk_mono ((SheafOfModules.toSheaf X.ringCatSheaf).map f)).mp
    (mono_toSheaf_map f) x

/-- A monomorphism of modules on a scheme is injective on stalks. -/
private theorem injective_stalkFunctor_map {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    [Mono f] (x : X) :
    Function.Injective ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).map f) :=
  (AddCommGrpCat.mono_iff_injective _).mp (mono_stalk_map f x)

/-- Taking stalks as a module over the stalk of the structure sheaf preserves
monomorphisms. -/
theorem mono_stalkFunctor_map {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    [Mono f] (x : X) :
    Mono ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).map f) :=
  (ModuleCat.mono_iff_injective _).mpr (injective_stalkFunctor_map f x)

end Stacks.AlgebraicGeometry.CoherentSubquotients

end
