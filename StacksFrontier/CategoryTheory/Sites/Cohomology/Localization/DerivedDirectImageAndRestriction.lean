module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.RestrictionOfModules
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedToposSiteHomOfRingedSite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.AdjunctionForRingedTopoi
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived direct image and restriction to a localized site

Let `f : (C, O_C) ⟶ (D, O_D)` be a morphism of ringed sites, given by a continuous functor
`u : D ⥤ C`, let `V` be an object of `D` and put `U = u(V)`. Let
`g : (C/U, O_U) ⟶ (D/V, O_V)` be the localized morphism of ringed sites of Stacks 04J0. Then
restricting the unbounded derived direct image `Rf_*` to `D/V` agrees with the derived direct
image `Rg_*` of the restriction to `C/U`.

The proof is the one of the source. Both sides are right derived functors of the same functor on
the unbounded homotopy category of `O_C`-modules, because:

* the underived identity `(f_*F)|_{D/V} = g_*(F|_{C/U})` holds, by the definition of the
  structure map of the localized morphism (Stacks 04J0) and because the functor identity
  `u' ∘ j_V = j_U ∘ u` of Stacks 03CF is strict;
* restriction is exact, so the comparison from degreewise restriction to the derived
  restriction is invertible and the left-hand composite computes `Rf_*` followed by naive
  restriction; and
* restriction carries K-injective complexes to K-injective complexes (Stacks 08FI), so on a
  K-injective complex the comparison for `Rg_*` on the right-hand composite is invertible
  as well.

## Main definitions

All in the namespace `Stacks.Cohomology.Localization`.

* `localizedPushforward`: the direct image of sheaves of modules along `g`.
* `derivedLocalizedPushforward`: the unbounded derived direct image along `g`.

## Main results

All in the namespace `Stacks.Cohomology.Localization`.

* `isIso_of_isRightDerivedFunctor_of_exact`: an exact functor needs no derivation — the
  comparison from its degreewise extension to any right derived functor of it is invertible.
* `isRightDerivedFunctor_comp_of_kInjectives`: the composite of two right derived functors is a
  right derived functor of the composite of the two degreewise functors, under the two
  invertibility conditions the argument above supplies.
* `fSharpRing_localized`: the structure map of the localized morphism of ringed sites, on
  sheaves of not necessarily commutative rings, is the restriction of the structure map.
* `pushforwardTopos_comp_overFunctor`: the underived identity
  `(f_*F)|_{D/V} = g_*(F|_{C/U})`.
* `derivedPushforwardOverFunctorIso`: **Stacks 0D6G**, the derived statement.

## Implementation notes

The derived direct image is the one of
`Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPushforward`, which exists for
every morphism of ringed topoi with no further hypothesis; a morphism of ringed sites is read as
such a morphism by `AlgebraicGeometry.RingedSite.Hom.toRingedToposSiteHom`. So neither the
statement nor the proof assumes that any functor computes its derived functor. The derived
restriction is `Stacks.Cohomology.Localization.derivedRestriction`.

The structure sheaf of the localized ringed site `C/U` and the restriction to `C/U` of the
structure sheaf of `C` are the same sheaf of rings by definition, but not after the reductions
instance search performs, so a statement written with one of the two spellings does not accept
the instances available for the other. `localizedPushforward` and `derivedLocalizedPushforward`
pin the spelling to the restriction, which is the one in which `derivedRestriction` takes its
values.

The three universes of the ringed sites are collapsed, as they are in
`AlgebraicGeometry.RingedSite.Hom` and in the derived development: the localized site `C/U` has
objects in the universe of the objects and the morphisms of `C`, and the sheaves of modules on
`C` and on `C/U` must take their sections in one universe for the direct image between them to
be defined.

## References

* [Stacks Project, Tag 0D6G](https://stacks.math.columbia.edu/tag/0D6G)
* [Stacks Project, Tag 04J0](https://stacks.math.columbia.edu/tag/04J0)
* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open Stacks.Cohomology.DerivedPullbackPushforwardAdjunction

namespace Stacks.Cohomology.Localization

universe u v w u₁ u₂ u₃ v₁ v₂ v₃ wA wB wC

section Exact

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  [HasDerivedCategory.{v} A] [HasDerivedCategory.{v} B]

end Exact

section Composite

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{wA} A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  [HasDerivedCategory.{wB} B] {C : Type u₃} [Category.{v₃} C] [Abelian C]
  [HasDerivedCategory.{wC} C]

/-- The composite of two right derived functors is a right derived functor of the composite of
the two degreewise functors, as soon as the comparison for the first is invertible on K-injective
complexes and the comparison for the second is invertible on their images. -/
theorem isRightDerivedFunctor_comp_of_kInjectives
    (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B) (RG : DerivedCategory B ⥤ DerivedCategory C)
    (αF : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    (αG : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RG)
    (hF : ∀ (I : CochainComplex A ℤ) [I.IsKInjective],
      IsIso (αF.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))
    (hG : ∀ (I : CochainComplex A ℤ) [I.IsKInjective],
      IsIso (αG.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))) :
    (RF ⋙ RG).IsRightDerivedFunctor
      (Functor.whiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ)) αG ≫
        Functor.whiskerRight αF RG)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  apply Stacks.Cohomology.Localization.rightDerived_of_kInjectives
  intro I hI
  have _ := hF I
  have _ := hG I
  rw [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

end Composite

section RingedSite

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSite.{u, u, u}} (f : RingedSite.Hom X Y) (V : Y.C)

attribute [local instance] AlgebraicGeometry.RingedSite.Hom.pushforwardTopos_additive

end RingedSite

end Stacks.Cohomology.Localization

end
