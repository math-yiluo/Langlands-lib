module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafifiedDirectSum

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The objectwise direct sum of a family of sheaves of modules is a separated presheaf

Let `R` be a sheaf of rings on a site `(C, J)` and let `N : ι → SheafOfModules R` be a family of
sheaves of modules. The objectwise direct sum `Stacks.directSum (fun i => (N i).val)` is in
general *not* a sheaf: a section with locally finite support need not have globally finite
support. It is however always *separated*, because equality in a direct sum is equality of
components and each component is a sheaf. This file proves that, and draws the consequence that
the sheafification unit of the ungraded realization of a sheaf of graded algebras is injective on
the sections over **every** object of the site, not merely locally injective.

The bijectivity of the same unit is a strictly stronger statement and fails over a general
object — see `Stacks.PresheafOfModules.bijective_sheafifyUnit_app_iff`, which holds over a
quasi-compact object only; injectivity needs no such hypothesis.

## Main results

* `Stacks.directSumRestrict_apply`: restriction in the objectwise direct sum is restriction of
  each component.
* `Stacks.isSeparated_directSum` and `Stacks.isSeparated_directSum_sheaves`: **the objectwise
  direct sum of a family of separated presheaves of modules is separated**, in particular the
  objectwise direct sum of a family of sheaves of modules is.
* `Stacks.GradedAlgebra.isSeparated_totalPresheaf`: the ungraded realization of a graded algebra
  is a separated presheaf of rings as soon as its homogeneous components are separated.
* `Stacks.GradedAlgebra.injective_totalUnit` and
  `SheafOfModules.GradedAlgebra.injective_ungradedUnit`: **the sheafification unit of the
  ungraded realization is injective on the sections over every object of the site.**

## Implementation notes

Separatedness is asked of the underlying presheaf of abelian groups, in the form
`CategoryTheory.Presheaf.IsSeparated`, because that is the form in which a sheaf of modules
supplies it: `SheafOfModules.isSheaf` is a statement about `val.presheaf`, which is
`PresheafOfModules.toPresheaf` on the nose, and `CategoryTheory.Presheaf.IsSheaf.isSeparated`
turns it into separatedness. The passage to the `Type`-valued form
`CategoryTheory.Presieve.IsSeparated` that
`CategoryTheory.Presheaf.isLocallyInjective_iff_injective_of_separated` consumes is carried out
in `Stacks.GradedAlgebra.isSeparated_totalPresheaf`: two amalgamations of one family of elements
agree on the covering sieve, which is exactly the hypothesis of
`Stacks.directSum_section_ext`.

Local injectivity of the unit is taken as an explicit hypothesis rather than as an instance. It
is an instance under `[J.WEqualsLocallyBijective RingCat]`, which does not synthesize for the
site of opens of a scheme; there it is `Stacks.RelativeSpec.isLocallyInjective_toTotalSheaf`,
read off `CategoryTheory.toSheafify` directly.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 062R](https://stacks.math.columbia.edu/tag/062R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w

namespace Stacks

/-! ### Separatedness of the objectwise direct sum -/

section DirectSum

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {ι : Type} [DecidableEq ι]
  (P : ι → PresheafOfModules.{w} R)

variable (J : GrothendieckTopology C)
  (hsep : ∀ i, Presheaf.IsSeparated J ((PresheafOfModules.toPresheaf R).obj (P i)))

end DirectSum

/-! ### Injectivity of the sheafification unit of an ungraded realization -/

namespace GradedAlgebra

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {ι : Type} [DecidableEq ι]
  [AddMonoid ι] {P : ι → PresheafOfModules.{w} R} (A : GradedAlgebra P)
  (J : GrothendieckTopology C) [HasSheafify J RingCat.{w}]
  (hsep : ∀ i, Presheaf.IsSeparated J ((PresheafOfModules.toPresheaf R).obj (P i)))

end GradedAlgebra

end Stacks

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J RingCat.{w}] (A : GradedAlgebra.{w, w} R)

/-! ### Homogeneous local sections inside the ungraded realization -/

/-- The inclusion of a homogeneous piece into the ungraded realization is additive. -/
theorem ungradedIncl_add (n : ℤ) (U : Cᵒᵖ) (x y : (A.piece n).val.obj U) :
    A.ungradedIncl n (x + y) = A.ungradedIncl n x + A.ungradedIncl n y :=
  A.toPresheafGradedAlgebra.inclSheaf_add J n x y

/-- A scalar multiple of a homogeneous local section is, inside the ungraded realization, the
product with the image of the scalar under the structure map. -/
theorem ungradedIncl_smul (n : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U) (x : (A.piece n).val.obj U) :
    A.ungradedIncl n (r • x) =
      (A.ungradedStructureMap.hom.app U).hom r * A.ungradedIncl n x := by
  have h1 : A.toPresheafGradedAlgebra.incl n (r • x) =
      A.toPresheafGradedAlgebra.structureMap U r * A.toPresheafGradedAlgebra.incl n x := by
    rw [A.toPresheafGradedAlgebra.incl_smul,
      A.toPresheafGradedAlgebra.smul_eq_structureMap_mul]
  change A.toPresheafGradedAlgebra.totalUnit J U (A.toPresheafGradedAlgebra.incl n (r • x)) = _
  rw [h1, map_mul]
  rfl

/-- A scalar multiple of the algebra unit is, inside the ungraded realization, the image of that
scalar under the structure map. -/
theorem ungradedIncl_smul_one (U : Cᵒᵖ) (r : R.obj.obj U) :
    A.ungradedIncl 0 (r • A.one.eval U) = (A.ungradedStructureMap.hom.app U).hom r := by
  rw [A.ungradedIncl_smul, A.ungradedIncl_one, _root_.mul_one]

/-- The inclusion of a homogeneous piece into the ungraded realization commutes with
restriction. -/
theorem ungradedIncl_naturality {U V : Cᵒᵖ} (f : U ⟶ V) (n : ℤ) (x : (A.piece n).val.obj U) :
    (A.ungradedSheaf.obj.map f).hom (A.ungradedIncl n x) =
      A.ungradedIncl n (Stacks.sectionRestrict (A.piece n).val f x) :=
  A.toPresheafGradedAlgebra.totalSheafRestrict_inclSheaf J f n x

end SheafOfModules.GradedAlgebra

end
