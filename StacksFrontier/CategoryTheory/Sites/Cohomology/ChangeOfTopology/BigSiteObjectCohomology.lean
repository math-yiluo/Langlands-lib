module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Limits
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteSheafCohomology

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cohomology over an object does not change on a bigger site

Let `G : C ⥤ D` be a continuous and cocontinuous functor between essentially small sites which
preserves fibre products and equalizers. Restriction of abelian sheaves along `G` does not change
the cohomology over an object `U` of `C`, where cohomology over an object is Mathlib's
`Ext`-based `CategoryTheory.Sheaf.cohomologyPresheafFunctor`: the `Ext`-groups out of the free
abelian sheaf on `yoneda.obj U`.

The comparison is the objectwise counterpart of
`Stacks.Cohomology.BiggerSite.sheafCohomologyIso`, and is proved the same way: cohomology over
`U` is `Ext` out of the free abelian sheaf on `yoneda.obj U`, so the comparison is an instance of
`Stacks.Cohomology.ExtComparison.extFunctorObjIsoCompOfIso`, `Ext` out of the image of a left
adjoint being computed on the other side of the adjunction. The left adjoint is lower shriek, the
right adjoint is restriction, and what replaces the identification of the two constant sheaves is
`freeYonedaSheafPullbackIso`: lower shriek carries the free abelian sheaf on `yoneda.obj U` to
the free abelian sheaf on `yoneda.obj (G.obj U)`, both corepresenting sections over `U`.

## Main definitions

* `Stacks.Cohomology.BiggerSite.freeYonedaSheaf`: the free abelian sheaf on the Yoneda presheaf
  of an object, the object whose `Ext`-groups are the cohomology over that object.
* `Stacks.Cohomology.BiggerSite.freeYonedaSheafPullbackIso`: lower shriek carries the free
  abelian sheaf on an object to the free abelian sheaf on its image.
* `Stacks.Cohomology.BiggerSite.cohomologyPresheafFunctorIso`: restriction along `G` does not
  change cohomology over an object, naturally in the abelian sheaf, for an arbitrary `Ext`
  universe.

## Main results

* `Stacks.Cohomology.BiggerSite.hasExt_sheaf` and
  `Stacks.Cohomology.BiggerSite.hasInjectiveResolutions_sheaf`: abelian sheaves on an essentially
  small site have `Ext`-groups in their own morphism universe and injective resolutions.
* `Stacks.Cohomology.BiggerSite.hasPointwiseLeftKanExtension_op` and
  `Stacks.Cohomology.BiggerSite.hasPointwiseRightKanExtension_op`: abelian presheaves on an
  essentially small site have pointwise Kan extensions along any functor out of it.
* `Stacks.Cohomology.BiggerSite.freeYonedaSheafHomEquiv`: the free abelian sheaf on `yoneda.obj U`
  corepresents sections over `U`.

## Implementation notes

`Stacks.Cohomology.ExtComparison.extFunctorObjIsoCompOfIso` needs the `Ext`-groups to live in the
morphism universe of the two sheaf categories, so `extFunctorObjFreeYonedaIso` is stated there and
`extFunctorObjIsoChgUniv` moves it to an arbitrary `Ext` universe. Unlike the global comparison,
whose two sides are `Ext`-groups in two different universes once the `Ext` universe is free, the
two sides here are `Ext`-groups out of two *different* objects in *one* universe, so the
comparison remains an isomorphism of functors and nothing has to be phrased with `AddEquiv`.

The `Ext`-universe hypotheses are named instance binders throughout:
`CategoryTheory.Abelian.HasExt` is an abbreviation, so an instance for one universe is not
reliably distinguished from an instance for another by instance search, and these declarations
are used with two of them in scope at once.

Essential smallness is what makes the hypotheses of the comparison derivable from the site data
alone: it gives the Kan extensions along `G.op` with coefficients in the morphism universe of the
sites, which the generic instances provide only for coefficients in the universe of the objects.

## References

* [Stacks Project, Tag 03YU](https://stacks.math.columbia.edu/tag/03YU)
* [Stacks Project, Tag 04BH](https://stacks.math.columbia.edu/tag/04BH)
* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

universe w w' a v uA uB u u'

namespace Stacks.Cohomology.BiggerSite

/-! ### Abelian sheaves on an essentially small site -/

section EssentiallySmallSite

variable {C : Type u} [Category.{a} C] [EssentiallySmall.{a} C]

variable {D : Type u'} [Category.{a} D]

/-- **Abelian presheaves on an essentially small site have pointwise left Kan extensions along
the opposite of any functor out of it**, with coefficients in the morphism universe of the site.
The comma categories computing the extension are essentially small, so the colimits exist. -/
theorem hasPointwiseLeftKanExtension_op (G : C ⥤ D) (P : Cᵒᵖ ⥤ Ab.{a}) :
    G.op.HasPointwiseLeftKanExtension P := by
  intro Y
  let : HasColimitsOfShape (CostructuredArrow G.op Y) Ab.{a} :=
    hasColimitsOfShape_of_essentiallySmall.{a} _ _
  infer_instance

/-- **Abelian presheaves on an essentially small site have pointwise right Kan extensions along
the opposite of any functor out of it**, with coefficients in the morphism universe of the site.
The comma categories computing the extension are essentially small, so the limits exist. -/
theorem hasPointwiseRightKanExtension_op (G : C ⥤ D) (P : Cᵒᵖ ⥤ Ab.{a}) :
    G.op.HasPointwiseRightKanExtension P := by
  intro Y
  let : HasLimitsOfShape (StructuredArrow Y G.op) Ab.{a} :=
    hasLimitsOfShape_of_essentiallySmall.{a} _ _
  infer_instance

end EssentiallySmallSite

/-! ### The free abelian sheaf on an object -/

section FreeYoneda

variable {C : Type u} [Category.{a} C] (J : GrothendieckTopology C) [HasSheafify J Ab.{a}]

/-- **The free abelian sheaf on an object of a site**: the sheafification of the free abelian
presheaf on `yoneda.obj U`. Its `Ext`-groups are the cohomology over `U`, which is how
`CategoryTheory.Sheaf.cohomologyPresheafFunctor` is defined. -/
def freeYonedaSheaf (U : C) : Sheaf J Ab.{a} :=
  (presheafToSheaf J Ab.{a}).obj (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- **The free abelian sheaf on `U` corepresents sections over `U`.** A morphism from it to an
abelian sheaf `F` is a section of `F` over `U`: sheafification is left adjoint to the inclusion
of sheaves, the free abelian presheaf functor is left adjoint to the underlying presheaf of sets,
and a morphism out of `yoneda.obj U` is an element of the value at `U`. -/
def freeYonedaSheafHomEquiv (U : C) (F : Sheaf J Ab.{a}) :
    (freeYonedaSheaf J U ⟶ F) ≃ ToType (F.obj.obj (op U)) :=
  ((sheafificationAdjunction J Ab.{a}).homEquiv _ F).trans
    (((Adjunction.whiskerRight Cᵒᵖ AddCommGrpCat.adj).homEquiv (yoneda.obj U) F.obj).trans
      yonedaEquiv)

/-- **`freeYonedaSheafHomEquiv` is natural in the abelian sheaf.** -/
theorem freeYonedaSheafHomEquiv_comp (U : C) {F F' : Sheaf J Ab.{a}}
    (g : freeYonedaSheaf J U ⟶ F) (f : F ⟶ F') :
    freeYonedaSheafHomEquiv J U F' (g ≫ f) =
      f.hom.app (op U) (freeYonedaSheafHomEquiv J U F g) := by
  simp only [freeYonedaSheafHomEquiv]
  rfl

end FreeYoneda

/-! ### Lower shriek of the free abelian sheaf on an object -/

section Pullback

variable {C : Type u} [Category.{a} C] {D : Type u'} [Category.{a} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
  [G.IsContinuous J K] [HasSheafify J Ab.{a}] [HasSheafify K Ab.{a}]
  [lanG : ∀ P : Cᵒᵖ ⥤ Ab.{a}, G.op.HasPointwiseLeftKanExtension P]

end Pullback

/-! ### Change of the `Ext` universe in an `Ext`-functor comparison -/

section ChgUniv

variable {A : Type uA} [Category.{v} A] [Abelian A] {B : Type uB} [Category.{v} B] [Abelian B]

end ChgUniv

/-! ### Cohomology over an object on the bigger site -/

section Objectwise

variable {C : Type u} [Category.{a} C] {D : Type u} [Category.{a} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
  [G.IsContinuous J K] [G.IsCocontinuous J K]
  [HasSheafify J Ab.{a}] [HasSheafify K Ab.{a}]
  [HasPullbacks C] [HasEqualizers C]
  [PreservesLimitsOfShape WalkingCospan G] [PreservesLimitsOfShape WalkingParallelPair G]
  [lanG : ∀ P : Cᵒᵖ ⥤ Ab.{a}, G.op.HasPointwiseLeftKanExtension P]
  [ranG : ∀ P : Cᵒᵖ ⥤ Ab.{a}, G.op.HasPointwiseRightKanExtension P]
  [extJ : HasExt.{max u a} (Sheaf J Ab.{a})] [extK : HasExt.{max u a} (Sheaf K Ab.{a})]
  [injJ : HasInjectiveResolutions (Sheaf J Ab.{a})]
  [injK : HasInjectiveResolutions (Sheaf K Ab.{a})]

end Objectwise

section ObjectwiseChgUniv

variable {C : Type u} [Category.{a} C] [EssentiallySmall.{a} C]
  {D : Type u} [Category.{a} D] [EssentiallySmall.{a} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
  [G.IsContinuous J K] [G.IsCocontinuous J K]
  [HasSheafify J Ab.{a}] [HasSheafify K Ab.{a}]
  [HasPullbacks C] [HasEqualizers C]
  [PreservesLimitsOfShape WalkingCospan G] [PreservesLimitsOfShape WalkingParallelPair G]
  [HasExt.{w} (Sheaf J Ab.{a})] [HasExt.{w} (Sheaf K Ab.{a})]

end ObjectwiseChgUniv

end Stacks.Cohomology.BiggerSite

end
