module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonComp
public import Mathlib.CategoryTheory.Subterminal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction
public import StacksFrontier.AlgebraicGeometry.PullbackPseudofunctor.Basic
public import StacksFrontier.AlgebraicGeometry.SectionProduct.MonoidalUnitBridge
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorConstructionsAgree
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartPullbackCotensorator
public import StacksFrontier.AlgebraicGeometry.SectionProduct.PullbackUnitSection
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The functoriality of the tensor product sheaf is the tensor product of morphisms

Three monoidal structures on the sheaves of modules over a ringed space `Z` occur in this
development, and they are not definitionally equal. Two of them localize the objectwise monoidal
structure on presheaves of modules along sheafification —
`Stacks.SheafInternalHom.monoidalCategory`, whose unit is the sheafification of the presheaf unit,
and `Stacks.SheafOfModules.monoidalCategory`, whose unit is `SheafOfModules.unit` — and the third,
`Stacks.PullbackGradedAlgebra.monoidalCategory`, is the first of those conjugated so that its
tensor product is the tensor product sheaf of [Stacks, Tag 01CA] and its unit is
`SheafOfModules.unit`, both on the nose. The coherences of [Stacks, Tag 01CD] are stated in the
third.

The objects of the first and the third are compared by
`Stacks.AmplePullbackPart1.tensorIsoTensorModules`, naturally against [Stacks, Tag 01CB]'s
functorial action `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap`. This file proves
that `tensorSheafMap` is the tensor product of morphisms of the third structure, so that a
statement proved in one of the two structures transfers to the other by conjugation, and carries
out that transfer for the compatibility of the identity law `(𝟙 Y)^* ≅ 𝟭`, the composition law
`f^* g^* ≅ (f ≫ g)^*`, the associator and the unitors with the cotensorator of
`Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.pullbackCotensorator` and the
structure-sheaf comparison `Stacks.PullbackUnitSection.unitPullbackHom`.

## Main results

* `Stacks.TensorSheafSpellingIso.tensorSheafMap_eq_tensorHom`, with
  `tensorSheafMap_id_right_eq_whiskerRight` and `tensorSheafMap_id_left_eq_whiskerLeft`: the
  functorial action of the tensor product sheaf of [Stacks, Tag 01CB] is the tensor product of
  morphisms, and its two whiskerings, of the monoidal structure of
  `Stacks.PullbackGradedAlgebra.monoidalCategory`.
* `Stacks.TensorSheafSpellingIso.unitPullbackHom_eq_pullbackUnitComparison`: the structure-sheaf
  comparison of [Stacks, Tag 01CD] read at the monoidal unit of
  `Stacks.SheafInternalHom.schemeMonoidalCategory` is
  `Stacks.PullbackTensorCoherence.pullbackUnitComparison`, conjugated by the comparison of the two
  unit objects.
* `Stacks.TensorSheafSpellingIso.tensorIsoTensorModules_naturality` and
  `tensorIsoTensorModules_inv_naturality`: naturality of the comparison of the two tensor products,
  in both directions.
* `Stacks.TensorSheafSpellingIso.isIso_pullbackCotensorator` and `pullbackCotensoratorIso`: the
  cotensorator of an inverse image is invertible, i.e. `j^*(A ⊗ B) ≅ j^*A ⊗ j^*B` for the monoidal
  structure the tensor powers are read in, for an arbitrary morphism of schemes `j`.
* `Stacks.TensorSheafSpellingIso.pullbackCotensorator_comp_tensorIso`: the cotensorator against the
  comparison of the two tensor products is the comparison of [Stacks, Tag 01CD].
* `Stacks.TensorSheafSpellingIso.pullbackCotensorator_id` and `pullbackIdIso_hom_app_tensorUnit`:
  the identity law for the pullback of sheaves of modules is compatible with the cotensorator and
  with the comparison at the unit, in the monoidal structure the tensor powers are read in.
* `Stacks.TensorSheafSpellingIso.pullbackCotensorator_comp`: the composition law for the pullback
  of sheaves of modules is compatible with the cotensorator, in the same structure.
* `Stacks.TensorSheafSpellingIso.tensorModulesAssociator` and `tensorModulesAssociator_hom_eq`: the
  associativity constraint of the tensor product sheaf, at the scheme spelling, and the
  identification of it with the monoidal associator conjugated by the comparison of the two tensor
  products.
* `Stacks.TensorSheafSpellingIso.associator_hom_tensorIsoTensorModules`: that identification
  written without inverses.
* `Stacks.TensorSheafSpellingIso.pullbackTensorModules_assoc`: the comparison of [Stacks, Tag 01CD]
  is compatible with the associativity constraint of the tensor product sheaf, in the
  `tensorModules` spelling.
* `Stacks.TensorSheafSpellingIso.pullbackCotensorator_assoc`: the cotensorator of an inverse image
  is compatible with the associator, in the monoidal structure the tensor powers are read in.
* `Stacks.TensorSheafSpellingIso.tensorModulesLeftUnitor` and `tensorModulesRightUnitor`: the two
  unit constraints of the tensor product sheaf, at the scheme spelling, with
  `leftUnitor_hom_tensorIsoTensorModules` and `rightUnitor_hom_tensorIsoTensorModules` identifying
  them with the monoidal unitors conjugated by the comparison of the two tensor products and of the
  two unit objects, and `leftUnitor_hom_eq_tensorModulesLeftUnitor` and
  `rightUnitor_hom_eq_tensorModulesRightUnitor` those identifications written without inverses.
* `Stacks.TensorSheafSpellingIso.unitComparisonPullback`: the structure-sheaf comparison of
  [Stacks, Tag 01CD] at the scheme spellings, and `unitPullbackHom_comp_unitComparison`, which is
  `unitPullbackHom_eq_pullbackUnitComparison` rearranged so that the two unit comparisons meet.
* `Stacks.TensorSheafSpellingIso.pullbackTensorModules_leftUnitor` and
  `pullbackTensorModules_rightUnitor`: the comparison of [Stacks, Tag 01CD] is compatible with the
  two unit constraints of the tensor product sheaf, in the `tensorModules` spelling.
* `Stacks.TensorSheafSpellingIso.pullbackCotensorator_leftUnitor` and
  `pullbackCotensorator_rightUnitor`: the cotensorator of an inverse image is compatible with the
  two unitors, in the monoidal structure the tensor powers are read in. With
  `pullbackCotensorator_assoc` these are the three coherences of the oplax monoidal structure on
  `j^*` for that structure, the oplax unit morphism being
  `Stacks.PullbackUnitSection.unitPullbackHom`.

## Implementation notes

A term in which an argument of type `AlgebraicGeometry.Scheme.Modules` stands where a sheaf of
modules over a differently-spelled sheaf of rings is expected is not type-correct at the
transparency the rewriting tactics check their motives at, so every `rw` in a goal containing it
fails, reporting a missing pattern, even where `rfl` closes the goal. The statements below are
therefore written with `Stacks.RelativeVeryAmple.tensorModules`,
`Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.tensorModulesMap` and
`Stacks.AmplePullbackPart1.tensorIsoTensorModules` rather than with the tensor product sheaf
applied to `Scheme.Modules` arguments, and the definitional equality is crossed once, inside a
proof given by `:=` or `exact`.

`Stacks.SheafOfModules.Strict.associator_eq` is stated with `Stacks.SheafOfModules.tensorObjIso`
rather than with `Stacks.AmplePullbackPart1.tensorIsoTensorModules`. The two are the same
isomorphism, but the equality is too expensive to re-check at every occurrence, so it is crossed
once, in `tensorIsoTensorModules_eq`, and rewritten with afterwards.

In the unitor coherences the two whiskered unit comparisons meet inside one composite, and a goal
naming both unit objects at once is not type-correct at that transparency either, so the
rebracketing cannot be done by `rw` or `simp`. It is done by `whiskerRight_comp_cancel₂`,
`whiskerLeft_comp_cancel₂`, `comp_comp_of_eq` and `comp_comp_inv_comp`, the same computations
stated in an abstract monoidal category with every object a variable; and `unitComparisonPullback`
names [Stacks, Tag 01CD]'s structure-sheaf comparison again at the scheme spellings, without which
a whiskering by it is elaborated in the ringed-space spelling of the category, where there is no
monoidal structure.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product of
  sheaves of modules.
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB) — the tensor product of
  sheaves of modules on a ringed space, and its functoriality.
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD) — pullback commutes with
  the tensor product of sheaves of modules.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction Stacks.RingedSpace

universe u

namespace Stacks.TensorSheafSpellingIso

/-! ### The functorial action of the tensor product sheaf, as a tensor product of morphisms -/

section Strict

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory

variable (Z : RingedSpace.{u, u})

/-- The functorial action of the tensor product sheaf of [Stacks, Tag 01CB] is the tensor product
of morphisms of the monoidal structure of `Stacks.PullbackGradedAlgebra.monoidalCategory`. -/
theorem tensorSheafMap_eq_tensorHom
    {A A' B B' : SheafOfModules.{u} (structureRingSheaf Z)} (f : A ⟶ A') (g : B ⟶ B') :
    (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨Z.presheaf, Z.IsSheaf⟩)).map (X := (A, B)) (Y := (A', B')) (f, g)
      = f ⊗ₘ g :=
  (Stacks.TensorSheafDedup.tensorSheafMap_eq_sheafifyMap Z f g).trans
    (Stacks.SheafOfModules.tensorHom_eq_sheafify_map Z.presheaf
      (structureSheafRing Z).property f g).symm

/-- The functorial action of the tensor product sheaf in its first argument alone is the right
whiskering. -/
theorem tensorSheafMap_id_right_eq_whiskerRight
    {A A' : SheafOfModules.{u} (structureRingSheaf Z)} (f : A ⟶ A')
    (B : SheafOfModules.{u} (structureRingSheaf Z)) :
    (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨Z.presheaf, Z.IsSheaf⟩)).map (X := (A, B)) (Y := (A', B)) (f, 𝟙 B)
      = f ▷ B :=
  (tensorSheafMap_eq_tensorHom Z f (𝟙 B)).trans (MonoidalCategory.tensorHom_id f B)

end Strict

/-! ### The consequences at a scheme -/

section Scheme

open Stacks.AmplePullbackPart1 (tensorIsoTensorModules)
open Stacks.RelativeVeryAmple (tensorModules)
open Stacks.SectionRingGeometric (unitComparison unitModule)
open Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator
  (tensorModulesMap pullbackTensorModules pullbackCotensorator pullbackCotensorator_eq
    pullbackTensorModules_naturality)

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

/-! #### The comparison of the two tensor products is natural -/

variable (Y : Scheme.{u})

/-- The comparison of the monoidal tensor product with the tensor product sheaf is natural in each
of its two variables. -/
theorem tensorIsoTensorModules_naturality {A A' B B' : Y.Modules} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ (tensorIsoTensorModules Y A' B').hom
      = (tensorIsoTensorModules Y A B).hom ≫ tensorModulesMap Y f g :=
  monoidalTensorIso_naturality Y f g

/-! #### The cotensorator is invertible -/

variable {Y' : Scheme.{u}} (j : Y' ⟶ Y)

/-- The cotensorator followed by the comparison of the two tensor products on the target is the
image under `j^*` of the comparison of the two tensor products followed by the comparison of
[Stacks, Tag 01CD]. -/
theorem pullbackCotensorator_comp_tensorIso (A B : Y.Modules) :
    pullbackCotensorator j A B ≫
        (tensorIsoTensorModules Y' ((Scheme.Modules.pullback j).obj A)
          ((Scheme.Modules.pullback j).obj B)).hom
      = (Scheme.Modules.pullback j).map (tensorIsoTensorModules Y A B).hom ≫
        (pullbackTensorModules j A B).hom := by
  rw [pullbackCotensorator_eq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! #### The comparison at the unit object -/

/-- The comparison `j^*𝒪_{Y'} ≅ 𝒪_Y` at the monoidal unit is the structure-sheaf comparison of
[Stacks, Tag 01CD], conjugated by the comparison `Stacks.SectionRingGeometric.unitComparison` of
the two unit objects. -/
theorem unitPullbackHom_eq_pullbackUnitComparison :
    Stacks.PullbackUnitSection.unitPullbackHom j =
      (Scheme.Modules.pullback j).map (unitComparison Y).hom ≫
        Stacks.PullbackTensorCoherence.pullbackUnitComparison j.toLRSHom.toShHom ≫
          (unitComparison Y').inv :=
  rfl

/-! #### The identity law -/

/-! #### The composition law -/

section CompLaw

variable {W W' W'' : Scheme.{u}} (f : W ⟶ W') (g : W' ⟶ W'')

/-- The composition law for the pullback of sheaves of modules, `f^* g^* ≅ (f ≫ g)^*`, at the
`AlgebraicGeometry.Scheme.Modules.pullback` spelling of the inverse image. -/
def pullbackCompIso :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f
      ≅ Scheme.Modules.pullback (f ≫ g) :=
  Stacks.PullbackTensorCoherence.pullbackCompIso
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g))

/-- The composition law is compatible with the comparison of [Stacks, Tag 01CD], in the
`tensorModules` spelling of the tensor product sheaf. -/
theorem pullbackCompIso_hom_app_tensorModules (A B : W''.Modules) :
    (pullbackCompIso f g).hom.app (tensorModules W'' A B) ≫
        (pullbackTensorModules (f ≫ g) A B).hom
      = (Scheme.Modules.pullback f).map (pullbackTensorModules g A B).hom ≫
        (pullbackTensorModules f ((Scheme.Modules.pullback g).obj A)
            ((Scheme.Modules.pullback g).obj B)).hom ≫
          tensorModulesMap W ((pullbackCompIso f g).hom.app A)
            ((pullbackCompIso f g).hom.app B) :=
  (Stacks.PullbackTensorCoherence.pullbackTensorComparison_comp
      (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
      (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g)) A B).trans
    (congrArg (fun z => (Scheme.Modules.pullback f).map
        (Stacks.PullbackTensorCoherence.pullbackTensorComparison
          (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g)) A B) ≫
        Stacks.PullbackTensorCoherence.pullbackTensorComparison
          (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
          ((Scheme.Modules.pullback g).obj A) ((Scheme.Modules.pullback g).obj B) ≫ z)
      (tensorSheafMap_eq_tensorHom W.toRingedSpace ((pullbackCompIso f g).hom.app A)
        ((pullbackCompIso f g).hom.app B)).symm)

/-- The composition law for the pullback of sheaves of modules is compatible with the cotensorator,
in the monoidal structure the tensor powers are read in: the cotensorator of a composite is the two
cotensorators in turn, followed by the composition law in each factor. -/
theorem pullbackCotensorator_comp (A B : W''.Modules) :
    (pullbackCompIso f g).hom.app (A ⊗ B) ≫ pullbackCotensorator (f ≫ g) A B
      = (Scheme.Modules.pullback f).map (pullbackCotensorator g A B) ≫
        pullbackCotensorator f ((Scheme.Modules.pullback g).obj A)
            ((Scheme.Modules.pullback g).obj B) ≫
          ((pullbackCompIso f g).hom.app A ⊗ₘ (pullbackCompIso f g).hom.app B) := by
  rw [← cancel_mono (tensorIsoTensorModules W ((Scheme.Modules.pullback (f ≫ g)).obj A)
      ((Scheme.Modules.pullback (f ≫ g)).obj B)).hom,
    Category.assoc, Category.assoc, Category.assoc,
    pullbackCotensorator_comp_tensorIso, tensorIsoTensorModules_naturality,
    reassoc_of% (pullbackCotensorator_comp_tensorIso W' f
      ((Scheme.Modules.pullback g).obj A) ((Scheme.Modules.pullback g).obj B)),
    ← Functor.map_comp_assoc, pullbackCotensorator_comp_tensorIso, Functor.map_comp_assoc,
    ← reassoc_of% ((pullbackCompIso f g).hom.naturality (tensorIsoTensorModules W'' A B).hom),
    pullbackCompIso_hom_app_tensorModules]

end CompLaw

/-! #### The associator -/

section AssocLaw

end AssocLaw

/-! #### The unitors -/

section UnitorLaws

/-- The right unit constraint of the tensor product sheaf of [Stacks, Tag 01CA], at the scheme
spelling: the right unitor of the monoidal structure of
`Stacks.PullbackGradedAlgebra.monoidalCategory`. -/
def tensorModulesRightUnitor (Z : Scheme.{u}) (A : Z.Modules) :
    tensorModules Z A (unitModule Z) ≅ A :=
  @MonoidalCategoryStruct.rightUnitor _ _
    (Stacks.PullbackGradedAlgebra.monoidalCategory Z.toRingedSpace).toMonoidalCategoryStruct A

end UnitorLaws

end Scheme

end Stacks.TensorSheafSpellingIso

end
