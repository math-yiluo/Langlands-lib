module

public import StacksFrontier.AlgebraicGeometry.Ample.DescentStep
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.Basic
public import StacksFrontier.AlgebraicGeometry.PullbackTensor.StalkFormula
public import StacksFrontier.AlgebraicGeometry.TensorFinitePresentation.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Descent of invertible modules through a limit of schemes

Let `S = lim Sᵢ` be the limit of a cofiltered system of schemes. Assuming that finitely presented
modules descend through the limit and that isomorphisms between their pullbacks descend to some
stage, every invertible `𝒪_S`-module is the pullback of an invertible `𝒪_{Sᵢ}`-module for some
`i`: descend `L` and a tensor inverse `N` of it to a common stage, then descend the
trivialization `L ⊗ N ≅ 𝒪_S` and recognise the descended module as invertible.

## Main definitions

* `Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso`: for a morphism of schemes `f`,
  `f^*(F ⊗ G) ≅ f^*F ⊗ f^*G`.
* `Stacks.SheafOfModules.Invertible.tensorLeftFunctorSwap`: the sheafified tensor product is
  symmetric.

## Main results

* `Stacks.SheafOfModules.Invertible.isInvertible_of_tensor_iso_unit_right`: a tensor inverse of a
  module sheaf is itself invertible.
* `Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_free_of_finite` and
  `Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit`: a free module sheaf on a
  finite index type, and in particular the structure sheaf, is of finite presentation.
* `Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_tensorSheaf`: the tensor product of
  two finitely presented module sheaves on a scheme is of finite presentation.
* `Stacks.AlgebraicGeometry.ModuleLimits.exists_isInvertible_pullback_iso_of_isLimit_of_descent`:
  an invertible module on the limit is the pullback of an invertible module at some stage, given
  the descent properties of finitely presented modules.
* `exists_isInvertible_pullback_iso_of_isLimit_of_descent_of_isAffine_stage`:
  the same, for affine transition morphisms and an affine stage, assuming only that isomorphisms
  between pullbacks descend.
* `Stacks.AlgebraicGeometry.ModuleLimits.fullyFaithful_of_exists_map_of_exists_isIso`: isomorphisms
  between pullbacks of finitely presented modules descend, provided morphisms descend up to
  isomorphism and isomorphisms are detected at a later stage.

## References

* [Stacks Project, Tag 0B8W](https://stacks.math.columbia.edu/tag/0B8W)
* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.SheafOfModules (IsInvertible)

universe v u w

namespace Stacks.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules

end Stacks.SheafOfModules.Invertible

namespace Stacks.AlgebraicGeometry.ModuleLimits

/-- For a morphism of schemes `f : X ⟶ Y`, the pullback of a tensor product:
`f^*(F ⊗_{𝒪_Y} G) ≅ f^*F ⊗_{𝒪_X} f^*G`. -/
noncomputable def pullbackTensorIso {X Y : Scheme.{u}} (f : X ⟶ Y) (F G : Y.Modules) :
    (Scheme.Modules.pullback f).obj
        ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.sheaf.obj,
          Presheaf.isSheaf_of_isSheaf_comp _ (Y.sheaf.obj) (forget₂ CommRingCat RingCat)
            (Y.ringCatSheaf.property)⟩).obj (F)).obj (G))) ≅
      (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.sheaf.obj,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
          (X.ringCatSheaf.property)⟩).obj
        (((Scheme.Modules.pullback f).obj F))).obj (((Scheme.Modules.pullback f).obj G))) :=
  Stacks.RingedSpace.pullbackTensorIsoApp f.toLRSHom.toShHom F G

/-- A free module sheaf on a finite index type is of finite presentation. -/
theorem isFinitePresentation_free_of_finite (X : Scheme.{u}) (ι : Type u) [Finite ι] :
    (_root_.SheafOfModules.free (R := X.ringCatSheaf) ι).IsFinitePresentation := by
  let q := (_root_.SheafOfModules.free.generatingSections
    (R := X.ringCatSheaf) ι).localGeneratorsData.quasiCoherentData
  refine { exists_quasicoherentData := ⟨q, { isFinite_presentation := fun i => ⟨?_, ⟨?_⟩⟩ }⟩ }
  · change ((_root_.SheafOfModules.free.generatingSections
      (R := X.ringCatSheaf) ι).localGeneratorsData.generators i).IsFiniteType
    exact ⟨inferInstanceAs (Finite ι)⟩
  · exact inferInstanceAs (Finite (ULift Empty))

/-- The structure sheaf of a scheme, as a module over itself, is of finite presentation. -/
theorem isFinitePresentation_unit (X : Scheme.{u}) :
    (_root_.SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
  (_root_.SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
    (coproductUniqueIso fun _ : PUnit => _root_.SheafOfModules.unit X.ringCatSheaf)
    (isFinitePresentation_free_of_finite X PUnit)

variable {I : Type w} [Category.{v} I] (D : I ⥤ Scheme.{u}) (c : Cone D)

end Stacks.AlgebraicGeometry.ModuleLimits

end
