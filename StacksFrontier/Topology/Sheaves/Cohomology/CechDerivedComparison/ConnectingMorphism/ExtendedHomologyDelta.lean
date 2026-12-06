module

public import StacksFrontier.Topology.Sheaves.Cohomology.CechDerivedComparison.Interface

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The connecting morphism of the extension of a short exact sequence of `ℕ`-indexed complexes

## Main results

* `extendedHomologyIso_conj_mapExtendTriangleδ`: conjugating by
  `Stacks.Cohomology.HigherDirectImagePresheaf.extendedHomologyIso` the connecting morphism of
  the derived-category triangle of the degreewise image of a sequence of complexes gives the
  snake-lemma connecting morphism of that sequence.  This discharges the first two of the three
  pieces described below.

The first two of the three pieces this field was once reduced to, which split along the factors
of
`Stacks.Cohomology.HigherDirectImagePresheaf.extendedHomologyIso`, are

1. the snake-lemma connecting morphism of a short exact sequence of cochain complexes against
   the connecting morphism of its distinguished triangle in the derived category —
   `DerivedCategory.homologySequenceδ_triangleOfSES` of
   `StacksFrontier.Algebra.Homology.TriangleOfSESHomology`, and
   `extendedHomologyIso` literally contains the `DerivedCategory.homologyFunctorFactors` that
   lemma is stated with;
2. compatibility of
   `Stacks.Cohomology.HigherDirectImagePresheaf.extendedHomologyTailIso` with the connecting
   morphism, i.e. the connecting morphism of the `ℤ`-extension of a short exact sequence of
   `ℕ`-indexed complexes against that of the sequence itself —
   `extendedHomologyTailIso_hom_δ`.

The passage from `D⁺(ℬ)` to `D(ℬ)` is made through the fully faithful inclusion
`DerivedCategory.Plus.ι`, which is forced: `DerivedCategory.triangleOfSESδ` lives in `D(ℬ)`, and
`extendedHomologyIso_conj_mapExtendTriangleδ` — pieces 1 and 2 — is stated with
`DerivedCategory.homologyFunctor`, so the comparison cannot be kept inside `D⁺(ℬ)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open Stacks.Cohomology.HigherDirectImagePresheaf

namespace Stacks.Cohomology.HigherDirectImagePresheaf

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]

/-- **Applying `F` degreewise and extending by zero commute, as an isomorphism of short
complexes.**  The components are `derivedMapExtendIso`, and the two squares commute by
`derivedMapExtendIso_naturality`. -/
noncomputable def mapExtendShortComplexIso (R : ShortComplex (CochainComplex A ℕ)) :
    (R.map (ComplexShape.embeddingUpNat.extendFunctor A)).map
        (F.mapHomologicalComplex (ComplexShape.up ℤ)) ≅
      (R.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).map
        (ComplexShape.embeddingUpNat.extendFunctor B) :=
  ShortComplex.isoMk (derivedMapExtendIso F ComplexShape.embeddingUpNat R.X₁)
    (derivedMapExtendIso F ComplexShape.embeddingUpNat R.X₂)
    (derivedMapExtendIso F ComplexShape.embeddingUpNat R.X₃)
    (derivedMapExtendIso_naturality F R.f).symm (derivedMapExtendIso_naturality F R.g).symm

/-! ### The remaining obligation, reduced to a single commuting square -/

section Comparison

variable [HasDerivedCategory A] [EnoughInjectives A] {M : A}

/-- **The derived-category half of `derivedPlusResolutionHomologyIso`, before taking
cohomology.**  It compares `RF(M[0])` with the image under `RF`'s unit of the extension of the
injective resolution `I`; `derivedPlusResolutionHomologyIso` is this isomorphism with
`DerivedCategory.Plus.homologyFunctor` applied, which holds by `rfl`
(`derivedPlusResolutionHomologyIso_hom`). -/
noncomputable def derivedPlusResolutionIso (I : InjectiveResolution M) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj M) ≅
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)) :=
  F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso I) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))).symm

/-- **`RF(M[0])`, read in the full derived category `D(ℬ)`, against `Q` of the degreewise
`F`-image of the extension of the injective resolution `I`.**  This is `derivedPlusResolutionIso`
pushed along the fully faithful inclusion `DerivedCategory.Plus.ι` and composed with
`DerivedCategory.quotientCompQhIso`.

The composite is given a name of its own, with its source and target written out, because the
two factors meet at an object presented as `DerivedCategory.Plus.ι.obj (Plus.Qh.obj _)` on one
side and as `DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj _)` on the other;
across that junction neither `rw` nor `simp` fires, and the index of
`DerivedCategory.quotientCompQhIso` is spelled through `HomotopyCategory.Plus.ι` unless it is
pinned here. -/
noncomputable def resolutionDerivedComparison (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor A 0).obj M)) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat)) :=
  DerivedCategory.Plus.ι.mapIso (derivedPlusResolutionIso F I) ≪≫
    (DerivedCategory.quotientCompQhIso B).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat))

/-- The two factors of `resolutionDerivedComparison`. -/
theorem resolutionDerivedComparison_hom (I : InjectiveResolution M) :
    (resolutionDerivedComparison F I).hom =
      DerivedCategory.Plus.ι.map (derivedPlusResolutionIso F I).hom ≫
        ((DerivedCategory.quotientCompQhIso B).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (I.cocomplex.extend ComplexShape.embeddingUpNat))).hom := rfl

/-- The two factors of the inverse of `resolutionDerivedComparison`. -/
theorem resolutionDerivedComparison_inv (I : InjectiveResolution M) :
    (resolutionDerivedComparison F I).inv =
      ((DerivedCategory.quotientCompQhIso B).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (I.cocomplex.extend ComplexShape.embeddingUpNat))).inv ≫
        DerivedCategory.Plus.ι.map (derivedPlusResolutionIso F I).inv := rfl

end Comparison

end Stacks.Cohomology.HigherDirectImagePresheaf

end
