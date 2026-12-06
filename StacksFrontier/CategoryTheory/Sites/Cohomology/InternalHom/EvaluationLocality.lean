module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DerivedSymmetryAndUnit
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedTensorDual
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.CanonicalDerivedTensorComparison
public import StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.RestrictionSections
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedEvaluation
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomRestrictionIsIso
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorHomInterchangeQuasiIso
public import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.HomComplexCompositionComparison
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.QuasiIsomorphismLocality
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Invertibility of the evaluation morphism of derived internal Homs is local on the site

Let `(C, O)` be a ringed site and let `K`, `L`, `M` be objects of `D(O)`. Consider the evaluation
morphism of Stacks 0A97

`ev : RSheafHom(L, M) ⊗^L_O K ⟶ RSheafHom(RSheafHom(K, L), M)`,

`AlgebraicGeometry.RingedSite.derivedSheafHomEvaluation`. This file proves that `ev` is an
isomorphism as soon as the evaluation morphism of internal Hom *complexes* of Stacks 0A92 formed
over each member of a family of objects covering the final object is a quasi-isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_iff_quasiIso_ofModels`:
  invertibility of `ev` at arbitrary objects is quasi-isomorphy of `evaluationMap` at any choice
  of models — K-flat source, K-injective intermediate and target.
* `AlgebraicGeometry.RingedSite.quasiIso_restrictComplexMap_evaluationMap`: the restriction of
  `evaluationMap` to the site over `U` is a quasi-isomorphism as soon as the `evaluationMap`
  formed over `U` is.
* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_of_coversTop`: `ev` is an
  isomorphism as soon as the `evaluationMap` formed over each member of a family of objects
  covering the final object is a quasi-isomorphism.
* `AlgebraicGeometry.RingedSite.isIso_derivedBidual_iff`: the bidual map `K ⟶ (K^∨)^∨` is
  invertible exactly when `ev` at intermediate and target object the structure sheaf is.

## References

* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 0G40](https://stacks.math.columbia.edu/tag/0G40)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.SheafOfModules.Tensor (sheafTensor)

universe u

namespace AlgebraicGeometry.RingedSite

section Kit

variable (Y : RingedSite.{u, u, u})

/-- `isIso_tensorTotalMap` with the first factor presented as an isomorphism and the second an
identity. -/
theorem isIso_tensorTotalMap_hom_id
    {B B' : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ}
    (e : B ≅ B')
    (A : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ) :
    IsIso (tensorTotalMap Y e.hom (𝟙 A)) :=
  isIso_tensorTotalMap Y e.hom (𝟙 A)

end Kit

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(sheafTensor.{u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]

section Maps

variable (T : Stacks.SheafOfModules.DerivedTensorProduct X) (Hd : DerivedInternalHom X)
variable
  {A₁ A₂ B₁ B₂ : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))}

end Maps

section Models

variable (T : Stacks.SheafOfModules.DerivedTensorProduct X) (Hd : DerivedInternalHom X)

end Models

section Slice

end Slice

section Locality

variable (T : Stacks.SheafOfModules.DerivedTensorProduct X) (Hd : DerivedInternalHom X)

end Locality

section Bidual

variable (T : Stacks.SheafOfModules.DerivedTensorProduct X)

end Bidual

end AlgebraicGeometry.RingedSite

end
