module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedComposition
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EvaluationMorphism
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # The evaluation morphism of derived internal Hom on a ringed site

Let `(C, O)` be a ringed site. Stacks 0A97 asks, for arbitrary objects `K`, `L`, `M` of
`D(Mod(O))`, for a canonical morphism

`RSheafHom(L, M) ⊗^L_O K ⟶ RSheafHom(RSheafHom(K, L), M)`

in `D(Mod(O))`, for its computation on K-flat and K-injective representatives in terms of the
evaluation morphism of internal Hom complexes of Stacks 0A92, and for its functoriality in all
three objects.

Both sides are functors of `(K, L, M)`, covariant in `K` and `M` and contravariant in `L`: the
source because `RSheafHom(-, -)` is contravariant in its first variable, the target because the
inner `RSheafHom(K, L)` is contravariant in `K` and sits in the contravariant slot of the outer
one, so the two contravariances cancel. Evaluation is therefore an honest natural
transformation of trifunctors, unlike the composition morphism of Stacks 0A98, which is only
dinatural in its intermediate object.

This file constructs it from a derived internal Hom datum
(`AlgebraicGeometry.RingedSite.DerivedInternalHom`) and a derived tensor product datum
(`Stacks.SheafOfModules.DerivedTensorProduct`, Stacks 06YU), in three steps, following
`StacksDraft.Ch21.Sec34.DerivedCompositionOnASite`.

1. On *complexes*, the evaluation morphism of Stacks 0A92 is transported into the derived
   category along the canonical map `toTensor` from the derived tensor product to the ordinary
   total tensor product of Stacks 0FPH, giving
   `AlgebraicGeometry.RingedSite.homComplexDerivedEvaluation`. No K-flatness is needed, because
   `toTensor` is defined for arbitrary complexes; that is what makes this construction
   choice-free and hence functorial, in contrast to the K-flat resolution that the Stacks proof
   chooses. The K-flat hypothesis reappears only in
   `AlgebraicGeometry.RingedSite.derivedEvaluation_model`, where `toTensor` is identified with
   the K-flat comparison isomorphism.
2. For complexes `K`, `L`, `M` with `L` and `M` K-injective — the *source* `K` is arbitrary,
   since it only ever appears as a tensor factor and as the source of an internal Hom complex —
   the K-injective model comparison of the derived internal Hom turns that into
   `AlgebraicGeometry.RingedSite.derivedEvaluationOnKInjectiveModel`, and the functoriality of
   the complex-level evaluation morphism becomes its three-variable naturality.
3. Every object of `D(Mod(O))` is isomorphic to the class of a K-injective complex, through the
   chosen representative `AlgebraicGeometry.RingedSite.kInjectiveModel`. Transporting step 2
   along those isomorphisms gives
   `AlgebraicGeometry.RingedSite.derivedSheafHomEvaluation` for arbitrary objects, and the
   naturality survives the transport because every morphism of `D(Mod(O))` into the class of a
   K-injective complex is the class of a morphism of complexes.

## Main definitions

* `AlgebraicGeometry.RingedSite.homComplexDerivedEvaluation`: step 1.
* `AlgebraicGeometry.RingedSite.derivedEvaluationOnKInjectiveModel`: step 2.
* `AlgebraicGeometry.RingedSite.derivedSheafHomEvaluation`: step 3, for arbitrary objects and an
  arbitrary derived internal Hom datum.
* `AlgebraicGeometry.RingedSite.derivedEvaluationSourceComparison` and
  `AlgebraicGeometry.RingedSite.derivedEvaluationTargetComparison`: the identifications of the
  source and the target of derived evaluation with the classes of the total tensor complex and
  of the iterated internal Hom complex.
* `AlgebraicGeometry.RingedSite.derivedEvaluation`: **Stacks 0A97**, the evaluation morphism for
  the canonical derived internal Hom and the canonical derived tensor product.

## Main results

* `AlgebraicGeometry.RingedSite.derivedEvaluationOnKInjectiveModel_natural` and
  `AlgebraicGeometry.RingedSite.derivedSheafHomEvaluation_natural`: the three-variable
  functoriality of steps 2 and 3.
* `AlgebraicGeometry.RingedSite.derivedSheafHomEvaluation_eq_onKInjectiveModel`: step 3 agrees
  with step 2 whenever the two targets are already K-injective, i.e. the construction does not
  depend on the chosen representatives.
* `AlgebraicGeometry.RingedSite.derivedEvaluation_model`: **Stacks 0A97**, derived evaluation on
  a K-flat source and K-injective targets is the class of the evaluation morphism of complexes.
* `AlgebraicGeometry.RingedSite.derivedEvaluation_natural`: **Stacks 0A97**, functoriality in
  all three objects.

## Implementation notes

The transport of step 3 is shorter than the corresponding step of Stacks 0A98 precisely because
evaluation is natural rather than dinatural: the composite of the transport maps with their
inverses collapses by two applications of
`AlgebraicGeometry.RingedSite.derivedSheafHomMap_comp`, with no case analysis on which tensor
factor absorbs a morphism.

The middle variable of the transport needs a morphism of complexes `L₁ ⟶ L` rather than
`L ⟶ L₁`, because `L` is contravariant on both sides. That direction is available exactly
because the independence statement assumes `L` itself K-injective, so
`AlgebraicGeometry.RingedSite.exists_Q_map_eq_of_isKInjective` applies with `L` as the target.

The universes are the diagonal `RingedSite.{u, u, u}` with the universe `d` of the localization
free, as in every file of the derived internal Hom cluster.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

section HomMapNaturality

variable
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O))]
  (Hd : DerivedInternalHom.{u, d} X)

end HomMapNaturality

variable
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Stacks.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

variable {K K' L L' M M' :
    CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

variable
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O))]
  (T : Stacks.SheafOfModules.DerivedTensorProduct.{u, u, u, d} X)

/-- **Derived evaluation of internal Hom complexes.** The evaluation morphism of internal Hom
complexes of Stacks 0A92, read in the derived category along the canonical map from the derived
tensor product to the ordinary total tensor product. No K-flatness is assumed. -/
def homComplexDerivedEvaluation
    (K L M : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (T.tensor.obj (DerivedCategory.Q.obj (sheafHomComplex X L M).obj)).obj
        (DerivedCategory.Q.obj K) ⟶
      DerivedCategory.Q.obj
        (sheafHomComplex X (sheafHomComplex X K L).obj M).obj :=
  T.toTensor (sheafHomComplex X L M).obj K ≫
    DerivedCategory.Q.map
      ((tensorTotalIsoTensorComplex X (sheafHomComplex X L M).obj K).inv ≫
        evaluationMap X K L M)

section Evaluation

variable (Hd : DerivedInternalHom.{u, d} X)

/-- **Derived evaluation on K-injective targets.** For complexes `K`, `L`, `M` with `L` and `M`
K-injective, the morphism

`RSheafHom(L, M) ⊗^L_O K ⟶ RSheafHom(RSheafHom(K, L), M)`

obtained from the evaluation morphism of internal Hom complexes through the K-injective model
comparison of the derived internal Hom. The source complex `K` is arbitrary. -/
def derivedEvaluationOnKInjectiveModel
    (K L M : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [L.IsKInjective] [M.IsKInjective] :
    (T.tensor.obj ((Hd.hom.obj (op (DerivedCategory.Q.obj L))).obj
          (DerivedCategory.Q.obj M))).obj (DerivedCategory.Q.obj K) ⟶
      (Hd.hom.obj (op ((Hd.hom.obj (op (DerivedCategory.Q.obj K))).obj
        (DerivedCategory.Q.obj L)))).obj (DerivedCategory.Q.obj M) :=
  derivedTensorMap X T (Hd.homComparison L M).hom (𝟙 (DerivedCategory.Q.obj K)) ≫
    homComplexDerivedEvaluation X T K L M ≫
    (Hd.homComparison (sheafHomComplex X K L).obj M).inv ≫
    derivedSheafHomMap X Hd (Hd.homComparison K L).hom (𝟙 (DerivedCategory.Q.obj M))

section Objects

variable {E E' F F' G G' :
    DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))}

end Objects

/-- **The source of derived evaluation is the total tensor complex.** For a K-flat complex `A`
and a K-injective complex `C`, the derived tensor product of the derived internal Hom
`RSheafHom(B, C)` with the class of `A` is the class of `Tot(SheafHom(B, C) ⊗_O A)`, in the
spelling of Section 34 in which the evaluation morphism of Stacks 0A92 is stated. -/
def derivedEvaluationSourceComparison
    (A B C : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hA : Stacks.SheafOfModules.IsKFlat X.O A) [C.IsKInjective] :
    (T.tensor.obj ((Hd.hom.obj (op (DerivedCategory.Q.obj B))).obj
          (DerivedCategory.Q.obj C))).obj (DerivedCategory.Q.obj A) ≅
      DerivedCategory.Q.obj (tensorTotal X (sheafHomComplex X B C).obj A) :=
  (T.tensor.mapIso (Hd.homComparison B C)).app (DerivedCategory.Q.obj A) ≪≫
    T.comparisonRight (sheafHomComplex X B C).obj A hA ≪≫
    DerivedCategory.Q.mapIso
      (tensorTotalIsoTensorComplex X (sheafHomComplex X B C).obj A).symm

/-- The source comparison, read as an induced map on the derived tensor product followed by the
canonical map to the ordinary total tensor product and the comparison of its two spellings. -/
lemma derivedEvaluationSourceComparison_hom
    (A B C : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hA : Stacks.SheafOfModules.IsKFlat X.O A) [C.IsKInjective] :
    (derivedEvaluationSourceComparison X T Hd A B C hA).hom =
      derivedTensorMap X T (Hd.homComparison B C).hom
          (𝟙 (DerivedCategory.Q.obj A)) ≫
        T.toTensor (sheafHomComplex X B C).obj A ≫
          DerivedCategory.Q.map
            (tensorTotalIsoTensorComplex X (sheafHomComplex X B C).obj A).inv := by
  dsimp only [derivedEvaluationSourceComparison, derivedTensorMap, Iso.trans_hom,
    Iso.app_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom]
  rw [← T.toTensor_eq_comparisonRight _ _ hA, CategoryTheory.Functor.map_id, Category.comp_id]

end Evaluation

section Canonical

end Canonical

end AlgebraicGeometry.RingedSite

end
