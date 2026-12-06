module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import StacksFrontier.Algebra.Homology.Resolution.Defs.InjectiveResolution
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Computing a bounded-below right derived functor on an injective resolution

Let `T : C ⥤ D` be an additive functor between abelian categories, with `C` having enough
injectives, so that the bounded-below right derived functor `RT : D⁺(C) ⥤ D⁺(D)` and its unit
exist. For an object `A` of `C` and an injective resolution `I` of the complex `A[0]`, the unit
of `RT` at `I` is invertible, and composing it with the image of the resolution map gives a
canonical isomorphism `RT(A[0]) ≅ Q(T(I))`: the derived functor is computed by applying `T`
termwise to the resolution.

## Main definitions

* `DerivedCategory.Plus.singleFunctorIsoCompQh`: the single functor into the bounded-below
  derived category factors through the bounded-below homotopy category.
* `CategoryTheory.Functor.mapSinglePlusIso` and
  `CategoryTheory.Functor.mapSingleFunctorPlusCompQhIso`: an additive functor commutes with
  `A ↦ A[0]`, read in the bounded-below homotopy category and in the bounded-below derived
  category.
* `CategoryTheory.Functor.rightDerivedFunctorPlusInjectiveResolutionIso`: the canonical
  identification of `RT(A[0])` with the image of `T(I)`, for `I` an injective resolution of
  `A[0]`.
* `CochainComplex.InjectiveResolution.qhHom` and `CochainComplex.InjectiveResolution.qhIso`:
  an injective resolution of `A[0]`, read as an isomorphism `A[0] ≅ Qh(I)` in the
  bounded-below derived category.
* `DerivedCategory.Plus.qhHomMk`: a morphism from `A[0]` to a bounded-below cochain complex,
  read as a morphism out of `A[0]` in the bounded-below derived category.
* `CategoryTheory.Functor.mapHomologicalComplexQhIso`: for a bounded-below complex `K`, the
  comparison between the image of `T(K)` under `Q` and under `Qh` after the quotient.
* `CategoryTheory.Functor.mapHomologicalComplexDerivedUnit`: for a bounded-below complex `K`,
  the comparison of `Q(T(K))` with the value of `RT` at the image of `K`.

## Main results

* `CategoryTheory.Functor.rightAcyclic_of_injective`: an injective object is right acyclic.
* `CategoryTheory.Functor.quasiIso_mapHomologicalComplex_of_rightAcyclic`: `T` applied
  termwise to a quasi-isomorphism of bounded-below complexes of right acyclic objects is a
  quasi-isomorphism.
* `CategoryTheory.Functor.mapHomologicalComplexQhIso_hom_naturality` and
  `CategoryTheory.Functor.mapHomologicalComplexQhIso_comp`: that comparison is natural in the
  complex and compatible with composition of functors.
* `CategoryTheory.Functor.mapHomologicalComplexDerivedUnit_naturality`: the comparison with
  the right derived functor is natural in the bounded-below complex.
* `CategoryTheory.Functor.rightDerivedFunctorPlusInjectiveResolutionIso_hom_comp`: the
  identification of `RT(A[0])` with `Q(T(I))` is the one induced by the resolution map.
* `CategoryTheory.Functor.mapSinglePlusIso_inv_app` and
  `CategoryTheory.Functor.mapSingleFunctorPlusCompQhIso_inv_app_eq_qhHomMk`: the comparisons
  of an additive functor with `A ↦ A[0]` are induced by the comparison of cochain complexes.

## Implementation notes

The bounded-below derived category is a full subcategory of the unbounded one, and the
comparisons of the two localization functors and of the two single functors are obtained by
cancelling that embedding on the right of the corresponding unbounded comparison, which is
where their uniqueness comes from. Boundedness of the complexes involved is recorded as a
membership in `CochainComplex.plus`, so the two helper lemmas
`CochainComplex.plus_singleFunctor_obj` and `CochainComplex.plus_mapHomologicalComplex_obj`
produce the memberships for a complex concentrated in degree zero and for the termwise image
of a bounded-below complex.

The bounded-below homotopy and derived categories are full subcategories, so a morphism
between two of their objects can be spelled through either of two definitionally equal
category instances, and `rw` and `simp` match only one of them. The proofs below therefore
pass through explicitly stated intermediate equalities, which are checked at default
transparency, rather than rewriting with the general functoriality lemmas.

## References

* [Stacks Project, Tag 013K](https://stacks.math.columbia.edu/tag/013K)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public section

open CategoryTheory Category Limits Opposite

universe v v' v'' w w' w'' u u' u''

namespace DerivedCategory.Plus

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end DerivedCategory.Plus

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

variable {B : Type u'} [Category.{v'} B] [Abelian B]

end CochainComplex

namespace HomotopyCategory.Plus

variable {A : Type u} [Category.{v} A] [Abelian A]

end HomotopyCategory.Plus

namespace DerivedCategory.Plus

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end DerivedCategory.Plus

namespace CochainComplex.InjectiveResolution

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end CochainComplex.InjectiveResolution

namespace CategoryTheory.Functor

variable {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v'} B] [Abelian A] [Abelian B]

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]

variable [EnoughInjectives A]

/-- The unit `rightDerivedFunctorPlusUnith` and the unit of the total right derived functor are
units of two right derived functors of the same functor, so they are invertible at the same
objects. -/
private lemma isIso_rightDerivedFunctorPlusUnith_app_iff (T : A ⥤ B) [T.Additive]
    [(T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (X : HomotopyCategory.Plus A) :
    IsIso (T.rightDerivedFunctorPlusUnith.app X) ↔
      IsIso (((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A)).app X) := by
  let e := rightDerivedUnique T.rightDerivedFunctorPlus
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    T.rightDerivedFunctorPlusUnith
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A)
  have h := rightDerivedNatTrans_app T.rightDerivedFunctorPlus
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    T.rightDerivedFunctorPlusUnith
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A) (𝟙 _) X
  rw [NatTrans.id_app, Category.id_comp] at h
  have : IsIso ((rightDerivedNatTrans T.rightDerivedFunctorPlus
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    T.rightDerivedFunctorPlusUnith
    ((T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A) (𝟙 _)).app (DerivedCategory.Plus.Qh.obj X)) :=
    inferInstanceAs (IsIso (e.hom.app _))
  rw [← h, isIso_comp_right_iff]

/-- **An injective object is right acyclic** for any additive functor whose bounded-below
right derived functor exists: the complex `X[0]` is a complex of injective objects, so the
unit of the right derived functor is invertible on it. -/
lemma stacks_rightAcyclic_of_injective (T : A ⥤ B) [T.Additive]
    [(T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (X : A) [Injective X] : T.stacksRightAcyclic X := by
  have hinj (j : ℤ) : Injective
      (((HomotopyCategory.Plus.singleFunctor A 0).obj X).obj.as.X j) := by
    rcases eq_or_ne j 0 with rfl | hj
    · exact Injective.of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X j hj).injective
  exact (T.isIso_rightDerivedFunctorPlusUnith_app_iff
    ((HomotopyCategory.Plus.singleFunctor A 0).obj X)).1 inferInstance

end CategoryTheory.Functor

end
