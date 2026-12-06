module

public import Mathlib.CategoryTheory.Abelian.Basic
public import StacksFrontier.Homology.KFlat.BifunctorBoundedAbove

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A bifunctor against a second factor concentrated in degree zero

Let `F : A ⥤ B ⥤ D` be a bifunctor, additive in each variable, between abelian categories, and
let `K` be a cochain complex of objects of `A`. Applying `F` to `K` and to an object `M` of `B`
placed in degree `0` gives a double complex concentrated in the row `0`, so its total complex
is the termwise complex `p ↦ F(K^p, M)`, which is
`CochainComplex.KFlatBifunctor.rowComplex F K M`. This file records that identification and the
support bound it gives: `Tot(F(K, M[0]))` has no cohomology in a degree where `K` vanishes.

The statements are about an arbitrary bifunctor between abelian categories, so they serve the
tensor product of sheaves of modules on a ringed space and on a ringed site alike.

## Main definitions

* `CochainComplex.KFlatBifunctor.totalSingleIso`: `Tot(F(K, M[0])) ≅ (p ↦ F(K^p, M))`.

## Main results

* `CochainComplex.KFlatBifunctor.isZero_obj_obj_of_isZero`: an additive bifunctor kills a zero
  object in its first variable.
* `CochainComplex.KFlatBifunctor.isZero_homology_mapBifunctor_single`: the support bound on the
  total complex.

## Implementation notes

The double complex attached to `K` and `M[0]` is concentrated in the row `0`, where it is the
termwise complex, by the single-row comparison
`CochainComplex.KFlatBifunctor.mapBifunctorSingleIso`; the total complex of a double complex
concentrated in the row `0` is the shift by `-0` of that row, by
`StacksDraft.TotalSingleRow.totalSingleRowUnit`; and that shift is undone by
`CategoryTheory.shiftFunctorZero'`. No comparison of the degree-`n` term of a total complex with
a value of the bifunctor is built by hand.

The `IsIso` of `totalSingleRowUnit` is passed positionally to `asIso`, because an instance
supplied by `letI` is not seated for a term-mode application and the search does not terminate.

## References

* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive]

omit [Abelian B] in
/-- **An additive bifunctor kills a zero object in its first variable.** `F(0, -)` is the zero
functor, because `𝟙 (F(0)) = F(𝟙 0) = F(0) = 0`, and the zero natural transformation has zero
components. -/
theorem isZero_obj_obj_of_isZero {Z : A} (hZ : IsZero Z) (M : B) :
    IsZero ((F.obj Z).obj M) := by
  have hFZ : IsZero (F.obj Z) := by
    rw [IsZero.iff_id_eq_zero, ← F.map_id, hZ.eq_of_src (𝟙 Z) 0, F.map_zero]
  rw [IsZero.iff_id_eq_zero]
  exact NatTrans.congr_app ((IsZero.iff_id_eq_zero _).1 hFZ) M

variable [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- **A second factor concentrated in degree zero makes the total complex the termwise one.**
`Tot(F(K, M[0]))` is the complex `p ↦ F(K^p, M)`. -/
def totalSingleIso (K : CochainComplex A ℤ) (M : B) :
    HomologicalComplex.mapBifunctor K
        ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj M) F (ComplexShape.up ℤ) ≅
      rowComplex F K M :=
  let e := mapBifunctorSingleIso F K M 0
  let _hT : (StacksDraft.TotalSingleRow.singleRow
      (rowComplex F K M) 0).HasTotal (ComplexShape.up ℤ) :=
    HomologicalComplex₂.hasTotal_of_iso e _
  HomologicalComplex₂.total.mapIso e (ComplexShape.up ℤ) ≪≫
    (@asIso _ _ _ _ (StacksDraft.TotalSingleRow.totalSingleRowUnit
        (rowComplex F K M) 0)
      (StacksDraft.TotalSingleRow.isIso_totalSingleRowUnit
        (rowComplex F K M) 0)).symm ≪≫
    (CategoryTheory.shiftFunctorZero' (CochainComplex D ℤ) (-0 : ℤ) neg_zero).app
      (rowComplex F K M)

/-- **The support bound on a total complex.** If the degree-`i` term of `K` is a zero object
then `Tot(F(K, M[0]))` has no cohomology in degree `i`. The total complex is the termwise
complex `p ↦ F(K^p, M)` by `totalSingleIso`, whose degree-`i` term is `F(K^i, M)`, a zero
object by `isZero_obj_obj_of_isZero`. -/
theorem isZero_homology_mapBifunctor_single (K : CochainComplex A ℤ) (M : B) (i : ℤ)
    (hK : IsZero (K.X i)) :
    IsZero ((HomologicalComplex.mapBifunctor K
      ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj M) F
      (ComplexShape.up ℤ)).homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    ((isZero_obj_obj_of_isZero F hK M).of_iso
      ((HomologicalComplex.eval D (ComplexShape.up ℤ) i).mapIso (totalSingleIso F K M)))

end CochainComplex.KFlatBifunctor

end
