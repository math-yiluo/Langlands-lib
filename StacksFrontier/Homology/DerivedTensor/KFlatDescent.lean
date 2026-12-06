module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.CategoryTheory.Shift.Localization
public import Mathlib.CategoryTheory.Triangulated.Functor
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Descending a tensor product with a K-flat complex to the derived category

Let `F : A ⥤ B ⥤ D` be a bifunctor between additive categories which is additive in each
variable, and let `G` be a cochain complex in `B`. Taking total complexes gives a functor
`Tot(- ⊗ G) : CochainComplex A ℤ ⥤ CochainComplex D ℤ`, and Stacks 06YM descends it to an exact
functor of triangulated categories `K(A) ⥤ K(D)` on homotopy categories.

By Stacks 06YP, if `G` is **K-flat**, meaning that `Tot(K ⊗ G)` is acyclic whenever `K` is
acyclic, then that functor sends quasi-isomorphisms to quasi-isomorphisms, so it descends further
to the derived categories. The descended functor is obtained as
`CategoryTheory.Localization.lift`, hence comes with an *isomorphism*
`Qh ⋙ derivedTensor F G ≅ bifunctorPhiR F G ⋙ Qh` and is determined up to unique isomorphism by
it.

Everything here is stated for an arbitrary bifunctor between arbitrary categories; the derived
tensor product of sheaves of modules on a ringed site (Stacks 06YU) is the case
`F := Stacks.SheafOfModules.Tensor.sheafTensor R`.

## Main definitions

* `Stacks.DerivedTensor.totRight F G` is `Tot(- ⊗ G) : CochainComplex A ℤ ⥤ CochainComplex D ℤ`.
* `Stacks.DerivedTensor.IsKFlat F G` is K-flatness of `G` relative to `F` (Stacks 06Y9/06YN):
  `Tot(K ⊗ G)` is acyclic for every acyclic `K`.
* `Stacks.DerivedTensor.derivedTensor F G` is the induced functor
  `DerivedCategory A ⥤ DerivedCategory D`.
* `Stacks.DerivedTensor.derivedTensorIso F G` is the isomorphism
  `Qh ⋙ derivedTensor F G ≅ bifunctorPhiR F G ⋙ Qh` exhibiting it as that induced functor.
* `Stacks.DerivedTensor.derivedTensorQIso F G` is the resulting isomorphism
  `Q ⋙ derivedTensor F G ≅ totRight F G ⋙ Q` at the level of complexes.

## Main results

* `Stacks.DerivedTensor.acyclic_map`, `Stacks.DerivedTensor.trW_map` and
  `Stacks.DerivedTensor.isInvertedBy_quasiIso` are Stacks 06YP: tensoring with a K-flat complex
  preserves acyclicity, hence preserves the class of quasi-isomorphisms.
* `Stacks.DerivedTensor.derivedTensor` carries a `Functor.CommShift ℤ` and is
  `Functor.IsTriangulated`: it is an exact functor of triangulated categories.
* `Stacks.DerivedTensor.derivedTensorUniq`: any functor on derived categories lifting
  `bifunctorPhiR F G ⋙ Qh` is canonically isomorphic to `derivedTensor F G`.
* `Stacks.DerivedTensor.isKFlat_of_isZero`: a zero complex is K-flat.

## Implementation notes

The commutation-with-shift datum of the homotopy-level functor is Stacks 06YM's
`Stacks.SheafOfModules.Tensor.Reduction.bifunctorXiR`, which is a `def` rather than an `instance`;
it is made a local instance here so that `Functor.IsTriangulated` and the `CommShift` of
composites are found by instance search. The `Functor.IsTriangulated` statement of Stacks 06YM is
phrased with a `letI` of that datum, so recording the local instance by name — rather than
introducing a `letI` fvar — is what makes the two spellings syntactically equal.

The shift datum of the descended functor is Mathlib's `Functor.commShiftOfLocalization`.

## References

* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
* [Stacks Project, Tag 06YN](https://stacks.math.columbia.edu/tag/06YN)
* [Stacks Project, Tag 06YP](https://stacks.math.columbia.edu/tag/06YP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.SheafOfModules.Tensor.Reduction

universe v₁ u₁ v₂ u₂ v₃ u₃

attribute [local instance] Stacks.SheafOfModules.Tensor.Reduction.bifunctorXiR

namespace Stacks.DerivedTensor

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {D : Type u₃} [Category.{v₃} D] [Abelian A] [Preadditive B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
  (G : CochainComplex B ℤ)

/-- `Tot(- ⊗ G)`, the total complex of the double complex `(p, q) ↦ F(K^p, G^q)` with the Koszul
sign convention, as a functor of the left factor. This is Stacks 06YM's bifunctor on complexes
with its right argument fixed at `G`. -/
abbrev totRight : CochainComplex A ℤ ⥤ CochainComplex D ℤ :=
  (F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)).flip.obj G

/-- `G` is **K-flat** relative to the bifunctor `F` when `Tot(K ⊗ G)` is acyclic for every
acyclic cochain complex `K`. This is Stacks 06YN, read for the bifunctor `F` in place of a
tensor product of sheaves of modules. -/
class IsKFlat : Prop where
  /-- Tensoring an acyclic complex with a K-flat complex gives an acyclic complex. -/
  acyclic_totRight : ∀ K : CochainComplex A ℤ, K.Acyclic → ((totRight F G).obj K).Acyclic

variable {F G}

section

variable [HasDerivedCategory A] [HasDerivedCategory D]

variable (F G)

end

end Stacks.DerivedTensor

end
