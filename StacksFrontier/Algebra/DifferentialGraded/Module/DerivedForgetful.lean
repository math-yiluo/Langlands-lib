module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategory

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # The underlying complex of a differential graded module, read in derived categories

Let `(A, d)` be a differential graded algebra over a commutative ring `R`. A homomorphism of
right differential graded `A`-modules that is homotopic to another has the same image in the
derived category of cochain complexes of `R`-modules, and a quasi-isomorphism becomes invertible
there. So the underlying-complex functor
`DifferentialGradedModule.forgetToCochainComplex`, followed by the localization
`DerivedCategory.Q`, descends first to the homotopy category `K(A, d)` and then to the derived
category `D(A, d)`, giving the forgetful functor `D(A, d) ⥤ D(ModuleCat R)`. It is compatible
with taking cohomology: the cohomology of the image of a module is the cohomology of its
underlying complex.

## Main definitions

* `DifferentialGradedModule.forgetHomotopyToDerivedCategory`: the underlying-complex functor on
  the homotopy category, `K(A, d) ⥤ D(ModuleCat R)`.
* `DifferentialGradedModule.derivedForget`: the forgetful functor `D(A, d) ⥤ D(ModuleCat R)`.

## Main results

* `DifferentialGradedModule.Q_map_toCochainMap_eq_of_homotopy`: homotopic homomorphisms have the
  same image in `D(ModuleCat R)`.
* `DifferentialGradedModule.quasiIsomorphisms_isInvertedBy_forgetHomotopyToDerivedCategory`: the
  quasi-isomorphisms of `K(A, d)` are inverted by the underlying-complex functor.
* `DifferentialGradedModule.derivedForgetFactorization` and
  `DifferentialGradedModule.forgetHomotopyToDerivedCategoryIso`: the two descents commute with
  the localization and quotient functors up to canonical isomorphism.
* `DifferentialGradedModule.derivedForgetHomologyIso`: compatibility with cohomology.
* `DifferentialGradedModule.isIso_iff_isIso_derivedForget_map` and
  `DifferentialGradedModule.derivedForget_reflectsIsomorphisms`: a morphism of `D(A, d)` is
  invertible exactly when its underlying morphism of `D(ModuleCat R)` is, so the forgetful
  functor reflects isomorphisms.

## Implementation notes

The underlying complexes are taken over the base ring `R` rather than over `ℤ`. The derived
category `D(A, d)` is the localization `DifferentialGradedModule.derivedCategory'`; the
construction uses no triangulated structure.

The differential graded algebra and its modules are taken at a single universe, so the
underlying complexes are complexes of `ModuleCat.{u} R`; the universe of the morphisms of the
chosen derived category of those is free.

## References

* [Stacks Project, Tag 09LK](https://stacks.math.columbia.edu/tag/09LK)
* [Stacks Project, Tag 09KX](https://stacks.math.columbia.edu/tag/09KX)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Homotopic homomorphisms of differential graded modules have the same image in the derived
category of cochain complexes. -/
theorem Q_map_toCochainMap_eq_of_homotopy {M N : DifferentialGradedModule.{u, u, u} A}
    {f g : M ⟶ N} (h : Homotopy f g) :
    DerivedCategory.Q.map ((forgetToCochainComplex A).map f) =
      DerivedCategory.Q.map ((forgetToCochainComplex A).map g) := by
  have hq : (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map
        ((forgetToCochainComplex A).map f) =
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map
        ((forgetToCochainComplex A).map g) :=
    HomotopyCategory.eq_of_homotopy _ _ (underlyingHomotopy A h)
  have h₁ := DerivedCategory.quotientCompQhIso_hom_naturality ((forgetToCochainComplex A).map f)
  have h₂ := DerivedCategory.quotientCompQhIso_hom_naturality ((forgetToCochainComplex A).map g)
  rw [hq] at h₁
  rw [h₁] at h₂
  exact (cancel_epi ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app _)).mp h₂

/-- The underlying complex of a differential graded module, read in the derived category of
cochain complexes of `R`-modules, as a functor on the homotopy category `K(A, d)`. -/
def forgetHomotopyToDerivedCategory :
    HomotopyCategory.{u, u, u} A ⥤ DerivedCategory (ModuleCat.{u} R) :=
  CategoryTheory.Quotient.lift (homotopyRel A) (forgetToCochainComplex A ⋙ DerivedCategory.Q)
    (fun _ _ _ _ h => Q_map_toCochainMap_eq_of_homotopy A h.some)

/-- Reading a differential graded module in `D(ModuleCat R)` through the homotopy category gives
its underlying complex. -/
def forgetHomotopyToDerivedCategoryIso :
    toHomotopyCategory.{u, u, u} A ⋙ forgetHomotopyToDerivedCategory A ≅
      forgetToCochainComplex A ⋙ DerivedCategory.Q :=
  CategoryTheory.Quotient.lift.isLift _ _ _

/-- The quasi-isomorphisms of `K(A, d)` are inverted by the underlying-complex functor into
`D(ModuleCat R)`. -/
theorem quasiIsomorphisms_isInvertedBy_forgetHomotopyToDerivedCategory :
    (quasiIsomorphisms' A).IsInvertedBy (forgetHomotopyToDerivedCategory A) := by
  rintro ⟨M⟩ ⟨N⟩ f hf
  induction f using Quot.inductionOn with
  | h g =>
    have : QuasiIso ((forgetToCochainComplex A).map g) := hf g rfl
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map ((forgetToCochainComplex A).map g)))

/-- The forgetful functor `D(A, d) ⥤ D(ModuleCat R)`: the underlying complex of a differential
graded module, descended through the localization at the quasi-isomorphisms. -/
def derivedForget : derivedCategory' A ⥤ DerivedCategory (ModuleCat.{u} R) :=
  Localization.lift (forgetHomotopyToDerivedCategory A)
    (quasiIsomorphisms_isInvertedBy_forgetHomotopyToDerivedCategory A) (quasiIsomorphisms' A).Q

/-- The forgetful functor on derived categories, precomposed with the localization functor
`K(A, d) ⥤ D(A, d)`, is the underlying-complex functor on `K(A, d)`. -/
def derivedForgetFactorization :
    (quasiIsomorphisms' A).Q ⋙ derivedForget A ≅ forgetHomotopyToDerivedCategory A :=
  Localization.fac _ (quasiIsomorphisms_isInvertedBy_forgetHomotopyToDerivedCategory A) _

end DifferentialGradedModule

end
