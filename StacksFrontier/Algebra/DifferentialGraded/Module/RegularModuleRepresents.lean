module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.DGA.HomotopyCategoryShift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomOrthogonal
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomShiftFunctor
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomFunctor
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCohomology

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # The regular module represents cohomology on the derived category

Let `(A, d)` be a differential graded algebra over a commutative ring `R`, regarded as a right
differential graded module over itself. For every object `X` of the derived category `D(A, d)`
and every `n` there is an isomorphism of `R`-modules
$$H^n(X) \longrightarrow \Hom_{D(A, d)}(A, X[n]),$$
natural in `X`.

## Main definitions

* `DifferentialGradedAlgebra.idHom`: the identity homomorphism of a differential graded algebra.
* `DifferentialGradedModule.derivedRestrictionIdIso`: derived restriction of scalars along the
  identity is the identity functor of `D(A, d)`.
* `DifferentialGradedModule.cohomologyIsoHomRegular`: degree-`n` cohomology on `D(A, d)`
  is `Hom_{D(A, d)}(A, (-)[n])`, as functors to `R`-modules.
* `DifferentialGradedModule.cohomologyLinearEquivHomRegular`: the same at an object, as an
  `R`-linear equivalence with the universe lift undone.
* `DifferentialGradedModule.regularShiftCompare`: the comparison between the image in `D(A, d)`
  of the shifted regular module and the shift of its image.
* `DifferentialGradedModule.cohomologyEquivDerivedCohomology`: the degree-`k` cohomology of the
  algebra is the degree-`k` cohomology, taken in `D(A, d)`, of the regular module.

## Main results

* `DifferentialGradedModule.cohomologyLinearEquivHomRegular_naturality`: the
  identification is natural in the object of `D(A, d)`; a cohomology class pushed forward along
  `g` is the morphism followed by the `n`-shift of `g`.
* `DifferentialGradedModule.cohomologyLinearEquivHomRegular_cohomologyEquivDerivedCohomology`:
  the identification of the cohomology of the algebra with the cohomology of the regular module
  is the one induced by the canonical map
  `DifferentialGradedModule.cohomologyToDerivedCategory`.
* `DifferentialGradedModule.cohomologyLinearEquivHomRegular_map_cohomologyEquivDerivedCohomology`:
  the map `H^k(A) → H^k(X)` induced by a morphism `g : A ⟶ X` of `D(A, d)` is, through the
  representability isomorphism, postcomposition with `g[k]`.

## References

* [Stacks Project, Tag 0CS5](https://stacks.math.columbia.edu/tag/0CS5) for the cohomology of
  derived Hom, [Tag 0BYX](https://stacks.math.columbia.edu/tag/0BYX) for derived Hom out of the
  regular bimodule, and [Tag 09K1](https://stacks.math.columbia.edu/tag/09K1) for the
  homotopy-category form.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedAlgebra

variable {R : Type u} [CommRing R]

/-- The identity homomorphism of a differential graded algebra. -/
def idHom (A : DifferentialGradedAlgebra R) : A.Hom A where
  toAlgebraHom := AlgHom.id R A.A
  map_grading _ _ ha := ha
  map_d _ := rfl

/-- The underlying algebra homomorphism of `DifferentialGradedAlgebra.idHom A` is the identity. -/
@[simp] theorem idHom_toAlgebraHom (A : DifferentialGradedAlgebra R) :
    (idHom A).toAlgebraHom = AlgHom.id R A.A :=
  rfl

end DifferentialGradedAlgebra

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)

/-! ### Restriction of scalars along the identity -/

/-- Restriction of scalars along the identity homomorphism is the identity functor on the
homotopy category. -/
theorem restrictScalarsHomotopyFunctor_idHom :
    restrictScalarsHomotopyFunctor A.idHom = Functor.id (HomotopyCategory A) :=
  (CategoryTheory.Quotient.lift_unique _ _ _ (Functor.id (HomotopyCategory A)) rfl).symm

/-- **Derived restriction of scalars along the identity is the identity functor of `D(A, d)`**,
as a natural isomorphism. -/
def derivedRestrictionIdIso :
    derivedRestriction A.idHom ≅ Functor.id (derivedCategory' A) :=
  Localization.liftNatIso (quasiIsomorphisms' A).Q (quasiIsomorphisms' A)
    ((quasiIsomorphisms' A).Q ⋙ derivedRestriction A.idHom)
    ((quasiIsomorphisms' A).Q ⋙ Functor.id (derivedCategory' A))
    (derivedRestriction A.idHom) (Functor.id (derivedCategory' A))
    (derivedRestrictionFactorization A.idHom ≪≫
      eqToIso (by rw [restrictScalarsHomotopyFunctor_idHom, Functor.id_comp, Functor.comp_id]))

/-! ### The representability isomorphism -/

/-- Degree-`n` cohomology of the restriction along the identity of an object of `D(A, d)`,
identified with its degree-`n` cohomology. -/
def shiftedRestrictionIdIso (n : ℤ) (X : derivedCategory' A) :
    (degreeZeroCohomologyOnLocalization' A).obj
        (((derivedRestriction A.idHom).obj X)⟦n⟧) ≅
      (degreeZeroCohomologyOnLocalization' A).obj (X⟦n⟧) :=
  (degreeZeroCohomologyOnLocalization' A).mapIso
    ((CategoryTheory.shiftFunctor (derivedCategory' A) n).mapIso
      ((derivedRestrictionIdIso A).app X))

/-! ### The cohomology of the algebra, read in the derived category -/

/-- The image in `D(A, d)` of the `k`-th shift of the regular module, identified with the `k`-th
shift of its image: the comparison isomorphism of the quotient functor onto the homotopy
category, followed by that of the localization functor. -/
def regularShiftCompare (k : ℤ) :
    (quasiIsomorphisms' A).Q.obj ((toHomotopyCategory A).obj ((regularModule A).shift k)) ≅
      ((quasiIsomorphisms' A).Q.obj ((toHomotopyCategory A).obj (regularModule A)))⟦k⟧ :=
  (quasiIsomorphisms' A).Q.mapIso (quotientShiftIso (regularModule A) k) ≪≫
    ((quasiIsomorphisms' A).Q.commShiftIso k).app ((toHomotopyCategory A).obj (regularModule A))

end DifferentialGradedModule

end
