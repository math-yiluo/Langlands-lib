module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Data.List.TFAE
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
public import StacksFrontier.RingTheory.CohenMacaulay.Defs
public import StacksFrontier.RingTheory.Dualizing.CohenMacaulayCriterion
public import StacksFrontier.RingTheory.Dualizing.CohenMacaulayDuality
public import StacksFrontier.RingTheory.Dualizing.CohenMacaulayRings
public import StacksFrontier.RingTheory.Dualizing.DerivedHomDuality.ExtComparison
public import StacksFrontier.RingTheory.Dualizing.ExtDegreeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cohen--Macaulay local rings and the concentration of a dualizing complex

Let `(A, 𝔪, κ)` be a Noetherian local ring with a normalized dualizing complex `ω_A^\bullet`,
and let `d = dim(A)`. If `A` is Cohen--Macaulay then `H^i(ω_A^\bullet) = 0` for `i ≠ -d`.

This is read off from the module-level criterion
`Dualizing.isCohenMacaulay_iff_ext_concentrated` applied to the regular module: `A` is
Cohen--Macaulay as a module over itself exactly when `Ext^i_A(A, ω_A^\bullet)` is nonzero for at
most one `i`, and `Ext^i_A(A, -)` is the `i`-th cohomology because the regular module placed in
degree zero corepresents `H^0` on the derived category.

## Main results

* `Dualizing.isZero_homology_shift`: if `H^{n+i}(K)` vanishes then so does `H^i(K⟦n⟧)`.
* `Dualizing.isZero_homology_of_iso_single`: a complex isomorphic to a single complex in degree
  `n` has no cohomology away from degree `n`.

## Implementation notes

The dimension of `A` enters as a natural number `d` together with the hypothesis
`ringKrullDim A = d`; such a `d` exists for every Noetherian local ring, so this adds no
assumption.

The criterion `Dualizing.isCohenMacaulay_iff_ext_concentrated` is stated for modules in the
universe `max v u` of the derived category, so it is applied to the universe-lifted regular module
`ULift.{v} A`; depth and the dimension of the support are invariant under the linear equivalence
`ULift.moduleEquiv`.

## References

* [Stacks Project, Tag 0AWS](https://stacks.math.columbia.edu/tag/0AWS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

section ExtFromRegular

variable {A : Type u} [CommRing A]

end ExtFromRegular

section Concentration

variable {A : Type u} [CommRing A]

/-- Shifting moves cohomology: if `H^{n+i}(K)` vanishes then so does `H^i(K⟦n⟧)`. -/
theorem isZero_homology_shift
    (K : DerivedCategory (ModuleCat.{max v u} A)) (n i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) (n + i)).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) n).obj K)) := by
  have h' : IsZero
      (((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).shift (n + i)).obj K) := by
    rwa [DerivedCategory.shift_homologyFunctor]
  have h2 : IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).shift i).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) n).obj K)) :=
    h'.of_iso (((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).shiftIso
      n i (n + i) rfl).app K)
  rwa [DerivedCategory.shift_homologyFunctor] at h2

/-- A single complex has no cohomology away from its degree. -/
theorem isZero_homology_of_iso_single
    (K : DerivedCategory (ModuleCat.{max v u} A)) (n : ℤ) (M : ModuleCat.{max v u} A)
    (h : Nonempty (K ≅ (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) n).obj M))
    (i : ℤ) (hi : i ≠ n) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj K) := by
  obtain ⟨e⟩ := h
  have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) n).obj M)) :=
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) n M i hi).of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{max v u} A) i).app
        ((CochainComplex.singleFunctor (ModuleCat.{max v u} A) n).obj M))
  exact hz.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).mapIso e)

end Concentration

section Main

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

end Main

end Dualizing

end
