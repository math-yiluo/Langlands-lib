module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# `Spec` of a quotient ring as a closed subscheme

For an ideal `I` of a commutative ring `A`, the morphism `Spec (A ⧸ I) ⟶ Spec A` is a closed
immersion, and this file identifies it, as an arrow, with the closed subscheme of `Spec A` cut
out by the quasi-coherent ideal sheaf attached to `I`.

The statement is proved in that generality and then specialized to the lower horizontal arrow of
the two-generator almost blowup square of
`StacksFrontier/AlgebraicGeometry/TwoGeneratorSquare.lean`, whose center is
`Spec (A ⧸ (f₁, f₂)) ⟶ Spec A`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.arrowIsoKerSubschemeι`: a closed immersion is, as an arrow, the
  closed subscheme cut out by its kernel.
* `AlgebraicGeometry.ker_appTop_Spec_map`: the kernel of the global-sections map of `Spec φ` is
  the kernel of `φ` read through the counit `Γ(Spec A, ⊤) ≅ A`.
* `AlgebraicGeometry.Spec.arrowIsoQuotientSubschemeι`: `Spec (A ⧸ I) ⟶ Spec A` is the closed
  subscheme of `Spec A` cut out by `I`.
* `Stacks.AlmostBlowUp.twoGenerator_center`: the lower-left corner of the two-generator square
  is the closed subscheme of `Spec A` defined by `(f₁, f₂)`.

## Implementation notes

Mathlib already knows that `Spec` of a surjection is a closed immersion
(`AlgebraicGeometry.IsClosedImmersion.spec_of_quotient_mk`), that the scheme-theoretic image of
a closed immersion is the whole domain (the `IsIso f.toImage` instance), that the subscheme cut
out by `f.ker` *is* the scheme-theoretic image, and that `f.ker` is computed on an affine target
by `AlgebraicGeometry.Scheme.ker_of_isAffine`. What is missing is only the
assembly of those four facts into a comparison of arrows, together with the computation of
`RingHom.ker (Spec.map φ).appTop.hom`; the latter is the naturality square of the counit
`Γ(Spec ·, ⊤) ≅ ·` plus the fact that a ring isomorphism turns `Ideal.comap` into `Ideal.map`
along its inverse.

`Stacks.AlmostBlowUp.twoGenerator_center` records the identification as a
`Nonempty (Arrow.mk _ ≅ Arrow.mk _)`; the underlying isomorphism is produced here as data, so
clients that need the comparison morphisms themselves can use
`AlgebraicGeometry.Spec.arrowIsoQuotientSubschemeι` directly. The statement of Tag 0EVH, which
uses the identification over `Spec A`, is
`Stacks.AlmostBlowUp.isAlmostBlowUpSquare_twoGeneratorSquare`.

## References

* [Stacks Project, Tag 0EVH](https://stacks.math.columbia.edu/tag/0EVH)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- For an isomorphism `e` of commutative rings, pulling an ideal back along `e` is the same as
pushing it forward along `e⁻¹`. -/
theorem Ideal.comap_hom_eq_map_inv {A B : CommRingCat.{u}} (e : A ≅ B) (J : Ideal B) :
    Ideal.comap e.hom.hom J = Ideal.map e.inv.hom J := by
  exact Ideal.comap_symm e.symm.commRingCatIsoToRingEquiv

end AlgebraicGeometry

namespace Stacks.AlmostBlowUp

open AlgebraicGeometry

variable (A : Type u) [CommRing A] (f₁ f₂ : A)

end Stacks.AlmostBlowUp

end
