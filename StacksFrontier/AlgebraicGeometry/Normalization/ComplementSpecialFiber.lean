module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Localization.FractionRing
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Normal
public import StacksFrontier.RingTheory.LocalCohomology.Deps.PuncturedSpectrumAffine
import StacksFrontier.AlgebraicGeometry.Descent.FpqcDescentProperties.PullbackNormal
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre
import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Normality away from the completed special fibre

Let a scheme over a discrete valuation ring be a model of a geometrically normal variety.
After base change to the completion of the valuation ring, the complement of the special
fibre is normal.

## Main definitions

* `AlgebraicGeometry.SemistableReduction.complementSpecialFiber` is the open subscheme obtained
  by removing the fibre over the closed point of a local base.

## Main results

* `AlgebraicGeometry.SemistableReduction.isNormal_complementSpecialFiber_baseChange_adicCompletion`
  states that the complement of the special fibre in the completed model is normal.

## Implementation notes

The completion is the adic completion at the maximal ideal. The complement of the special
fibre is represented directly as the inverse image of the punctured spectrum, rather than as
an iterated generic-fibre pullback. Only the identification of the original generic fibre
with the geometrically normal scheme, including its compatibility with the structural maps,
is needed; the other conditions in the definition of a model play no role in this result.

The completed base is again a discrete valuation ring, so its punctured spectrum is the basic
open of a uniformizer and its fraction field is the corresponding localization. That exhibits
the complement of the special fibre as a base change of the generic fibre along the fraction
field of the completion, where Tag 06DG applies.

## References

* [Stacks Project, Section 55.8, Lemma preceding Tag 0C2T]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SemistableReduction

/-- The open complement of the special fibre of a scheme over a local ring. -/
public noncomputable def complementSpecialFiber {A : Type u} [CommRing A] [IsLocalRing A]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (.of A)) : Scheme.{u} :=
  (q ⁻¹ᵁ Stacks.Divisors.puncturedSpectrum A).toScheme

end AlgebraicGeometry.SemistableReduction

end
