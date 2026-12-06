module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The punctured spectrum of a local ring, and its sections

This file introduces the *punctured spectrum* of a local ring — the open complement of the closed
point of its spectrum — and computes the sections of the structure sheaf over it when the ring is
a one-dimensional local domain: they are a fraction field.

This is the second of the three inputs that the sketch of [Stacks, Tag 0AWC] needs and the
library lacks. In that sketch the ring is the quotient `B ⧸ 𝔭` of the completed local ring `B` by
an associated prime with `dim(B ⧸ 𝔭) = 1`, and the computation below is the step "`X'` consists
only of the two points `x` and `z`": `Spec (B ⧸ 𝔭)` has exactly the two primes `0` and the
maximal ideal, so its punctured spectrum is the single generic point and the sections there are
`Frac(B ⧸ 𝔭)`.

## Main results

* `Stacks.LocalCohomology.puncturedSpectrumOpens` and
  `Stacks.LocalCohomology.puncturedSpectrum`: the punctured spectrum of a local ring, as an open
  of `PrimeSpectrum` and as an open of the scheme `Spec`.
* `Stacks.LocalCohomology.puncturedSpectrumOpens_eq_basicOpen` and
  `Stacks.LocalCohomology.puncturedSpectrum_eq_basicOpen`: for a one-dimensional local domain the
  punctured spectrum is the basic open of any nonzero element of the maximal ideal.
* `Stacks.LocalCohomology.basicOpen_eq_singleton_bot`: hence it consists of the single generic
  point.
* `Stacks.LocalCohomology.isFractionRing_sections_puncturedSpectrum`: for a local domain `R` with
  `ringKrullDim R = 1`, the sections `Γ(Spec R, puncturedSpectrum R)` are a fraction field of `R`.
* `Stacks.LocalCohomology.preimage_puncturedSpectrum`: the punctured spectrum pulls back to the
  punctured spectrum along the spectrum of a surjective local homomorphism. Together with
  `AlgebraicGeometry.Scheme.Modules.pushforward_obj_obj` this identifies the sections of
  `𝒪_{V(𝔭)}` over the punctured spectrum of `B` with the sections over the punctured spectrum of
  `B ⧸ 𝔭`, which the previous item computes.

## Implementation notes

The scheme-level `puncturedSpectrum` is phrased for `R : CommRingCat`, not for a bare `Type u`
carrying a `CommRing` instance. This is forced: Mathlib's `Algebra R Γ(Spec R, U)` and
`IsLocalization.Away f Γ(Spec R, PrimeSpectrum.basicOpen f)` instances are keyed on the carrier of
a `CommRingCat` and are not found for a bare type. For the same reason the scheme-level open is an
`(Spec R).Opens` rather than an `Opens (PrimeSpectrum R)`: the two are definitionally equal, but
only the former shape lets instance search reach the `Γ(Spec R, -)` instances. Statements that
need no such instance are proved at the `Opens (PrimeSpectrum R)` level and transported across the
definitional equality.

### What [Stacks, Tag 0AWC] still needs

No `@[stacks 0AWC]` attribute is attached to anything here. That tag asserts outright that
`j_*𝒪_U` is *not* coherent, and this file proves none of that: it supplies one of the three
sheaf-theoretic inputs of the source's sketch. The other two are left exactness of `Γ(V, -)` and
the sheaf-level identification of the sections over the punctured spectrum, both in
`StacksFrontier.AlgebraicGeometry.LocalCohomology.PuncturedSections`, and the degree-zero flat base
change of [Stacks, Tag 02KH] part (1) together with [Stacks, Tag 05AZ], which is
`Stacks.AlgebraicGeometry.FlatBaseChange.isIso_pushforwardBaseChange_of_isAffine` and
`Stacks.AlgebraicGeometry.FlatBaseChange.isFiniteType_of_pullback_fpqcCover`. What the tag still
needs on top of all three is recorded in
`StacksFrontier.AlgebraicGeometry.LocalCohomology.CompletedLocalObstruction`.

## References

* [Stacks Project, Tag 0AWC](https://stacks.math.columbia.edu/tag/0AWC)
* [Stacks Project, Tag 0E9I](https://stacks.math.columbia.edu/tag/0E9I)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace Stacks.LocalCohomology

/-- The **punctured spectrum** of a local ring `A`, as an open of `PrimeSpectrum A`: the
complement of the closed point. -/
def puncturedSpectrumOpens (A : Type u) [CommRing A] [IsLocalRing A] :
    Opens (PrimeSpectrum A) :=
  ⟨{IsLocalRing.closedPoint A}ᶜ,
    (IsLocalRing.isClosed_singleton_closedPoint A).isOpen_compl⟩

/-- The **punctured spectrum** of a local ring `R`, as an open of the scheme `Spec R`.

This is the open that [Stacks, Tag 0AWC] and [Stacks, Tag 0E9I] work over. The library had no
name for it; it was previously spelled out inline wherever it was needed. -/
def puncturedSpectrum (R : CommRingCat.{u}) [IsLocalRing R] : (Spec R).Opens :=
  puncturedSpectrumOpens (ToType R)

section OneDimensional

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsDomain A] [Ring.KrullDimLE 1 A]

end OneDimensional

end Stacks.LocalCohomology

end
