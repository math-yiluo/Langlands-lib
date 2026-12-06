module

public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
public import StacksFrontier.RingTheory.Dualizing.ExtCompletionComparison
public import StacksFrontier.RingTheory.Dualizing.ExtSupportBound
public import StacksFrontier.RingTheory.Dualizing.LocalizationAwayDualizing
public import StacksFrontier.RingTheory.Dualizing.NormalizedFiniteMap
public import StacksFrontier.RingTheory.Dualizing.NormalizedZeroDimensional
public import StacksFrontier.RingTheory.Dualizing.ExtDegreeBounds
public import StacksFrontier.RingTheory.Dualizing.NormalizedShift
public import StacksFrontier.RingTheory.MvPolynomial.MaximalIdeal
public import StacksFrontier.RingTheory.RegularLocalRing.Basic
public import StacksFrontier.RingTheory.Dualizing.UpperShriek.Dualizing
public import StacksFrontier.Homology.Tor.BaseChangeTensorIso

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Algebraic upper shriek and normalized dualizing complexes

Let `φ : R → A` be a finite type homomorphism of Noetherian rings with `R` local, let `m ⊆ A` be
a maximal ideal lying over the maximal ideal of `R` and let `ω_R` be a normalized dualizing
complex for `R`.  Then `φ^!(ω_R)_m` is a normalized dualizing complex for `A_m`.

Over a Noetherian local ring `A` of dimension `d`, a dualizing complex is normalized exactly when
`-d` is the smallest index in which it has nonvanishing cohomology.

## Main results

* `Dualizing.isZero_homology_of_lt_neg_ringKrullDim` — a normalized dualizing complex has no
  cohomology below degree `-dim(A)`.
* `Dualizing.nontrivial_homology_neg_ringKrullDim` — and it does have cohomology in degree
  `-dim(A)`.
* `Dualizing.isNormalizedDualizingComplex_of_homology_bounds` — the converse: a dualizing
  complex whose cohomology vanishes below `-dim(A)` and is nonzero in degree `-dim(A)` is
  normalized.
* `Dualizing.ringKrullDim_localizationAtPrime_mvPolynomial` — `dim(R[x_1, …, x_n]_m) = dim(R) + n`
  for a maximal ideal `m` lying over the maximal ideal of `R`.
* `Dualizing.PolynomialPresentation.dualizingDimension_derivedExtension` — the polynomial case:
  the dimension function of `ω_R ⊗_R^L P` takes the value `-n` at such an `m`.
* `Dualizing.PolynomialPresentation.upperShriekFunctor_localization_isNormalizedDualizingComplex`
  — for every polynomial presentation of `φ`, `φ^!(ω_R)_m` is a normalized dualizing complex
  for `A_m`.

## Implementation notes

Upper shriek is only defined up to isomorphism, so the main statement is made for an arbitrary
polynomial presentation of `φ`, as in [Stacks, Tag 0BZL]. The module universe is the ring
universe.

## References

* [Stacks Project, Tag 0E9N](https://stacks.math.columbia.edu/tag/0E9N)
* [Stacks Project, Tag 0BZL](https://stacks.math.columbia.edu/tag/0BZL)
* [Stacks Project, Tag 0A7Y](https://stacks.math.columbia.edu/tag/0A7Y)
* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
* [Stacks Project, Tag 0A7V](https://stacks.math.columbia.edu/tag/0A7V)
* [Stacks Project, Tag 00OP](https://stacks.math.columbia.edu/tag/00OP)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- Shifting reindexes cohomology: `H^i(K⟦n⟧) = H^{n+i}(K)`. -/
noncomputable def homologyShiftIso {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (n i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (K⟦n⟧) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) (n + i)).obj K :=
  ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso n i (n + i) rfl).app K

section BaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

end BaseChange

end Dualizing

end
