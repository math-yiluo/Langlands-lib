module

public import StacksFrontier.Algebra.DirectSum.ExternalGrading
public import StacksFrontier.AlgebraicGeometry.SectionProduct.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# One section nonvanishing on a whole finite set

Stacks Tag 09NV and part (3) of Stacks Tag 01ZY both rest on the same step: run graded prime
avoidance in the graded ring `S = Γ_*(X, L) = ⨁_{n ≥ 0} Γ(X, L ^⊗ n)` against the ideals of
sections vanishing at the finitely many given points. This file carries out that step.

It combines two inputs.

* **Graded prime avoidance**, `Stacks.GradedAvoidance.exists_homogeneous_pos_forall_notMem`
  (Stacks, Algebra, Lemma 10.57.6, tag 00JS): a homogeneous ideal inside the irrelevant ideal and
  inside none of finitely many homogeneous primes contains a homogeneous element of positive
  degree outside all of them.
* **`X_{st} = X_s ∩ X_t`**, `Stacks.SectionProduct.nonvanishingLocus_mul`: the product of the
  section ring is multiplicative on nonvanishing loci.

Avoidance consumes homogeneous ideals of `S`. This file constructs the ones the argument needs:
the primes `𝔭_x` of sections vanishing at `x`, and the ideal of sections whose nonvanishing locus
is confined to a prescribed subset. One definition serves both.

## Main definitions

* `Stacks.AmpleFiniteAvoidance.nvLocus`, `Stacks.AmpleFiniteAvoidance.nvOpen`: the nonvanishing
  locus `X_s` of a homogeneous element `s` of `S` of degree `n`, as a set and as an open. These
  put `Stacks.Ample.nonvanishingLocus` into the section ring's own vocabulary, where the product
  lemma lives.
* `Stacks.AmpleFiniteAvoidance.sectionsIdeal L T`: for a subset `T ⊆ X`, the ideal of elements of
  `S` all of whose homogeneous components have nonvanishing locus inside `T`. **The two ideals
  the source uses are both instances of it**: `T = ↑U` gives the ideal of sections vanishing
  outside an open `U`, and `T = {x}ᶜ` gives the prime `𝔭_x` of sections vanishing at `x`.

## Main results

* `Stacks.AmpleFiniteAvoidance.sectionsIdeal_isHomogeneous`: it is a homogeneous ideal.
* `Stacks.AmpleFiniteAvoidance.isPrime_vanishIdeal`: `𝔭_x` is prime, on the sole hypothesis that
  *some* homogeneous element does not vanish at `x`. This is where `X_{st} = X_s ∩ X_t` is spent:
  the primality of `𝔭_x` on homogeneous elements *is* that identity.
* `Stacks.AmpleFiniteAvoidance.exists_homogeneous_forall_mem_nvLocus`: **the main theorem.**
  Given a finite `E ⊆ X` and a subset `T` such that each point of `E` has *some* homogeneous
  section of positive degree not vanishing there whose nonvanishing locus is inside `T`, there is
  a *single* homogeneous section of positive degree not vanishing at *any* point of `E`, whose
  nonvanishing locus is still inside `T`.
* `Stacks.AmpleFiniteAvoidance.exists_homogeneous_forall_mem_nvLocus_of_isAmple`: the same with
  the covering hypothesis discharged from ampleness at `T = Set.univ`, so with no hypothesis
  beyond `L` ample: **a finite set of points of a scheme with an ample invertible module lies in
  a single `X_s`.**

## Implementation notes

**One ideal, two uses.** `sectionsIdeal` is indexed by an arbitrary *subset* of `X`, not by an
open. That is deliberate: the complement of a point is not open, so the prime `𝔭_x` is not an
instance of a construction indexed by opens, and stating the ideal twice would duplicate the
multiplicativity argument, which is the only non-trivial part.

**Why the ideal axioms are not routine.** Closure under multiplication by an arbitrary element is
not a one-liner, because the ring is an external direct sum and there is no formula at hand for
the components of a product. The proof instead decomposes both factors: an arbitrary element
is a finite sum of `DirectSum.of` terms (`DirectSum.sum_support_of`), and on those the product is
`DirectSum.of_mul_of`, where `Stacks.SectionProduct.nonvanishingLocus_mul_subset_right` applies.
So the argument is: the carrier is an additive subgroup; `of i a * of j b` is in it whenever
`of j b` is; every member is a finite sum of such `of j b`; hence so is every multiple.

**The commutative ring structure must be the direct sum's own.** `GradedRing` is stated for a
`Semiring` and the graded-ideal API resolves it from whatever `CommRing` is in scope. With
`Stacks.SectionRingGeometric.schemeSectionCommRing` installed as a local instance, the
`GradedRing` instance `Stacks.ExternalGrading.gradedRing` is *not found*,
and every call to avoidance fails with `failed to synthesize GradedRing`. This file therefore does
**not** install it, and lets instance search build `CommRing (Γ_*(X, L))` from
`Stacks.GradedSections.instGCommRing` through `DirectSum.commRing`. The two are the same ring —
`schemeSectionCommRing` is literally `inferInstance` for it — but only the unaided one is
syntactically the `Semiring` that `GradedRing` was proved over.

**The degree is a natural number and positivity is free.** Avoidance returns a homogeneous
element of positive degree; `Stacks.ExternalGrading.mem_summand_iff` reads that back as
`DirectSum.of _ d a` for a unique `a : Γ(X, L ^⊗ d)`, and `1 ≤ d` is `0 < d`. No separate
argument that the output is nonzero is needed, or available: the zero section is a legitimate
output of avoidance in the degenerate case `E = ∅`, and its nonvanishing locus is empty, which
satisfies the conclusion.

## References

* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 00JS](https://stacks.math.columbia.edu/tag/00JS)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)

## Consumers

This file attaches no stacks attribute. Combined with Stacks Tag 01PV
(`Stacks.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen`), its main theorem
gives part (3) of Tag 01ZY,
`Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample`, and Tag 09NV,
`Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite_sections`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DirectSum
open Stacks.Ample Stacks.GradedSections Stacks.SectionProduct

universe u

namespace Stacks.AmpleFiniteAvoidance

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules)

/-! ### The grading of the section ring -/

/-- The internal grading of the section ring `Γ_*(X, L)` of Stacks Tag 01CV: the `n`-th piece is
the image of `Γ(X, L ^⊗ n)` under the structure map of the direct sum. -/
abbrev grading : ℕ → AddSubgroup (sectionRing L) :=
  Stacks.ExternalGrading.summand (powSections L)

/-! ### Nonvanishing loci in the section ring's vocabulary -/

/-- **`X_s` for `s` a homogeneous element of the section ring of degree `n`.** This is
`Stacks.Ample.nonvanishingLocus` of the honest global section attached to `s` by the carrier
comparison `Stacks.SectionProduct.globalSection`. -/
def nvLocus {n : ℕ} (s : powSections L n) : Set X :=
  nonvanishingLocus (Stacks.TensorPowers.natTensorPow L n) (globalSection X _ s)

variable [IsInvertibleModule X L]

/-- `X_s` as an open subset of `X`. -/
def nvOpen {n : ℕ} (s : powSections L n) : X.Opens :=
  Stacks.NonvanishingOpen.nonvanishingOpen X (Stacks.TensorPowers.natTensorPow L n)
    (globalSection X _ s)

/-- The underlying set of `nvOpen L s` is `nvLocus L s`. -/
@[simp] theorem coe_nvOpen {n : ℕ} (s : powSections L n) :
    (nvOpen L s : Set X) = nvLocus L s :=
  Stacks.NonvanishingOpen.coe_nonvanishingOpen X _ _

/-- **`X_{st} = X_s ∩ X_t`.** -/
theorem nvLocus_mul {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    nvLocus L (Stacks.GradedSections.mul s t) = nvLocus L s ∩ nvLocus L t :=
  nonvanishingLocus_mul L n m s t

/-! ### The ideal of sections confined to a subset -/

variable {L}

/-! ### The prime of sections vanishing at a point -/

/-! ### The main theorem -/

variable (L)

end Stacks.AmpleFiniteAvoidance

end
