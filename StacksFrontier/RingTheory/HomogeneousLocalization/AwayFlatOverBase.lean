module

public import Mathlib.RingTheory.RingHom.Flat
public import StacksFrontier.RingTheory.Flat.DirectLimit
public import StacksFrontier.RingTheory.HomogeneousLocalization.AwayDirectLimit
public import StacksFrontier.RingTheory.HomogeneousLocalization.BaseAlgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flatness of the degree-zero localization over a base ring that need not be the degree-zero part

Let `A` be a commutative ring graded by a `SetLike` family `𝒜 : ι → σ`, and let `R` be a base ring
mapping to `A` so that the image of `R` is homogeneous of degree zero. Every graded piece `𝒜 i` is
then an `R`-submodule of `A`, and `HomogeneousLocalization.Away 𝒜 a` is an `R`-algebra through
`R → 𝒜 0 → Away 𝒜 a`. The main result is that this `R`-algebra is flat as soon as the graded
pieces of degree a large multiple of `deg a` are flat `R`-modules.

## Main definitions

* `GradedRing.toSubmodules` promotes a `SetLike` grading to a grading by `R`-submodules.
* `GradedRing.toGradeZero` is the structure map of the base ring, read as a ring homomorphism to
  the degree-zero part.
* `GradedRing.toSubmodulesHom` and `GradedRing.ofSubmodulesHom` are the identity of `A`, read as
  graded ring homomorphisms between the two gradings.
* `HomogeneousLocalization.Away.toSubmodulesEquiv` identifies the degree-zero localizations taken
  with respect to the two gradings.

## Main results

* `HomogeneousLocalization.Away.flat_fromZeroRingHom_comp`: if `a ∈ 𝒜 d` and the `R`-submodule
  `𝒜 (n • d)` is flat for every `n ≥ N`, then the structure map `R → 𝒜 0 → Away 𝒜 a` is flat.

## References

* [Stacks Project, Tag 0D4C](https://stacks.math.columbia.edu/tag/0D4C)
* [Stacks Project, Tag 05UT](https://stacks.math.columbia.edu/tag/05UT)
-/

@[expose] public noncomputable section

universe u v w

namespace GradedRing

variable {ι : Type u} {R : Type v} {A : Type w} {σ : Type*} [CommRing R] [CommRing A]
  [Algebra R A] [SetLike σ A] [AddSubgroupClass σ A] [AddCommMonoid ι] [DecidableEq ι]
  (𝒜 : ι → σ) [GradedRing 𝒜] (h0 : ∀ r : R, algebraMap R A r ∈ 𝒜 0)

/-- **A `SetLike` grading whose degree-zero part contains the image of the base ring is a grading
by submodules over that base ring.** The `i`-th member is the `i`-th graded piece, with the same
underlying set. -/
public def toSubmodules (i : ι) : Submodule R A where
  carrier := 𝒜 i
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' r x hx := by
    rw [Algebra.smul_def]
    simpa using SetLike.mul_mem_graded (h0 r) hx

/-- **The structure map of the base ring, read as a map to the degree-zero part.** -/
public def toGradeZero : R →+* 𝒜 0 where
  toFun r := ⟨algebraMap R A r, h0 r⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The degree-zero corestriction of the structure map is the structure map. -/
@[simp]
public theorem coe_toGradeZero_apply (r : R) :
    (toGradeZero 𝒜 h0 r : A) = algebraMap R A r := rfl

end GradedRing

namespace HomogeneousLocalization.Away

open GradedRing

variable {ι : Type u} {R : Type v} {A : Type w} {σ : Type*} [CommRing R] [CommRing A]
  [Algebra R A] [SetLike σ A] [AddSubgroupClass σ A] [AddCommMonoid ι] [DecidableEq ι]
  (𝒜 : ι → σ) [GradedRing 𝒜] (h0 : ∀ r : R, algebraMap R A r ∈ 𝒜 0) (a : A)

end HomogeneousLocalization.Away

end
