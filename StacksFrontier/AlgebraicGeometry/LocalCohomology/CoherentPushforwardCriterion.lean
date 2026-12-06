module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
public import StacksFrontier.RingTheory.Depth.Criteria
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The dimension bound at a non-generic point of an integral scheme

Let `Z` be an integral locally Noetherian scheme and let `w` be a point of `Z` other than its
generic point. Write `A = 𝒪_{Z,w}` and `Â` for the completion of `A` at its maximal ideal. This
file proves that every associated component of `Â` has dimension at least one:
`dim(Â/𝔭) ≥ 1` for every associated prime `𝔭` of `Â`. Consequently such a component has
dimension exactly one as soon as it does not have dimension at least two.

The argument is purely local: `w` is not the generic point, so `A` has Krull dimension at least
one, hence is not a field; a nonzero element of its maximal ideal is then a regular element
because `A` is a domain, so `A` has depth at least one; depth is unchanged by completion
([Stacks, Tag 07NW]) and is bounded by `dim(Â/𝔭)` at an associated prime
([Stacks, Tag 0BK4]).

## Main results

* `Stacks.LocalCohomology.one_le_depth_of_isSMulRegular`: a finite nontrivial module over a
  local ring on which some element of the maximal ideal acts regularly has depth at least one.
* `Stacks.LocalCohomology.one_le_depth_of_maximalIdeal_ne_bot`: a Noetherian local domain which
  is not a field has depth at least one.
* `Stacks.LocalCohomology.one_le_ringKrullDim_quotient_adicCompletion`: at an associated prime
  of the completion, `dim(Â/𝔭)` is bounded below by the depth of `A`.
* `Stacks.LocalCohomology.one_le_ringKrullDim_stalk_of_ne_genericPoint`: the local ring of an
  integral scheme at a non-generic point has Krull dimension at least one.
* `Stacks.LocalCohomology.one_le_ringKrullDim_quotient_adicCompletion_stalk`: the dimension
  bound at a non-generic point of an integral locally Noetherian scheme.
* `Stacks.LocalCohomology.ringKrullDim_quotient_adicCompletion_stalk_eq_one`: an associated
  component of the completed local ring at a non-generic point which fails `2 ≤ dim(Â/𝔭)` has
  `dim(Â/𝔭) = 1`.
* `Stacks.LocalCohomology.ne_genericPoint_of_notMem_range`: a point outside the image of an open
  immersion with irreducible source into an irreducible scheme is not the generic point.
* `Stacks.LocalCohomology.ringKrullDim_quotient_adicCompletion_stalk_eq_one_of_notMem_range`:
  the previous two combined, with the point given as lying outside the image of an open immersion
  rather than as differing from the generic point.

## Implementation notes

Associated primes are taken in the Stacks Project's sense (`IsAssociatedPrimeStacks`, the
annihilator of a single element); the passage to Mathlib's `associatedPrimes` is
`Stacks.LocalCohomology.mem_associatedPrimes_of_isAssociatedPrimeStacks`.

Krull dimensions live in `WithBot ℕ∞`, so the final arithmetic step — that `1 ≤ d` and `d < 2`
force `d = 1` — is done by case analysis on the bottom and top elements rather than by `omega`.

The specialization order on the points of a scheme is used only through
`AlgebraicGeometry.Scheme.le_iff_specializes` and `Order.coheight_add_one_le`, so no
antisymmetry of that order is needed: the strict inequality `w < genericPoint Z` is produced
from `Inseparable.eq` in the T0 space `Z`.

## References

* [Stacks Project, Tag 0BK3](https://stacks.math.columbia.edu/tag/0BK3)
* [Stacks Project, Tag 0BK4](https://stacks.math.columbia.edu/tag/0BK4)
* [Stacks Project, Tag 07NW](https://stacks.math.columbia.edu/tag/07NW)
* [Stacks Project, Tag 0AWC](https://stacks.math.columbia.edu/tag/0AWC)
* [Stacks Project, Tag 02IZ](https://stacks.math.columbia.edu/tag/02IZ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Stacks.LocalCohomology

/-! ### Depth at least one -/

/-! ### The dimension of an associated component of the completion -/

/-! ### The geometric input: a non-generic point has positive-dimensional local ring -/

/-- The local ring of an integral scheme at a point other than its generic point has Krull
dimension at least one: the point specializes from the generic point and is distinct from it, so
its coheight in the specialization order is at least one, and the Krull dimension of a stalk is
that coheight ([Stacks, Tag 02IZ]). -/
theorem one_le_ringKrullDim_stalk_of_ne_genericPoint {Z : Scheme.{u}} [IsIntegral Z] (w : Z)
    (hw : w ≠ genericPoint Z) : (1 : WithBot ℕ∞) ≤ ringKrullDim (Z.presheaf.stalk w) := by
  have hwle : w ≤ genericPoint Z := by
    rw [Scheme.le_iff_specializes]
    exact genericPoint_specializes w
  have hstrict : w < genericPoint Z := by
    refine ⟨hwle, fun hrev => ?_⟩
    have hinsep : Inseparable w (genericPoint Z) :=
      inseparable_iff_specializes_and.mpr ⟨hrev, genericPoint_specializes w⟩
    exact hw hinsep.eq
  have hcoheight : (1 : ℕ∞) ≤ Order.coheight w :=
    le_trans (by simp) (Order.coheight_add_one_le hstrict)
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
  exact_mod_cast hcoheight

/-! ### Points outside an open subscheme -/

end Stacks.LocalCohomology

end
