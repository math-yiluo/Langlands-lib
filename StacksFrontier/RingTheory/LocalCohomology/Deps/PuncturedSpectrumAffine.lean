module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PuncturedSpectrum.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The punctured spectrum of a local ring, and when it is affine

For a local ring `A` the *punctured spectrum* is the open subscheme `Spec A ∖ {𝔪}` obtained by
removing the unique closed point.  Stacks Tag 0BCR says that for `A` Noetherian local the
punctured spectrum is affine if and only if `dim A ≤ 1`.

This file sets up the punctured spectrum and treats the elementary implication: if
`dim A ≤ 1` then the punctured spectrum is affine.  If `dim A = 0` the punctured spectrum is
empty.  Otherwise prime avoidance produces an element `f` of the maximal ideal lying in no
minimal prime; since every prime of `A` is either minimal or maximal, the basic open `D(f)` is
exactly the complement of the closed point, and a basic open of an affine scheme is affine.

## Main definitions

* `Stacks.Divisors.puncturedSpectrum` — the open `Spec A ∖ {𝔪}` of `Spec A`.

## Main results

* `Stacks.Divisors.isAffineOpen_puncturedSpectrum_of_krullDimLE_one` — the elementary
  implication of Stacks 0BCR.

## Implementation notes

The reverse implication of Tag 0BCR, that an affine punctured spectrum forces `dim A ≤ 1`, is of
a different nature. The source reduces it to Tag 0BCU (the local ring at a generic point of a
component of the complement of an affine open immersion has dimension at most one), whose own
proof reduces back to Tag 0BCR at the stalk: for `X = Spec A` and `U` the punctured spectrum the
two are the same statement. Either one needs the cohomological finiteness argument of the
source.

## References

* [Stacks Project, Tag 0BCR](https://stacks.math.columbia.edu/tag/0BCR)
-/

@[expose] public section

open AlgebraicGeometry IsLocalRing

universe u

namespace Stacks.Divisors

export Stacks (puncturedSpectrum)

end Stacks.Divisors
