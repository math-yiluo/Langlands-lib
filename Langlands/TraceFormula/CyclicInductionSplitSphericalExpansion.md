# Spherical constant term expansion at a split place

## Statement

`CyclicInductionSplitSphericalExpansionStatement` takes a finite extension
of number fields `L/K` in a common universe and a finite place `v` of `K`.
Write `Fᵥ` for the completion and `Eᵥ` for the completed tensor algebra.
Assume given a splitting `c : Eᵥ ≃ₐ[Fᵥ] (Fin l → Fᵥ)` and ranks
`r + 1 = (m + 1) l`. Take a spherical test `φ` at rank `r + 1` over `Fᵥ`,
with the standard maximal compact subgroup of volume one.

`sphericalBlockConstantTermTest` evaluates the normalized parabolic
constant term of a spherical test on a block Levi.
`splitSphericalConstantTerm` composes that function for `l` equal blocks
of rank `m + 1` with the Levi coordinates induced by `c`.

The statement supplies a finite family of tuples of spherical tests `α`,
with one rank `m + 1` factor at each actual upper completion. Evaluated
in the canonical completion coordinates, the sum of products of these
tests is the split constant term. Given lower and upper Satake characters
`ω` and `χ_q`, the same family computes `ω φ` as
`∑ j, ∏ q, χ_q (α j q)` whenever the lower Euler denominator equals the
product of the upper Euler denominators.

## Proof and provenance

`blockSatakeConcatenation` supplies a single finite block expansion of the
constant term and its evaluations on concatenated Satake parameters.
`splitUpperPlaceCoordinates` identifies the blocks with the upper places
and gives the corresponding completion isomorphisms. Restricting scalars
to the common `ℚ_p` lets `sphericalHeckeFieldPullback` transport the block
tests to the upper tower packaging. The tower transport then gives tests
in the canonical upper completion algebras. The evaluation formula for
field pullback gives equality of the tests at corresponding points, and
its formula on the standard Hecke generators gives preservation of Satake
characters. Reindexing the two finite products by the place labels gives
the two claimed equalities.

The normalized ordinary parabolic constant term is the split-place
operation in Henniart–Herb, *Automorphic induction for GL(n)* (1995), §7.8.
The expansion combines it with block Satake concatenation and the
completion coordinate maps so the functions and evaluations use the
same upper tests.
