module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksFrontier.AlgebraicGeometry.Nagata
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Affine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Normalization of a Japanese scheme

The normalization of an integral Japanese scheme is finite over it.

Being finite is Zariski-local on the target, so it is enough to check it over the affine opens
witnessing the Japanese condition. Over such an affine open `Spec A`, the normalization is the
spectrum of the integral closure of `A` in its fraction field, and the Japanese condition on
`A` says exactly that this integral closure is a finite `A`-module.

## Main results

* `AlgebraicGeometry.normalization_isFinite`: the normalization morphism of an integral
  Japanese scheme is finite.

## Implementation notes

An integral scheme is irreducible, so every quasi-compact open has at most one irreducible
component. This supplies the finiteness hypothesis required to form the normalization, so the
statement does not carry it; it is instead produced inside the statement by a `let`, which
also makes the normalization morphism it names unambiguous.

`finiteProp` packages finiteness as a `MorphismProperty Scheme`. Naming the property at that
type, rather than letting `IsFinite` be read as one at the point of use, is what lets the
affine-locality and Zariski-locality interfaces apply to it, and keeps the two transports
below — along an isomorphism of arrows, and along an open cover — ordinary instance
resolution.

## References

* [Stacks Project, Tag 035R](https://stacks.math.columbia.edu/tag/035R)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Finiteness of a morphism of schemes, packaged as a morphism property. -/
def finiteProp : MorphismProperty Scheme.{u} := @IsFinite

end AlgebraicGeometry
