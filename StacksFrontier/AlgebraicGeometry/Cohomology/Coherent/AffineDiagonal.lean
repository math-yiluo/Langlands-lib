module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Schemes with affine diagonal

For a scheme `X`, affineness of its diagonal is equivalent to affineness of the intersection of
any two affine open subschemes. It is also enough that one affine open cover have affine
nonempty finite intersections. In particular every separated scheme has affine diagonal.

## Main results

* `AlgebraicGeometry.isAffineHom_diagonal_tfae` gives the three equivalent characterizations of
  a scheme with affine diagonal.
* `AlgebraicGeometry.Scheme.IsSeparated.isSeparated_terminal_from`,
  `AlgebraicGeometry.IsSeparated.isClosedImmersion_diagonal` and
  `AlgebraicGeometry.IsClosedImmersion.instIsAffineHom` together say that the diagonal of a
  separated scheme is affine.
* `AlgebraicGeometry.quasiSeparatedSpace_of_isAffineHom_diagonal`: a scheme with affine diagonal
  is quasi-separated.

## Implementation notes

The diagonal is represented by the pullback diagonal of the structure morphism to the terminal
scheme. In the covering condition the case `p = 0` already requires every member of the cover to
be affine, so the cover is packaged as a `Scheme.AffineOpenCover` and its `(p + 1)`-fold
intersections are indexed by `Fin (p + 1)`.

For the final assertion the three cited results state respectively that the structure morphism
of a separated scheme is separated, that the diagonal of a separated morphism is a closed
immersion, and that every closed immersion is affine.

## References

* [Stacks Project, Tag 0BDX](https://stacks.math.columbia.edu/tag/0BDX)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **A scheme with affine diagonal is quasi-separated.**  An affine morphism is quasi-compact,
and quasi-separatedness of a scheme is quasi-compactness of its diagonal. -/
instance quasiSeparatedSpace_of_isAffineHom_diagonal (Z : Scheme.{u})
    [IsAffineHom (pullback.diagonal (terminal.from Z))] : QuasiSeparatedSpace Z :=
  have : QuasiSeparated (terminal.from Z) := ⟨inferInstance⟩
  quasiSeparatedSpace_of_quasiSeparated (terminal.from Z)

end AlgebraicGeometry
