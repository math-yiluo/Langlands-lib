# Comparing the relative torus pairings

`relativeComparison` proves
[RelativeComparisonStatement](RelativeComparison.md) using the triple
quotient in Langlands and Shelstad, *On the definition of transfer factors*,
Lemma 4.1.A, with the dual points of Arthur, *A stable trace formula I.
General expansions*, pp. 122–125.

`TripleInvariant.dualPoint` is the image of the triple of lifts in the dual
of the triple quotient. The quotient kills the Galois differences, so this
point is fixed. `TripleInvariant.composeClasses`: in the product of the
images of the first two cocycles the middle cochain and its inverse cancel
pointwise, so the resulting cocycle represents the image of the third
class. `TripleInvariant.transitivity`: pulling the triple point back along
the same three maps gives the three specified dual points. Naturality of
the pairings and multiplicativity in cohomology give transitivity at the
mixed point.

`AdjointProjection.first` computes the image of the third cocycle in the
first adjoint torus. The second coordinate dies, leaving the inverse of
the projected first cochain. `FramePairing.frameClass` passes the latter
cochain, before inversion, to the adjoint Levi and uses $h^{-1}$ as the
witness of cohomology with the frame cocycle.

Finally the shifted point factors as the mixed point times the pullback
of the central element. Use multiplicativity on dual points, move the
second pairing to the adjoint torus, and use the computed inverse. The
torus compatibility of the Kottwitz map evaluates the remaining pairing
at the frame class, with exponent $-1$.
