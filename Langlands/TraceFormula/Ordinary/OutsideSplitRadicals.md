# Unitriangular subgroups of the split SL₂ dual

This is a matrix calculation for the adjoint action in the partial Euler
products of Arthur, *A stable trace formula I*, §3. It uses the orthogonal
model in `Langlands.Endoscopy.Data.SL2EllipticTorus` and the two adjoint
weights in `OutsideSplitDual`.

`upperRadical` and `lowerRadical` are the images of the additive root
parametrizations. `mem_upperRadical` identifies the first with all upper
unitriangular elements of `dualGroup`. In zero-based indices, take
\(a=g_{12}/2\). The \((1,2)\) and \((2,2)\) equations expressing preservation
of `formMatrix` force \(g_{01}=-2a\) and \(g_{02}=-2a^2\). The explicit
matrix gives the reverse implication. `mem_lowerRadical` uses conjugate
transpose, which preserves the dual group and exchanges the parametrizations
up to conjugating the parameter.

`lie_upperRadical` proves that the complex matrix Lie space equals
`positive.space`. Differentiation of `upperMatrix` at zero gives the root
vector. Conversely, a curve in the upper subgroup through the identity
factors through `upperMatrix` by its differentiable entry \(g_{12}/2\).
The chain rule puts its derivative in the span of that vector.
`lie_lowerRadical` uses conjugation by the Weyl representative in both
directions, taking the upper parametrization at \(a\) to the lower one at
\(-a\) and exchanging the two weights. This identifies the second Lie space
with `negative.space`. The calculation concerns these concrete matrix
subgroups and does not require a classification of parabolics.
