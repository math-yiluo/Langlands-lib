# Inner conjugation and trace densities

The comparison in `Enlargement.Inner.IsTransport` uses a box on the
stabilizer and a box on the rational model. This module describes how to
conjugate the former by a stabilizer element while leaving the local
density factors unchanged. These are consequences of the definitions in
`AdelicTransport` and `SpecialTransport` and the cyclic invariance of
matrix trace. They apply before choosing measures or taking limits.

## Changing a chart

For a subgroup \(S\) of a topological group, `conjugateOn` restricts
\(z\mapsto gzg^{-1}\) to a homeomorphism of \(S\) whenever membership
in \(S\) is invariant in both directions. The inverse uses \(g^{-1}\).
Suppose the matrix function \(M\) used by a chart \(c\) satisfies
\[
 M(gzg^{-1})=A M(z) A^{-1}.
\]
`Chart.conjugate` postcomposes the parametrization with this
homeomorphism. It keeps the radius and the open embedding property.
Each entry of the new matrix function is a finite linear combination
of the old entries with constant coefficients. The proof differentiates
these sums strictly at the origin. Evaluating at the coordinate vectors
gives the tangent matrices \(A X_i A^{-1}\).

The product of two new tangent matrices is \(A X_i X_j A^{-1}\).
Cyclicity of trace gives exactly the original Gram matrix, so both
nondegeneracy and the density for every multiplicity are preserved.
For the transversal set \(\{1\}\), the new tube is the conjugate of
the original tube at every radius.

`LocalRatio.conjugate_left` applies this calculation when the first
matrix function comes from a representation, with \(A=M(g)\).
`RatioAt.conjugate_left` specializes to the representation composed
with evaluation at the chosen infinite or finite place. Conjugation by
an element of the full subgroup preserves its subgroup supported at
one place, since the other evaluations are required to be the identity.
The same argument works for the subgroup supported outside a finite
set. `RatioAt.pos` records positivity of the unchanged ratio.

## The remaining factors

`box_image` pushes a group automorphism through the ordered product in
`TraceDensity.box`. For the reverse inclusion one pulls each factor
back by the inverse automorphism. This works without any commutativity
assumption on the factors.

For `OutsideMap.conjugate_left`, let \(w\) denote extension followed
by `Y.wide`, and write \(i\) also for the map on geometric adelic points.
If \(g\) is in the stabilizer, choose \(z\) with
\(i(z)=xw(g)x^{-1}\). At each \(v\notin s\), write \(z_v,x_v,w(g)_v\)
for the specializations in \(\overline F\otimes_F F_v\). Given the correction
\(y_v\) for \(e\), the map \(e\circ\operatorname{Int}(g)^{-1}\) uses
\(y_v z_v^{-1}\), since
\[
 i(y_v z_v^{-1})x_v=i(y_v)x_v w(g)_v^{-1}.
\]
Thus conjugating the outside set on the stabilizer and changing the
outside map in this way keeps its image on the rational side fixed.
These identities allow the same density comparison to test a measure
and its conjugate whenever a common limit formula holds for all the
indicated choices.
