# Transverse tangent bases for a central projection

This module supplies the nonvanishing argument for the rational quotient
chart in `ProjectionCharts`. The pullback of a representation along a
projection can have zero kernel tangents. Its transverse tangents still
give a nonsingular Gram matrix under the hypotheses below.

`TraceDensity.transverseProjection` restricts a linear projection in an
adapted system of coordinates to vectors of the form \((0,v)\).
`exists_transverse_equiv` assumes the projection is surjective and the
first summand maps onto the kernel of the projection under the coordinate
isomorphism. Splitting each vector as \((w,0)+(0,v)\) shows that the
projection factors through the second coordinate. The restriction is
surjective. If \((0,v)\) maps to zero, it agrees in the coordinate
isomorphism with some \((w,0)\), so \(v=0\).

For a `CentralSequence`, `lie_exact` applies `points_exact` to dual
numbers. An element lifting a tangent vector through the kernel inclusion
reduces to the identity because that inclusion is a monomorphism.
`lie_surjective` uses smoothness of the torus kernel to deduce smoothness
of the projection and applies `Lie.targetMapLinear_surjective_of_smooth`.

`CentralSequence.quotient_gram` now projects an adapted tangent basis.
Restriction of the representation composes the dual-number maps, so its
transverse matrices are exactly the tangent matrices on this quotient
basis. Nondegeneracy of the trace pairing gives the determinant assertion
by `tangentTrace_det_iff`. The theorem also provides a basis indexed by
the transverse coordinates. `TraceDensity.dim_of_geometric` compares its
size with that of a basis for a geometrically isomorphic group over the
same coefficient field. It extends bases from the ground field to both
the coefficient field and the algebraic closure and compares ranks over
the latter using the induced Lie isomorphism.
