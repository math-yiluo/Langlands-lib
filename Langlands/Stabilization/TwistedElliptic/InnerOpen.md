# Adelic lifting with an auxiliary coordinate

`InnerDescent.lift_near_one` concerns an affine scalar extension \(P\)
with a semilinear Galois action as in `InnerDescent.descend`. Its two
invariant projections are maps to affine group schemes \(G\) and \(T\)
over a number field \(F\), with \(G\) locally of finite type.
An equivariant point over \(\overline F\) maps to
the two identities. Suppose the induced map from \(P\) to
\(G_{\overline F}\) is smooth and surjective with geometrically
connected fibers. Then for every neighborhood \(W\) of the identity in
\(T(\mathbb A_F)\), all \(g\) in a neighborhood of the identity in
\(G(\mathbb A_F)\) admit a Galois equivariant lift to \(P\) over
\(\overline F\otimes_F\mathbb A_F\) with projections the extensions of
\(g\) and some \(s\in W\).

First descend \(P\) and its maps to an affine \(F\)-scheme \(Y\) with
maps \(f:Y\to G\) and \(t:Y\to T\). The equivariant point gives an
\(F\)-point by `fixed_point`, hence an adelic point \(y\) over both
identities. In `geometric_properties` the pullback square identifies
the given geometric map with the base change of \(f\). Smoothness
descends along the faithfully flat quasi-compact projection. Surjectivity
follows from surjectivity of the composite, and geometric connectedness
descends along the same surjective projection.

`image_nhds` uses number field spreads of \(Y\) and \(G\). Both
schemes are affine and locally of finite type, the latter property
for \(Y\) following from smoothness of \(f\).
`adelicSpreadSmoothOpen` gives openness for the adelic map induced by
\(f\), and `numberFieldSpreadAffineTopology` identifies the topologies
with the affine evaluation topologies. The map induced by \(t\) is
continuous in these topologies. Using the comparison homeomorphisms for
group points, the inverse image of \(W\) is a neighborhood of \(y\)
whose image under \(f\) is a neighborhood of the identity.

Finally `lift_point` lifts an adelic point of \(Y\) to \(P\) by the
pullback property. Equivariance follows by comparing both projections,
since the Galois action fixes the adelic factor and acts on the
algebraic closure factor by the given automorphism.
