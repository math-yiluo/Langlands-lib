# Countable orbit covers in connected enlargements

`orbitCountability` proves `OrbitCountabilityStatement` from
[HomogeneousMeasureInputs](HomogeneousMeasureInputs.md). Write \(D=\mathbb A_F\),
\(B=\bar F\otimes_F D\), and \(A\hookrightarrow H\) for the closed subgroup
in the connected enlargement. `AdelicPair.countable_orbit_cover` works for
any such pair. The particular stable centralizer and the quasi-semisimplicity
hypothesis enter through the choice of pair.

The proof uses open orbits on an auxiliary scheme. The conclusion concerns
only the original set of fixed cosets and uses no topology or measure on it.

## The action relation

`smoothSubgroupQuotientExistence` gives a scheme \(Q=H/A\) with smooth
surjective projection \(q\). On every test scheme, \(q(u)=q(v)\) is
equivalent to \(u^{-1}v\in A\), where we identify \(A\) with its image.
The morphism [`EndpointGeometry.relation`](AdelicEndpointReductionProof.md)
\[
 r\colon H\times Q\longrightarrow Q\times Q,\qquad
 (g,d)\longmapsto(gd,d)
\]
is smooth by `HomogeneousQuotient.smooth_action_relation`.

For any two points \(x,y\) of \(H\) over a test scheme \(Z\),
`transporter_pullback` identifies the base change of \(r\) along
\((q(x),q(y))\) with \(Z\times A\to Z\). Indeed the equation
\(gq(y)=q(x)\) gives \(x^{-1}gy\in A\), and the unique subgroup point
\(a=x^{-1}gy\) recovers \(g=xay^{-1}\). Taking the two projections on
\(Z=H\times H\) gives this description along the surjection \(q\times q\).
The connected finite type group \(A\) is geometrically connected. Thus
`relation_connected` descends geometric connectedness of the fibres to
\(r\), which in particular is surjective.

## Open orbits and a countable subfamily

`affine` applies `IndependentHaboush.reductiveGeometricReductivity` over
\(\bar F\) to the base change of \(A\). The resulting geometric reductivity
makes the base change of \(Q\) affine by `isAffine_of_geometricallyReductive`.
`isAffine_of_fieldExtension` descends affineness to \(F\).

`open_range` uses `numberFieldSpreadExistence` for both schemes and the
number field case of `adelicSpreadSmoothOpen`. The comparison
`numberFieldSpreadAffineTopology` identifies both adelic topologies with
those defined by affine coordinates. Applied to \(r\), this gives an open
image in \((Q\times Q)(D)\). For each \(d\in Q(D)\), the map
\(e\mapsto(e,d)\) is continuous by `continuous_affineSchemePointPair`.
Its inverse image of that open image is exactly \(H(D)d\) (`orbit_open`).

The adele ring is second countable by `adeles_secondCountableTopology`,
so `affineSchemePointSecondCountability` gives second countability of
\(Q(D)\). For a family \((d_x)\) in \(Q(D)\), `countable_subfamily` applies
`TopologicalSpace.isOpen_iUnion_countable` to the open sets \(H(D)d_x\).
A countable subfamily has the same union, which contains each \(d_y\).

## Returning to the original cosets

For \(x\in\texttt{P.Rep}\), the condition \(x\sigma(x)^{-1}\in A(B)\)
says that \(q(x^{-1})\) is Galois fixed. `exists_inverse_coset` uses
`exists_adelicPoint_of_fixed` from [GeomAdelicDescent](GeomAdelicDescent.md)
to obtain \(d_x\in Q(D)\) with that scalar extension. We apply the preceding
countable subfamily result just to these points.

Choose any representative \(y\) of a class in `P.Fixed`. Its invariance
makes it an index of this family. For some selected \(x\) and \(g\in H(D)\)
we have \(g d_x=d_y\). Writing \(\bar g\) for the extension of \(g\) to
\(B\), the action on lifted points gives
\[
 q((x\bar g^{-1})^{-1})=q(\bar g x^{-1})=q(y^{-1}).
\]
Hence \(x\bar g^{-1}y^{-1}\in A(B)\), so
\(A(B)y=A(B)x\bar g^{-1}\). `translate_inverse_coset` thus supplies the
required right multiplier \(g^{-1}\). This argument needs neither a choice
of lift for all of \(Q(D)\) nor a group law on degree-one cohomology.
