# Properness in the measured adelic topology

`adelicEndpoint_of_finite` proves `AdelicEndpointReductionStatement`.
The hypothesis `FiniteTwistedEndpointStatement` supplies a homogeneous
quotient \(\pi:H\to Q=H/A\) of the connected enlargement and a finite
morphism \(f:Q\to G\) that computes the twisted endpoint. The conclusion
is `AdelicEndpointProperStatement`, with the topology of the given coset
Tamagawa measure. The finiteness hypothesis is essential to this argument.

## The action on quotient points

Consider the action relation
\[
  H\times Q\longrightarrow Q\times Q,\qquad (k,d)\longmapsto(kd,d).
\]
It is smooth by `HomogeneousQuotient.smooth_action_relation`.
For `relation_pullback`, lift the target pair to \((g,h)\) in \(H\times H\).
The equation \(k\pi(h)=\pi(g)\) says precisely that
\(g^{-1}kh=a(t)\) for a point \(t\) of \(A\), where \(a:A\to H\)
is the subgroup inclusion. Thus every transporter is uniquely of the
form \(g\,a(t)h^{-1}\). The proof verifies the universal property of
the pullback on test schemes, with inverse given by the unique \(t\).

The projection of this pullback onto \(H\times H\) has a section and
geometrically connected fibres. The latter follows from geometric
connectedness of the connected reductive group \(A\).
`relation_properties` descends surjectivity and geometric connectedness
along the surjective product of the two quotient projections.

Finiteness of \(f\) over the affine group \(G\) makes \(Q\) affine.
`ComponentCompactProof.adelic_open` and `proper_postcomp` choose finite type models by
`numberFieldSpreadExistence` and use `numberFieldSpreadAffineTopology`
to express `adelicSpreadSmoothOpen` and `adelicSpreadProperMap` in the
affine point topologies. In particular the action relation is open on
adelic points.

For an open subset \(U\) of \(H(\mathbb A_F)\), apply this relation to
\(U\times Q(\mathbb A_F)\). Pulling its image back along \(y\mapsto(y,d)\)
gives exactly \(Ud\) by `slice_image`. Continuity of the pair map and
the projections now gives `open_orbit`. Direct composition of the pair
map and the action proves `continuous_orbit`.

## Comparison with measured charts

Write \(q(h)=\pi(h^{-1})\). Its fibres are left cosets, so
`AdelicPair.restrict_presentation` gives an fppf presentation of
\(I\backslash G\) by \(q\circ j\), where \(j:G\to H\) is the original
group inclusion. `quotient_equiv` uses `Presentation.exists_value` and
`Presentation.exists_coset` with the uniqueness lemmas of
`AdelicComparisonReductionProof` to obtain a bijection
\[
  D:\operatorname{AdelicCoset}(i)\longrightarrow Q(\mathbb A_F).
\]
For a chart \(\varphi\) represented by \(x\,\mathrm{extend}(g)\),
`AdelicPair.presents_iff_value` computes the scalar extension of
\(D(\varphi(g))\) by applying \(q\) to that representative. Inversion
and equivariance of \(\pi\) give
\[
  D(\varphi(g))=g^{-1} D(\varphi(1)).
\]
`orbit_value` descends this equality by cancelling the effective
epimorphism of scalar extension.

Consequently \(D\circ\varphi\) is continuous and open for every such
chart. `Kappa.continuous_of_measures` gives continuity of \(D\).
For openness, take any point of an open set of cosets and choose a
chart covering that point. The preimage of the open set in the group
is open by continuity of the quotient projection and chart embedding.
Its image under \(D\circ\varphi\) is an open neighbourhood of the
corresponding quotient point contained in the desired image. This is
`open_of_measures`. Together these assertions make \(D\) a homeomorphism.

## The endpoint

On a local section \(x\) of a coset, \(D\) is represented by
\(\pi(j(x)^{-1})\). The equation assumed for \(f\) and `hasEndpoint_iff`
therefore identify the two endpoint maps after pullback to the section.
Cancelling the fppf cover gives equality over the adelic ring. The
endpoint is thus the composite of \(D\), the proper adelic map induced
by \(f\), and the inverse of `affinePointsRingPointHomeomorph` for \(G\).
This proves properness.
