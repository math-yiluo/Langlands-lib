# The sign is constant on an enlarged adelic orbit

`adelicOrbitSign` proves `AdelicOrbitSignStatement` of `KappaOrbitGeometry`.
Two cosets presented by \(xg\) and \(xg'\), with \(g,g'\in H(\mathbb A_F)\)
and \(x\) a common geometric adelic representative, have endpoints
\(\delta,\delta'\) with the same `OrbitalSign.value`. Here \(H\) is the
connected enlargement with maps \(z:Z\to H\) and \(j:G\to H\).
The key point is that a geometric lift of \(g^{-1}g'\) gives a conjugation
defined over the local field, even when the lift itself is defined only over
its algebraic closure.

## Comparing representatives at a place

Let \(K\) be a finite or real completion of \(F\), and \(L\) its algebraic
closure. Combine the projection \(\mathbb A_F\to K\to L\) with an embedding
\(\overline F\to L\) over \(F\) to evaluate the geometric adeles
\(\overline F\otimes_F\mathbb A_F\) in \(L\).

`geom_product` lifts points through the local product of `AdelicPair`
by taking a section of the surjective cover over \(\operatorname{Spec} L\).
Apply this twice to write the specialized points as
\[
  xg=z_0j(y), \qquad g^{-1}g'=w j(t),
\]
where \(z_0,w\) belong to \(z(Z)\). Centrality gives
\(xg'=z_0w j(yt)\). Since \(z(Z)\) lies in the enlarged stabilizer,
`Presents` makes \(y\) and \(yt\) sections of the respective cosets.
`geom_transport` uses `HasEndpoint` for both sections to obtain
\[
  \delta'=t^{-1}\delta\,\theta(t)
\]
after specialization. `projected_geom` identifies this evaluation with
the geometric point of the \(K\)-valued projection by the first projection
of the defining pullback. Naturality of `affinePointsBaseChangeMulEquiv`
then gives the transporter equation in \(G_K(L)\).

## Descent and neutral centralizers

Write \(h\in H_K(K)\) for the projection of \(g^{-1}g'\).
Since \(j(t)=w^{-1}h\), applying \(j\) to conjugation by \(t\) gives
conjugation by \(h\) on the image of \(j\). In `conj_stable` we apply
this equality at \(\sigma^{-1}s\), then apply \(\sigma\) and cancel
the injective map \(j\). This proves that \(t\) and \(\sigma t\) act
by the same conjugation on every geometric point \(s\) of \(G_K\).

`exists_conj_iso` applies `EllipticTransport.exists_conj_descent` to
\(t\) and \(t^{-1}\), checking that the two descended maps are inverses
on geometric points. The transporter equation makes conjugation by \(t\)
intertwine the twisted adjoint automorphism at the second endpoint with
the one at the first. As in `OrbitalSign.neutral_conj`, the fixed subgroup
functors are therefore identified. Their representing groups are
isomorphic, and `IdentityComponent.mapIso` identifies their neutral
components over \(K\).

## Transporting the signs

`signs_of_transport` starts with any witness of the local sign at the
first point. Quasi-semisimplicity passes along the geometric transporter
by `EllipticTransport.quasiSemisimple`, and reductivity of the neutral
component passes along the isomorphism. Choose a quasi-split inner form
at the second point by `quasiSplitInnerFormExistence`. The finite and real
`eq_of_iso` lemmas of `OrbitalSignReduction`, applied with
`quasiSplitInnerFormModelUnique`, give the original sign for this choice.

`hasSign_of_orbit` keeps both families of signs, their finite support
condition and their product unchanged. Exchanging the two presentations
gives the converse implication, so the defining predicates `HasSign`
are equal. This proves equality of the chosen values, including the
default case, without assuming existence of a global sign.
