# Continuity of the κ-pairing for any resolution

`kappaPairing` proves `KappaPairingStatement` from `KappaOrbitalParts`.
For the given elliptic point \(p\), a coset Tamagawa measure \(dx\) supplies
an enlargement with measured orbit charts for **some** torus resolution.
The character \(\kappa\) may belong to the dual for a different resolution
\(R\). We show that the same charts can be equipped with the torus data for
\(R\), then apply `adelicOrbitPairing` on each chart.

## Recovering the central quotient

Write \(i:I\to G\) for the stable centralizer and \(P\) for the enlargement
supplied by the measure. The maps \(j:G\to H\) and \(z:Z\to H\) commute
because \(z\) has central image. Thus `AdelicPair.productMap` is a group
homomorphism
\[
  G\times Z \longrightarrow H,\qquad (g,w)\longmapsto j(g)z(w).
\]
Exchanging the factors in the given fppf multiplication map proves the
same fppf properties in this order.

On the kernel we have \(j(g)=z(w)^{-1}\).
`commutingMultiplicationKernelRightProjection_isPullback` expresses the
kernel as the pullback of \(j\) and the composite of \(z\) with inversion.
The first projection is therefore a closed immersion. Its image is the
preimage of \(z(Z)\) under \(j\), since a lift of \(j(g)\) through \(z\)
gives a kernel point by inverting the lift. The overlap condition in \(P\)
identifies this image with \(Z(G)\cap i(I)\). The other projection is also
a closed immersion, by closedness of \(j\).
When the overlap equals the twisted centre, `AdelicPair.asQuotient` takes
this kernel and these two projections as the data of a `CentralTorusQuotient`.
Restricting the product to the factors recovers \(j\) and \(z\).

## Keeping the measured subgroup

Any closed subgroup of \(H\) containing \(z(Z)\) is determined by its
preimage along \(j\). Indeed, on an fppf cover a point of \(H\) has form
\(z(w)j(g)\). Membership is equivalent there to membership of \(g\) in
the preimage. It descends by fppf locality of the range of a closed
immersion. This proves `AdelicPair.range_eq_of_restrict`.

`AdelicPair.measures_change_resolution` follows the construction of
`AdelicPair.nonempty_of_generation` in `AdelicEnlargementReductionProof`
inside the recovered quotient. The image of \(I^\circ\times Z\) contains
\(z(Z)\) and has preimage \(i(I)\) by generation from \(I^\circ\) and
the twisted centre. It therefore has the same range as the original
measured subgroup \(a:A\to H\). For the new resolution, `CentralEnlargement`
gives the enlarged maximal torus, the torus inside it coming from
\(I^\circ\), and the quotient map to the resolution's quotient torus.
The range equality identifies the smaller torus with the intersection
with \(a(A)\). This lets us keep \(A,a,H,j\) themselves in the new
enlargement. The predicate `AdelicPair.Measures` is then definitionally
unchanged, including the topology and all the local measure formulas.

## Descent of continuity

For the stable centralizer, `center_inf_stable` gives the overlap and
`range_stableι_le` with `range_identityComponent_full_le` gives generation.
Apply the change of resolution to obtain measured charts for \(R\).
On a chart \(\varphi\), the chosen class function `ab p R ∘ φ` satisfies
the presentation hypothesis of `adelicOrbitPairing` by the existence
and uniqueness in `adelicAbelianization`. Evaluation against \(\kappa\)
is thus continuous on the enlarged adelic group.
`Kappa.continuous_of_measures` descends continuity through the quotient
maps and the open charts to the given coset topology.
