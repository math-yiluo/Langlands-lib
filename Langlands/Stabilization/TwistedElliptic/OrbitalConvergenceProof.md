# Convergence on the rational twisted orbit

`orbitalConvergence` proves `OrbitalConvergenceStatement` from
`RationalExpansionInputs`. This is the convergence and descent needed for the
orbital integrals in J.-P. Labesse, *Stable twisted trace formula: elliptic
terms*, J. Inst. Math. Jussieu 3 (2004), §V.1, pp. 521–524. We use the
normalizations and vanishing convention of `RationalExpansion`. The argument
below derives the required properness from the homogeneous space of the
connected centralizer.

## The geometric orbit

Let \(p\) be an elliptic point, put \(\sigma=\operatorname{Int}(p)\theta\),
and let \(C=G^\sigma\) be the full fixed subgroup. Consider
\[
  b(g)=g\sigma(g)^{-1}.
\]
This is the orbit map of the identity for the left twisted action. On points
over every test scheme, \(b(g)=b(h)\) is equivalent to
\(g^{-1}h\in C\). Consequently `RationalOrbit.finite_full` can first descend
\(b\) through the smooth quotient projection \(G\to G/C\).

Over the algebraic closure, quasi-semisimplicity at \(p\) supplies a
\(\sigma\)-stable Borel pair \(T\subset B\). The automorphism restricts to
both subgroups by uniqueness of their representing objects. The solvable
group result `exists_isClosed_twistedOrbit_of_solvable` describes \(b(B)\)
on closed points by a closed set in \(B\). Its image in \(G\) is closed
and stable under twisted conjugation by \(B\). Apply
`exists_isClosed_twisted_saturation` to obtain a closed set \(Z\) in \(G\).
It contains the image of \(b\), since this holds on closed points and \(G\)
is Jacobson. Conversely, a rational point \(y\) in the closure of the image
belongs to \(Z\), so \(g^{-1}y\sigma(g)=b(c)\) for some \(g\in G\) and
\(c\in B\). Then \(y=b(gc)\). The closed-point criterion for constructible
images gives `closed_coboundary`. This argument uses the stable pair directly
and allows arbitrary outer order.

The projection onto the schematic orbit image is now faithfully flat and
quasi-compact by `SchemeAction.orbitImageProjection_faithfullyFlat`. It
has the same fibers on all test schemes as the quotient projection. Comparing
the two effective epimorphisms identifies the geometric quotient with the
schematic image. Thus the geometric map to \(G\) is finite. Compatibility
of \(b\) and of the fixed subgroup with scalar extension lets us descend
finiteness to the ground field.

Write \(D=G/C^\circ\). After pullback by \(G\to G/C\), the map
\(D\to G/C\) is the projection from \(G\times(C/C^\circ)\) to \(G\),
by `HomogeneousQuotientTower.towerPullbackIso`. The component group is
finite, so faithfully flat descent gives `finite_tower`. Hence the composite
\(D\to G\) is finite and \(D\) is affine.

## Adelic points and the stable quotient

`proper_projection` treats an affine homogeneous space with geometrically
connected stabilizer. Its adelic orbits are open by `EndpointGeometry.open_orbit`.
Each is also closed since the others cover its complement. In particular,
inversion followed by the projection to \(D\) induces a continuous open
injection from \(C^\circ(\mathbb A_F)\backslash G(\mathbb A_F)\) with closed
image. This gives a proper map without assuming every adelic point of \(D\)
has a global adelic lift.

Compose with the proper map on adelic points of the finite morphism
\(D\to G\), then translate on the right by \(p\). The formula
\[
  b(x^{-1})p=x^{-1}p\theta(x)
\]
identifies the resulting proper map with the twisted endpoint. The stable
centralizer \(I_p\) contains \(C^\circ\) and lies in \(C\).
`endpoint_out` uses the latter inclusion to show independence of the chosen
representative. The former gives a continuous surjection to
\(I_p(\mathbb A_F)\backslash G(\mathbb A_F)\). The endpoint there is continuous
by the quotient topology, and its pullback is the proper map just constructed.
This proves `proper_endpoint`.

Finally `orbitalConvergence_of_proper` in `OrbitalConvergenceReductionProof`
uses the character logarithm and split regularity to control multiplication
by the fixed positive split centre. It gives convergence of the centre
averages and, when the character is trivial on the adelic stable centralizer,
descent and integrability of the weighted orbital integrand.
