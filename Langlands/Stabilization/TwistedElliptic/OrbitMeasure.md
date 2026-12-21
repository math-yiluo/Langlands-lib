# Measures on adelic orbits

In the orbital integral of Labesse (2004), §V.1, p. 523, the domain is
\(I(\mathbb A_F)\backslash G(\mathbb A_F)\), where \(I\) is the stable
centralizer of the rational point. This is the orbit of the base
coset under the adelic group. The entire space of adelic points of the
homogeneous space used in §V.2 can have other orbits.

For a group scheme map \(i:I\to G\), `adelicImage i` is the range of
the induced continuous homomorphism. `Orbit i` is its space of left
cosets with quotient topology, and `OrbitMeasure i` uses its Borel
sets. The lemma `toOrbit_mul` reduces invariance under multiplication
by \(i(h)\) to membership of \(i(h)^{-1}\) in this range.

`onImage` pushes the measure on \(I(\mathbb A_F)\) to the subgroup.
`IsOrbitMeasure` applies `QuotientIntegration.IsCompatible` to this
measure and the one on \(G(\mathbb A_F)\). In particular, for a
continuous compactly supported complex function \(f\), the quotient
measure must satisfy

\[
  \int_{I(\mathbb A_F)\backslash G(\mathbb A_F)}
    \left(\int_{I(\mathbb A_F)} f(i(h)x)\,dh\right)d\dot x
  = \int_{G(\mathbb A_F)} f(x)\,dx .
\]

The predicate includes right invariance of the subgroup measure,
integrability of the average, and regularity, nonvanishing and right
invariance of the quotient measure.

`OrbitMeasureStatement` asks for closed embeddings and unique such
quotient measures for all Haar normalizations, both for \(I\to G\)
and for \(I^\circ\to I\), when the twisted point is quasi-semisimple.
It also asks for compactness of the second quotient. This latter
condition comes from the finite local component images and existence
of integral lifts at almost all places, as in Labesse (2001), §1.2,
Lemma 1.1, p. 410. The second quotient is used to compare the scales
of the measures on \(I\) and \(I^\circ\).
