# Volume preservation and special orbital periods

These are consequences of the special space description in `InnerOrbit` and
`InnerVolume` and the definition of the orbital integral in `SpecialOrbital`.
Let \(Y\) be an inner form of the enlargement that realizes the measure
`dx` in `Inner.Measures`. Assume `P.Descent D`.

## Right translation

`Inner.translate` multiplies a coset representative on the right by the
geometric image of \(g\in Y.B(\mathbb A_F)\). The action preserves
admissibility. On the chart through \(x\) it becomes the usual right
translation on the left quotient of \(Y.B(\mathbb A_F)\) by the stabilizer of
\(x\). This description gives continuity for the orbit topology, which is
the topology of `dx`. Translation by \(g^{-1}\) gives the continuous inverse.

`Measures.measurePreserving_translate` uses the countable partition by
distinct open orbits from `isOpenPartition_orbitSpace`. The mass of a
measurable set is a sum of the masses of its intersections with these
orbits. Each summand is computed by pulling back to the stabilizer quotient.
The `right_invariant` field of the compatible quotient measure gives the
same summand for the preimage under translation.

## The period subgroup

For a test \(f\), `Volume.periods` is the common kernel of the characters
\(\kappa\) with \(O^\kappa(f)\ne0\). Suppose translation preserves both the
sign and the value of the test and sends each class \(c\) to \(zc\) for a
fixed \(z\). Composing the integrand with this measure-preserving
homeomorphism multiplies it by \(\kappa(z)\). The change of variables for
the Bochner integral and `integral_const_mul` give
\[
 O^\kappa(f)=\kappa(z)O^\kappa(f).
\]
Cancellation for the nonzero integrals puts \(z\) in `periods`. If
\(z=z_0 b\) with \(b\) in the ambient image, then \(z_0\) belongs to the
join of that image and `periods`. Finite index of the join implies
`Volume.Periodic` directly, including the zero integrals.
