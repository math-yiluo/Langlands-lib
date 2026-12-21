# Component factors for a quasi-connected stable centralizer

Let \(I\) be the stable centralizer of a rational quasi-semisimple
point and \(D=I/I^\circ\). Labesse (2004), §V.1, p. 523, uses the
Tamagawa measure and number of \(I\) in the elliptic expansion. The
measure convention is that of Labesse (2001), §1.2, pp. 409–411.

## Which components contribute

For an extension \(K/F\), `Components.Image I K` is the left quotient
of \(I(K)\) by the image of \(I^\circ(K)\). This counts components
which have a \(K\)-point. `Components.Fixed I K` takes the analogous
cosets over \(\bar K\) and keeps those fixed by every element of
\(\operatorname{Gal}(\bar K/K)\). It models all of \(D(K)\). The
fixedness test applies the field automorphism to each representative.
`localOrders` uses the two cardinalities at each completion \(K=F_v\).

The gauge measure on a component reached by a local point is transported
by translation from \(I^\circ\). The complexified character modules
for \(I\) and \(I^\circ\) agree by the character sequence on pp. 408–409,
so the convergence factors and global renormalization are the same.
The extra divisor on each local component in Lemma 1.1 is \(\#D(F_v)\).
Consequently the quotient mass used for the normalization is

\[
  \prod_v
  \frac{\#(I^\circ(F_v)\backslash I(F_v))}{\#D(F_v)} .
\]

`HasLocalOrders` requires both orders to be positive and finite, with
the numerator at most the denominator and equality off a finite set.
Indeed `Nat.card` of an infinite type would be zero. `factor_eq_one`
cancels equal positive orders. `mass_bounds` uses this cancellation
to reduce the product to the exceptional set, then proves positivity
and the upper bound \(1\) by the corresponding finite product bounds.

## Haar measure and covolume

`IsQuasiTamagawa I m` specifies the scale by requiring the above local
conditions and a Weil quotient measure for \(I^\circ\to I\) of the
indicated positive total mass. The measure on \(I^\circ(\mathbb A_F)\)
has the cohomological normalization of `ConnectedTamagawa`. The
quotient measure is as in `OrbitMeasure`. This is a characterization
of the scale and does not construct local differential forms.

`HasTamagawa I m t` further requires the covolume \(t\), computed using
the logarithmic strip of `IsCovolume`. The character torsion factor
in the strip calculation concerns the split centre and is separate
from the local component divisors. `QuasiTamagawaStatement` asks for
the local order conditions, positivity of the product, a unique such
Haar measure, and a unique covolume for that measure.
