# Component normalization for a stable centralizer

Let \(I\) be the stable centralizer of a rational quasi-semisimple twisted
point and put \(C=I^\circ\). The theorem `quasiTamagawa` applies
`quasiTamagawaReduction` to obtain `QuasiTamagawaStatement`. The normalization
is that of Labesse (2001), §1.2, pp. 409–411, used for the twisted elliptic
terms in Labesse (2004), §V.1, p. 523.

## Local factors

At each place \(v\), write \(r_v\) for the number of components reached
by \(I(F_v)\) and \(d_v\) for the number of Galois-fixed geometric
components. The proof of `localComponentOrders` embeds the former set
in the latter by extending scalars. Both sets are finite and contain the
identity class. The adelic map to the finite component group has open
image, and its target is compact. Outside a finite set of places, all
points supported at one such place therefore lift. Descent of fixed
components then gives \(r_v=d_v\) there. Thus `Components.mass_bounds`
gives \(0<M\leq 1\) for
\[
 M=\prod_v \frac{r_v}{d_v}.
\]

## Choosing the Haar scale

By `stableIdentityReductive`, \(C\) is connected reductive.
The proof applies `connectedTamagawaReduction` to \(C\).
Choose a torus resolution of its identity map by `identityResolution`.
The prescribed connected covolume is the order of the ambient abelianized
class group divided by the order of the localization kernel.
By `ambientClassOrder` the numerator is finite and independent of the
resolution, and by `connectedShaFiniteness` the denominator is finite.
Both sets contain the trivial class, so the ratio is positive.
It determines a unique Haar measure \(m_0\) on \(C(\mathbb A_F)\).

Take an initial Haar measure \(m\) on \(I(\mathbb A_F)\).
By `orbitMeasure` the quotient by the image of \(C(\mathbb A_F)\) is
compact and carries a unique compatible quotient measure \(q\). Its total
mass \(Q\) is finite by regularity and compactness and positive because
the measure is nonzero. Multiplying \(m\) and \(q\) by \(M/Q\) preserves
compatibility with \(m_0\) and gives the prescribed quotient mass.

For uniqueness, the connected scale is fixed. Two ambient Haar measures
are proportional, and uniqueness of the compatible quotient measure
forces their quotient measures to have the same proportionality factor.
Both have mass \(M>0\), so this factor is one. This is `IsQuasiTamagawa.eq`.

## The Tamagawa number

`stableCovolume` gives a positive covolume at the resulting Haar scale.
Its strip formula includes the order of the torsion in the rational
character group of \(I\). `IsCovolume.unique` compares any two values
using a common character basis modulo torsion and a common fundamental
domain for the rational points. This proves uniqueness of the number
in `HasTamagawa`.
