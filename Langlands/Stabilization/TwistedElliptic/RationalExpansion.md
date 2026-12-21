# Rational expansion of the elliptic trace

Use the chart \(g\mapsto g\delta_0\) at a rational quasi-semisimple
origin, with \(\theta=\operatorname{Ad}_L(\delta_0)\). In this chart
`adelicEndpoint θ p x` represents \(x^{-1}\delta x\) for
\(\delta=p\delta_0\). Its coordinate is \(x^{-1}p\,\theta(x)\).
`IsTest` uses `AdelicGroupPoints.IsAdelicTestFunction` for the
coordinate function, imposing compact support, archimedean smoothness
and open invariance at the finite adeles.

## Normalizations

`EllipticMeasures` binds each measure to its normalization.

* The ambient group has the cohomological Tamagawa normalization of
  `ConnectedTamagawa`.
* On the fixed positive split centre \(A_L\), `IsTwistedHaar` imposes
  the compatibility \(c(I_\delta,L)=1\) with all elliptic stable
  centralizers as in Labesse (2004), Lemma V.1.1 and Proposition V.1.2.
* The measure on \(I_\delta(\mathbb A_F)\) and its covolume satisfy
  `HasTamagawa`, including the local component divisors and split
  character torsion of Labesse (2001), §1.2. `tau` selects this
  covolume. `tau_eq` identifies it with any other calculation of the
  same covolume by `IsCovolume.unique`.
* On \(I_\delta(\mathbb A_F)\backslash G(\mathbb A_F)\),
  `IsOrbitMeasure` specifies the Weil quotient of the two group
  measures.

## Expansion

Following Labesse (2004), §V.1, pp. 521–524, `fixedAverage` is
\(f^0(y)=\int_{A_L}f(zy)\,dz\). For a continuous circle-valued
character \(\omega\) trivial on \(G(F)\), `orbital` uses

\[
  O_{\delta,\omega}(h)=
  \int_{I_\delta(\mathbb A_F)\backslash G(\mathbb A_F)}
       \omega(x)h(x^{-1}\delta x)\,d\dot x
\]

if \(\omega\) is trivial on \(I_\delta(\mathbb A_F)\).
Otherwise the value is zero, as `orbital_zero` proves by simplifying
the defining branch. In the integral branch, `orbitIntegrand` uses
a representative of the coset. `OrbitalConverges` requires agreement
with the displayed integrand for every representative and integrability.

`ellipticTrace` defines \(T_e\) by the right side of Proposition V.1.2,

\[
  J(L)\sum_{\delta\in\Gamma_e^L}
    \frac{\tau(I_\delta)}{\iota_G(\delta)} O_{\delta,\omega}(f^0).
\]

`IsGamma` specifies the representatives of rational conjugacy classes.
Here `jacobian` is the absolute determinant on the split quotient
and `iota` is the rational index of the stable centralizer in the full
centralizer. The definition uses this expansion directly. The kernel
interpretation on \(A_G G(F)\backslash G(\mathbb A_F)\) in pp. 521–522
also assumes triviality on \(A_G\). No kernel identity is asserted here.

Under the invertibility condition `SplitRegular` of p. 521,
`RationalExpansionStatement` asks for existence of the measures and
representatives, integrability of the fixed-centre averages, descent
and convergence of the contributing orbital integrals, summability
of the rational expansion, and independence of the resulting value
from both choices. These conditions concern every elliptic class,
including those outside the strongly regular locus.
