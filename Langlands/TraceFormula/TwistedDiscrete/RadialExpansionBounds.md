# Rate bounds from square integrability on opposite rays

`HasRadialL2Bound d u` requires both \(u(t)\) and \(e^{-dt}u(-t)\) to be square-integrable for \(t\ge0\). If \(u\) is continuous, square-integrable on the forward ray, and \(\lvert u(-t)\rvert\le C e^{bt}\) for \(t\ge0\), `HasRadialL2Bound.of_growth` gives this property for any \(d>b\). It bounds the squared norm of the weighted reverse function by the integrable exponential \(C^2 e^{2(b-d)t}\).

For the finite expansion `radialExpansion` with distinct complex rates, `HasRadialL2Bound.zero_outside` shows that every coefficient polynomial outside the open strip
\[
  0<\Re r_j<d
\]
vanishes. Apply `squareIntegrableExponentialPolynomial` first to the forward exponents \(-r_j\). The weighted reverse function has exponents \(r_j-d\) and polynomial factors \(p_j(-t)\). These exponents also remain distinct. A second application followed by the injectivity of reflection on polynomials gives the other inequality. Thus `HasRadialL2Bound.restrict` preserves every value upon restricting the sum to `radialStrip r d`, even if the strip is empty.

`HasRadialL2Bound.ae_of_prod` deduces the two ray estimates almost everywhere from square integrability against the product of ray and boundary measures. It applies Fubini to both squared norms. For a finite expansion, `radialExpansion.restrict_ae_of_growth` combines the forward product estimate with an almost-everywhere backward bound. Its constant may depend on the boundary point. The common exponent bound gives a single finite set of indices and, outside one null set, equality of the sums for every real time.
