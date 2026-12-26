# Joint integration of the normalized GL₂ exchange

For the rational group GL₂, fix measured induction data as in `MeasuredGLTwo`,
the height coordinates and profile \(b\), the radius \(t\), and a norm-one
test \(g\) with the standard archimedean compact. Use the right invariant
probability measure on the quotient of the central kernel by the principal
subgroup, and Lebesgue measure on the Euclidean frequency space. The quotient
measure for central projection is compatible with the fibre Haar measure and
the central Haar measure.

`exchangeIntegrand` evaluates the proper frequency trace for label \(a\) on
the translate of \(g\) by the chosen representative of \(q\), and multiplies
it by the central character of that representative. Its normalization includes
the exchange weight \(1/4\). In `exchangeIntegrand_absolute`, each integrand
and the pointwise sum are integrable for the product measure. The integrals
of the norms are summable, and the integrals sum to the integral of the sum.

The proof factors each integrand by `proper_sum` and `properBlockTrace_spec`.
The frequency factor is \(\widehat b/4\). The other factor is the trace of
the translated spectral slice times a unit complex number. The estimate in
`term_slice_majorant` gives a summable bound independent of \(q\). Integrating
the norms of the products gives a summable family since the quotient has
mass one. Outside the countable support of the bound the integrands vanish
everywhere, so the countable integral interchange applies even for an
arbitrary label type.

`exchangeIntegrand_hasSum` evaluates this sum as `exchangeAt` when \(g\)
projects to the extended test, the outside level agrees and the outside
algebra is spherical. Fubini's theorem integrates first in frequency.
`integral_tsum_properFrequency` identifies the inner integral up to the
central phase, and `normalizedExchangeRadius_average` evaluates the resulting
average. This calculation concerns only the proper term.
