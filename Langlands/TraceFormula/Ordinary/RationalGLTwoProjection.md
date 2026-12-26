# Central projection of the rational GL₂ exchange

Fix height coordinates and a Cartan frame as in `RationalGLTwo`. Take a
central datum with Haar measure on the central height kernel, a character
trivial on the principal points of that kernel, Borel quotient structures
and compact principal quotient. For the proper distribution the infinite
compact in the test data is the standard one.

`component` uses the measured Borels and proved Weyl calculation of
`RationalGLTwo`. Its measures are `ordinaryDatum.fibreHaar`, the normalized
`principalProbability` and the compatible `ambientQuotient`. Thus the
central character average uses mass one on the principal quotient, while
the measure of the norm-one group is fixed by the height splitting.

For a level \(B\), `properAt` is the linear map given by the projected
exchange including the factor \(1/4\). Write \(g\) for any norm-one lift
whose central projection is the extension of \(f\) by the unit outside
the level's places. By `properAt_lift` the weighted projected trace on
every such \(g\) is `properAt` applied to \(f\).

`properAt_expansion` proves traceability on the support and the expansion
\[
  \mathrm{properAt}_t(f)
   =\sum_{\pi\in\mathrm{support}_t(B)}
      \bigl(a_{\rm disc}(\pi)-m(\pi)\bigr)\operatorname{tr}\pi(g).
\]
Here \(m\) is the main coefficient. `support` imposes radius \(t\),
the central character, a nonzero outside fixed space and a nonzero
difference of coefficients. The proof uses `RationalGLTwo.expansion`
for traceability, then reindexes `MeasuredGLTwo.exchangeAt_expansion`
by the identity on classes, using `correction_ne_zero` in both directions.

For matching outside levels and a spherical outside algebra,
`properAt_normalized` equates this value to the central average of the
normalized proper radius sum for every height profile. It also identifies
the value with the integral of the label sum and the sum of the label
integrals over the principal quotient times Euclidean frequency space.
The sum of the integrals of the norms is finite. The proof combines
`normalizedExchangeRadius_average` with the absolute convergence and
sum identities of `MeasuredGLTwoFubini`. All these conclusions for the
proper contribution are independent of estimates on the main term.

`normalizedAverage_sub_main` also assumes finite profiles for the main
term at this radius. `finiteProfiles_of_main` then gives estimates on all
lifts. Apply `normalizedAverage_lift` to the full `NormalizedDiscrete.atRadius`
comparison. The Haar scalar relative to the chosen fibre measure is one.
The resulting average equals the ordinary discrete distribution, and
subtracting the projected main trace gives `properAt` by the two-term
formula `discreteAt_eq_main_add_exchange`.
