# The exchange distribution on rational GL₂

`MeasuredGLTwo.exchangeAt` is a complex linear form on the level test
space. It gives the entire proper part for `MeasuredGLTwo.component` at
radius \(t\). The ambient height coordinates specify the norm-one Haar
measure `ordinaryDatum.fibreHaar`. The quotient of the central kernel by
principal points carries the given right-invariant probability measure.
The central character is trivial on those points, and the measure for
disintegration by the central kernel is assumed compatible with the two
Haar measures.

The construction takes the measured Borel family, height action and
coefficient statements as hypotheses, as well as a Cartan frame.
It requires the standard infinite compact. The rational exchange is the
only regular proper index, with Weyl ratio \(1/2\) and inverse absolute
determinant \(1/2\), as in `MeasuredGLTwo`. Thus the linear form is
\(1/4\) times `DiscreteComponent.termAt` for this index.

`exchange_traceClass` uses `proper_finiteProfiles` for an arbitrary
spectral selection to obtain trace class of the compression on a norm-one
test. At the radius selection, `exchange_integrable` gives integrability
of the character-weighted central translate of the exchange trace.
`exchangeAt_lift` computes the linear form on any lift of the extended
test. `exchangeAt_expansion` gives the absolutely convergent sum over
its exchange support unramified outside the chosen places, with the
coefficient of each character multiplied by \(1/4\). The proof uses the
individual summand expansion and character equality under changes of lift.

These assertions require no estimates on the main term. Under the
additional hypothesis of finite main profiles at radius \(t\),
`discreteAt_eq_main_add_exchange` adds the projected main trace on the
same lift to recover the full component distribution.
