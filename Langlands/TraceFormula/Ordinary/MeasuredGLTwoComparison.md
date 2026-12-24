# The proper normalized radius sum for rational GL₂

`MeasuredGLTwo.normalizedExchangeRadius` takes the proper part of the
normalized trace for the height extension of a norm-one test. At each
label it integrates the Weyl-weighted proper frequency trace, then sums
over the full family's `LabelFibre` at radius \(t\). The normalization is
height zero with the Haar measure `ordinaryDatum.fibreHaar` on the kernel
of the height map.

The input to the comparison is the measured GL₂ data of
`MeasuredGLTwoExchange`, including the family, height action and coefficient
statements, the Cartan frame, the height coordinates and the standard
infinite compact. The height profile has value one at zero.

* `integral_exchange_label` uses trace class of the norm-one exchange
  compression for one label. `AtZero.heightProper_of_traceClass` supplies
  the Fourier transform of the profile as a scalar factor. The unique
  proper index has weight \(1/4\). Fourier inversion at zero gives the
  integral as \(1/4\) times the norm-one trace.
* `translated_exchange_label` obtains the required trace class on each
  central translate from finite exchange profiles.
  `normalizedExchangeRadius_hasSum` then proves absolute convergence
  over the labels and identifies the sum with \(1/4\) times
  `DiscreteComponent.termLabels` for the exchange.
* `normalizedExchangeRadius_average` assumes that the outside levels
  match the test and satisfy `OutsideAlgebra.SphericalOff`. It proves
  integrability after multiplication by the central character and
  identifies the average over the principal quotient with
  `MeasuredGLTwo.exchangeAt`. The proof uses the coverage of the
  individual term in `DiscreteComponent.termLabels_average` and the lift
  formula for `exchangeAt`.

The comparison holds for any norm-one lift of the adelic unit extension.
It evaluates the proper contribution separately, so it uses no estimate
for the discrete main term.
