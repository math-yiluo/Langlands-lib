# Transfer of the trace estimate to the inducing space

The theorem `inducingTrace` proves `InducingTraceStatement`.

## Hilbert–Schmidt tests

`hasHilbertSchmidtTests` derives `HasHilbertSchmidtTests ρ` from
`CanonicalDiscreteTraceClass` on the Levi. It applies
`hasHilbertSchmidtTests_of_sections` from `InducedHilbertSchmidt`, whose
second hypothesis is that every normalized Levi section of an inducing form
lies in the discrete spectrum of the Levi. That hypothesis is supplied by
`leviSection_mem_discreteSpectrum` from `LeviSectionSpectrumProof`, for each
inducing form and each point of the maximal compact subgroup. With the sections
in the discrete Levi subspace, `hasHilbertSchmidtTests_of_sections` compresses
the Hilbert–Schmidt operator-valued kernel obtained from the Levi trace-class
hypothesis to the induced action of each smooth compactly supported test.

## The three conclusions

`inducingTrace` takes this Hilbert–Schmidt property as the first conclusion
and draws the other two from it.

* The right action is isometric and strongly continuous by the components
  `norm` and `continuous` of `X.IsRightAction ρ`, and the ambient group is
  connected reductive by `D.hG`.
* `exists_compact_adaptedFrame` (in `ResidualTraceClass`), applied to `D.hG`
  and the smooth dimension `D.hsmooth`, chooses a compact subgroup of the
  infinite adelic points and an `AdaptedFrame` for it.
* `inducedCentre` (the proof of `InducedCentreStatement`) shows that the
  positive split centre `RestrictionSplitCentre.canonicalSubgroup F G` of the
  ambient group acts trivially.

With these data, `HasHilbertSchmidtTests.countedSpectrum` in
`HilbertSchmidtCount` builds the counted discrete spectrum from the polynomial
eigenrow bound of Hilbert–Schmidt smoothing. Independently,
`HasHilbertSchmidtTests.traceClass` writes each test as a finite sum of
convolutions by adelic Dixmier–Malliavin factorization and uses that a product
of two Hilbert–Schmidt operators is trace class. This gives, for each smooth
compactly supported test, a trace-class operator acting by the vectorwise
integral against Haar measure, as stated.
