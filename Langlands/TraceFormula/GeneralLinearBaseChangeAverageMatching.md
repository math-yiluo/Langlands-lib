# Matching after averaging over the positive center

`exists_positiveTranslate_localFactors` translates the two factored
tests by the positive points for `a` and `a^l` respectively. Their
components are identity at the finite places. At the places of `S`,
the ordinary translating element is the `l`-th power of the scalar
whose coefficient extension translates the twisted test. Scalar
translation of concordance gives the local matching of the new tests.
[Scalar translation](../BaseChange/ConcordantScalarTranslate.md)

`averagedOrbitalIntegral_matching` extends each given norm-one
centralizer measure by that side's normalized positive Haar measure
`αW` or `αG`. The full compatible quotient measures come from the
norm-one quotients. The full centralizer isomorphism pushes the
twisted measure to `s` times the ordinary measure, where
`αW = s • αG`. The finite exceptional set depends on the rational
pair and its conjugator. It serves for every translation because the
rational points stay fixed and the unit factors are unchanged.

Writing `OW(a)` and `OG(a)` for the norm-one integrals of the translated
individual tests, the full matching identity gives
`s κG OW(a) = κW OG(a^l)`, where `κW` and `κG` compare ambient Haar with
the normalized adelic products. Fubini expresses the average of the
twisted tests as the integral of `OW` against `αW`. Replacing `αW` by
`s • αG` supplies exactly the `s` in the matching identity. The power
substitution contributes `l^{-|I|}`. This combines finite-set matching
with `map_normalizedPositiveHaarMeasure_prod` and the Haar
change of variables in the logarithmic coordinates of the positive center.
[Full matching](GeneralLinearBaseChangeFullMatching.md)
[Positive power map](PositivePowerMeasure.md)
