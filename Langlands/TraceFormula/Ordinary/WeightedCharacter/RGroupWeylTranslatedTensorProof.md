# Tensor factorization for translated comparisons

`RGroup.weylTranslatedTensor` proves `RGroup.WeylTranslatedTensorStatement`.
The two parabolics first become parabolics of the same Levi by translating
the source by the given element of the compact subgroup.

For the translation step, `translation_factors` works with semidirect
decompositions and a specified equivalence of inducing representations
after conjugation. In the product-induction tensor coordinates, the formula
`CoefficientConjugation.leviCoefficientLeftTranslation_tmul` translates the
two entries of a pure tensor. Then `ActualConjugateLeviTensor.coefficientCongr_tmul`
transports them along the equivalence and the induced smooth dual
equivalence. The two resulting maps are precisely
`TranslatedStandardTensor.vectorFactor` and `TranslatedStandardTensor.dualFactor`.

The specialization to unitary parameters uses `unitaryTwistEquiv` and
`unitaryTranslation_eq`: the actual unitary translation
`ActualParabolicUnitaryTranslation.unitaryTranslation` is the left
translation followed by the transport along `unitaryTwistEquiv`, so
`translation_factors` factors it in the positive-Levi tensor coordinates
of the source and of the translated source parabolic.

The specification `ActualConjugateLeviCoherence.IsActualComparison` of an
actual comparison provides a common-Levi family on the target side,
satisfying `ActualCommonLeviCoherence.IsActualNormalizedComparison` between the translated source parabolic and
the target parabolic, and identifies the original family with
`ofCommonLevi`, its composite with the unitary translation. At the
conjugate unitary parameter, `RGroup.weylTensor` factors the common-Levi
map. `MapsTensorFactors.comp` composes two factorizations: the vector maps
compose with each other and the dual maps compose with each other.
Evaluating the family identity at the given parameter identifies the
comparison with this composite and gives the desired factorization.
