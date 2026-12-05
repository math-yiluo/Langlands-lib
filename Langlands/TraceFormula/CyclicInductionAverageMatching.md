# Orbital matching after averaging over positive scalars

`inductionAveragedOrbitalIntegral_matching` compares the ordinary and
weighted orbital integrals of the positive-scalar averages for a directly
matched rational regular semisimple pair. The norm-one centralizer measure
on the target is the pushforward of the source measure under
`inductionNormOneCentralizerEquiv`. The measures on the two norm-one
quotients are compatible with these centralizer measures.

The norm-one decomposition expresses each full centralizer as the product
of its positive scalar group and its norm-one centralizer. Under induction
the two factors map by `positivePointInductionEquiv` and
`inductionNormOneCentralizerEquiv`, respectively. The pushforward of the
source positive Haar measure is a positive multiple of the target positive
Haar measure. This multiple enters the full centralizer measure comparison.

For each fixed positive scalar, `inductionFullOrbitalIntegral_matching`
applies to the translated test functions. Fubini expresses the integrals of
the averages as integrals of these slice integrals. Changing the positive
scalar variable cancels the positive Haar multiple. The remaining factor
is `NH.scalar / (inductionWeilHaarScalar K L m * NG.scalar)` in real
coefficients. The factor `inductionWeilHaarScalar` accounts for the comparison
of ambient Haar on the Weil restriction with Haar transported from \(L\).
This gives the positive-center measure comparison for the adelic matching
argument of Henniart–Herb, §7.7.
