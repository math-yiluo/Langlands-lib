# Ordinary spectral stabilization

`OrdinaryStatement` compares the two expressions in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.1(1), p. 1241, with their ordinary specializations. It is an equivalence of distribution identities for the same family of endoscopic data and stable transfers. Applied to an exhaustive family with the discrete coefficients in `SpectralStabilizationStatement`, it gives the ordinary formula.

Use the rational origin \(1\) in \(G\), with identity automorphism and \(\omega=1\). The normalized extension of each representation acts by the identity at this origin. This normalization is needed because the covariance equation alone permits scalar multiples. `ordinaryCharacter` is the finite-rank trace on the full representation space of the integral of the ordinary action against the test. The statement identifies it with the twisted character defined on the test-generated core. `ordinaryTrace` sums these values in the order of X.5.3(v), first over the representations at an infinitesimal character and then over the infinitesimal characters.

On the dual side the matrix L-group has the identity twist and the prescribed cocycle is trivial. Each representative may have a cocycle only locally cohomologous to the trivial one, as in `GlobalStandardEndoscopicDatum`. The reductive model and diagonal Cartan hypotheses are those of the coefficient comparison. For each datum the coefficient of VI.5.1 (p. 693) then agrees with Arthur's expression and the relative Tamagawa coefficient
\[
 \tau_1(G)\tau_1(G')^{-1}|\operatorname{Out}_G(G')|^{-1}.
\]
`ordinaryDistribution` uses this last coefficient. The normalization of the centres and outer groups is that of [the ordinary coefficient comparison](../../Coefficient/Ordinary.md). The same stable source transfers occur on both sides of the specialization.

For the discrete operator model the statement also checks that the induced central action, central character and determinant are trivial and the action is the canonical right regular action when the main isometry is the identity. This uses the normalization of `Conventions.TrivialTwistSpectralStatement`.
