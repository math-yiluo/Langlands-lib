# Detection of smooth sections by normalized coefficients

Let $t$ be a semistandard index over a nonarchimedean local field. Use
Weyl section comparison data, inversion-invariant quotient Haar measures
and modular normalization at each parabolic. A smooth section at $t$
assigns a product-induced vector to each actual representative $A$ of
the inducing orbit, coherently under equivalences of representatives.

`RGroup.WeylSectionDetectionStatement` says that two such sections $v,w$
are equal if for every $A$ the normalized coefficients of $v(A)$ and
$w(A)$ agree as locally constant functions on the ambient group. The
coefficient map here is `rationalSemistandardFourierFiberCoefficient`.
The assertion concerns the whole smooth section. At an individual
reducible induction there is no injectivity hypothesis on the coefficient
map.

This internal criterion comes from irreducibility of normalized induction
on a dense open set of unitary parameters and continuity of the
inverse-formal-degree pairing on the orbit. It permits comparison of
smooth Weyl transports through their effect on coefficients.
