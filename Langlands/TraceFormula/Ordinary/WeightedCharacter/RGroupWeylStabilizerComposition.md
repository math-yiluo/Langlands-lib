# Composition of stabilizer terms on the Fourier fiber

Fix a semistandard index $t$ and an inducing representative $A$ over a
nonarchimedean local field. Use Weyl section comparison data, modular
normalization at every parabolic and inversion-invariant quotient Haar
measures satisfying `SourceMeasure.IntrinsicQuotientNormalization`.
The split components are affine with normal rational image, and the
split valuation image at the chosen index has finite index.

For a compact Weyl lift $n$ from the parabolic of $t$ to itself, let
$T_n$ be `RGroup.stabilizerTerm` on the product-induced fiber at $A$.
This is the normalized comparison followed by return along an inducing
equivalence when $n$ fixes the inducing class. Otherwise $T_n$ is zero.

`RGroup.WeylStabilizerCompositionStatement` asserts the following laws.

* Lifts representing the same left Levi Weyl class give equal operators.
* The identity lift fixes the class of $A$ and acts by the identity.
* If $m$ and $n$ fix the class of $A$, their product fixes it and
  $T_{mn}=T_m\circ T_n$.

This is an internal consequence of detection of smooth sections by
normalized coefficients, coefficient transport, conjugation of inducing
representatives and the existence of smooth sections with prescribed
value. The multiplication law is exact on the product fiber. Its passage
to individual operators on normalized induction can introduce scalars.
