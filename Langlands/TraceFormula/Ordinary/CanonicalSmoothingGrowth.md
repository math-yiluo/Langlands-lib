# Common growth exponent for canonical quotient smoothings

`IsCanonicalSmoothing φ` means that $φ$ is the right convolution of the
pullback of a canonical quotient $L^2$ class by an adelic test function.
This is a pointwise equality on the adelic group.

For a connected reductive group and a positive-size closed matrix embedding,
`exists_exponent_of_canonicalSmoothing` gives a single natural number $m$
such that every such function satisfies

$$
|φ(x)| \le C_φ\,\operatorname{adelicSourceNorm}(x)^m.
$$

The proof refines `exists_canonicalL2Smoothing_bound` in
`Langlands.Global.AdelicCanonicalL2Smoothing`. Choose the exponent from
`canonicalSubgroupConjugateGrowth` before choosing any test. The convolution
kernel represents evaluation of a smoothing by an inner product. Its squared
norm is controlled by the mass of the conjugate of the product of the test
support with its inverse. The mass estimate bounds this by a constant times
the $m$-th power of the matrix height. The height is at least one, so the
same exponent suffices for the norm. Cauchy–Schwarz and the scalar comparison
of height with source norm give the stated estimate.

For a finite-level plot-smooth rational function with this property,
`IsCanonicalSmoothing.derivative` transfers each enveloping derivative to the
kernel by `adelicRightConvolutionEnveloping` on every infinite slice. Thus
`exists_uniformGrowthExponent_of_canonicalSmoothing` gives a common growth
exponent for all such functions and all their derivatives. The constants may
vary with both.

`isCanonicalSmoothing_of_reproduction` applies to a left-invariant
representative of a canonical quotient class satisfying a finite convolution
identity. Combine the test functions with the coefficients in the identity.
The convolution kernel lemma gives integrability of every summand, so the
finite sum can be taken inside the integral. The coefficients can be arbitrary
complex numbers.
