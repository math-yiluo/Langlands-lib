# Polynomial moments of partial Fourier mass

`RapidMajorant` means that a real function $g$ on a Euclidean space is almost everywhere strongly measurable, nonnegative and bounded pointwise by $C_n(1+\|p\|)^{-n}$ for every natural $n$, with $C_n\ge 0$. Multiplication by a nonnegative constant preserves this property. `RapidMajorant.moment` proves integrability of $\|p\|^k g(p)$ by using the decay estimate at order $k+\dim A+1$. Taking $k=0$ gives integrability of $g$.

For a compact adelic test $f$, a smooth relative dimension and a fixed-height disintegration $S$, `Slice.rapidMajorant_frequencyMass` proves this property for the integral over the zero fibre of the absolute partial Fourier transform of the normalized split test.

The proof transfers the norms of all height derivatives to the product measure using `Datum.heightDerivative_mul_lift`. The derivatives on the ambient group are integrable by continuity and compact support. Fubini gives a common full-measure set of base points where all the derivative norms are integrable in height. On this set `fourier_le_heightBound` supplies the pointwise decay of every order. The integral over the base of the absolute value of `heightBound` is finite by the same derivative integrability. It supplies a constant independent of the frequency.

This is a quantitative consequence of the height derivative criterion and smoothness of the central lift. It concerns decay of the mass itself and does not require differentiability of its absolute-value integrand in frequency.
