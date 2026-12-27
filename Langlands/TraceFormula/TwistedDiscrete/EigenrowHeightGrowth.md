# Common height growth for represented eigenrows

`HasPolynomialHeightBound` records a bound $|f(g)|\le C H_\rho(g)^r$ for
the adelic matrix height, with a specified natural number $r$ and some
nonnegative $C$.

`exists_eigenrow_heightBound` fixes any positive-dimensional closed matrix
embedding and the induction data. One degree works for every represented
eigenrow, including all levels, frames and eigenvalues. The constant may
depend on the row. This internal estimate uses `adelicReproducingKernel`
for the smooth, compact-finite, centre-finite automorphic representative.
Since it represents the given vector on the canonical quotient, the
reproducing convolution is `canonicalL2Smoothing` of that vector. The
exponent in `exists_uniform_canonicalL2Smoothing_bound` is independent
of both kernel and vector. Their contribution to the bound is absorbed
in the constant.

`HasPolynomialHeightBound.constantTerm` retains the degree under averaging
along the unipotent radical of a standard parabolic when the function is
left invariant by its rational parabolic. The proof specializes the estimate
of `AdelicParabolicConstantTermGrowth` to a fixed degree. Compactness of the
unipotent quotient gives representatives of bounded height after rational
translation. Submultiplicativity bounds the resulting integrand by the same
power of $H_\rho(g)$ times a constant, and the measure is a probability.
`exists_eigenrow_constantTerm_heightBound` applies this to the minimal
index of the canonical standard family. The composite unipotent inclusion
identifies that average with the minimal constant term in the trace formula.
