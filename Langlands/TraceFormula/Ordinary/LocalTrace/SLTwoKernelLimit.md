# The signed volume distribution from three kernel truncations

Fix a nontrivially normed locally compact ultrametric field, a uniformizer with logarithmic step $s>0$, and group Haar measure. Write $K(T)$ for the diagonal kernel integral `productTruncatedKernel` for a two-copy Schwartz test. Write $U$ for `productOrbitalIntegral`, the unweighted split integral, and $J$ for the signed volume expression `productDistribution` in `SLTwoProductVolume`. The latter two use auxiliary measures with norm-one torus mass one and the Weil quotient formula.

## The main term

`kernelExpansion` is the affine exponential polynomial
$$
  A(T)= (U/s)T + J + U/2.
$$
The proof of `tendsto_sub_kernelExpansion` uses the finite truncation identity `productTruncatedKernel_eq_unfolded`. The elliptic cutoff integral tends to the elliptic integral. The integrated split error tends to zero by `integral_torusError_tendsto`, using absolute integrability of the unweighted and volume-weighted split densities. On the regular ray $|T|=T$, so removal of these two errors leaves precisely $A(T)$. By `expPolynomial_unique`, `eq_kernelExpansion_iff` characterizes this polynomial among all finite-order exponential polynomials on the logarithmic subgroup, for every $0<\delta\le 2$.

## A limit without auxiliary measures

For the test transported from `SphericalProduct` by the value-preserving `sphericalProductEquiv`, `regularizedKernel` takes the values
$$
  2 K(ns) - \tfrac12\bigl(K(2ns)+K((2n+1)s)\bigr).
$$
This combination is derived here from the affine expansion. For any affine polynomial it equals the value at $-s/2$, which can lie outside the lattice. Only the three positive-direction lattice samples enter the limit. `tendsto_halfStep` proves convergence by taking the same linear combination of the three errors. Substitution of $A$ gives $J$ because the slope term cancels the half-mass correction.

`kernelDistribution` takes this pointwise limit. `exists_normalized_weil` supplies auxiliary measures to prove linearity and continuity by comparison with `sphericalDistribution`. The definition of the limiting values uses only the kernel, the group measure and the chosen step. `kernelDistribution_eq` proves equality for every compatible pair of auxiliary measures, and `kernelDistribution_tensor` gives the signed volume geometric formula for $f\otimes\overline g$ with height measure $s^{-1}\,dT$. This is a geometric calculation for the nonarchimedean rank-one model.
