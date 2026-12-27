# Continuity and Hecke approximation for the diagonal torus

Use the central Schwartz test space of `SLTwoDiagonalSchwartz` and the
measures of `SLTwoDiagonalDistribution` for the split diagonal torus $D$
over a locally compact nontrivially normed ultrametric field. The compact
quotient has probability measure $\mu$. The proof of geometric continuity
only uses this normalization and the Borel structures. For the distribution
assume left invariance, and for spectral continuity also assume weak
regularity, closed $Z$, continuous central character, Borel orbit space
and left invariant probability on the twisting circle.

`size` is the restriction of the continuous Schwartz seminorm $s=\nu_2$.
With $b(n)=(1+|n|)^{-2}$ the pointwise bound on the order $n$ slice is
$|f(x)|\le s(f)b(n)\le s(f)$. Each order slice in the central quotient has
mass one, so the function $b$ of the order is integrable by summability
over the integers. Splitting the difference of the orbital products for
$(f,g)$ and $(f',g')$ into two terms bounds its norm by
\[
 \big(s(f-f')s(g)+s(f')s(g-g')\big)b(n).
\]
The coefficient is continuous and vanishes on the diagonal. Applying
`ContinuousDensity.of_majorant` proves joint continuity into $L^1$ for
the orbital density. Integration gives `continuous_distribution` by the
geometric identity. For a smooth unitary character the product of the
two Hecke inclusions has dense range. Thus `distribution_unique` identifies
any continuous scalar function agreeing on all Hecke pairs with this
distribution on all Schwartz pairs.

`orbitTransform` expresses the simultaneous character transform in the
coordinates $(\tau,z)$ of `SLTwoDiagonalTrace`. For each test it is
continuous in these parameters by discreteness of the unit character
labels and continuity of the lattice Fourier series. The spectral
self-product is integrable and its integral equals the distribution on the
same test repeated twice. This gives continuity at zero of that integral.
`ContinuousDensity.of_pair` then proves `continuousDensity_spectral`, joint
continuity into $L^1$ of the orbit measure for the entire spectral density.
In particular either density converges in $L^1$ under approximation of
both tests in the Schwartz topology.
