# Fourier synthesis on one orbit of the split diagonal torus

Let $F$ be a locally compact nontrivially normed ultrametric field, and
choose a uniformizer. Write $D$ for the diagonal torus in $\mathrm{SL}_2(F)$
and $U$ for the norm-one units. The splitting `diagonalSplit` gives
coordinates $(n,u)\in\mathbb Z\times U$. Let $Z\le U$ and let $\zeta$ be a
character on its image in $D$. Fix a continuous character $\rho$ of $U$
whose restriction to $Z$ agrees with $\zeta$ under the embedding.

`synthesize` constructs a central Schwartz test on $D$ from a smooth
function $b$ of the twist variable $z\in\mathbb T^{\mathrm{Unit}}$.
With invariant probability measure $\nu$ on this circle, it is the wave

$$
 f(n,u)=\widehat b(n)\overline{\rho(u)},\qquad
 \widehat b(n)=\int b(z)z(*)^n\,d\nu(z).
$$

Here the integer frequency denotes the constant function on `Unit`.
For an invariant probability measure $\mu$ on $U/Z$ and the quotient
measure `diagonalMeasure` on $D/Z$, `character_synthesize` proves

$$
 T_f(\tau,z)=\mathbf 1_{\tau=\rho}\,b(z)
$$

for every character label $\tau$ with the prescribed restriction.
The character integrated against $f$ is $\tau(u)z(*)^{-n}$, as in
`SLTwoDiagonalCharacters`. Both quotients carry Borel measurable spaces.

## Construction and verification

The formula is derived from the splitting and the transform in
`SLTwoDiagonalTrace`. The restriction of $\rho$ gives the inverse central
equivariance. To obtain a fixed level, use van Dantzig's theorem to choose
a compact open subgroup on which the twist of $\rho$ by $1$ takes values
within $1/2$ of $1$. Every power stays there, so the character is trivial
on the subgroup. Compactness also forces its order coordinate to be zero.
This proves bi-invariance of `wave` for any sequence of coefficients.

The decay estimate `norm_torusFourierCoeff_le_rpow` applies with an
integer derivative order at least the real exponent of each Schwartz
seminorm. Bounds for $b$ and its iterated circle derivative give a
uniform bound after multiplication by $(1+|n|)^r$. The unit character
has absolute value one, so the resulting wave belongs to `Schwartz`.

On each order slice the integrand on $U/Z$ is
$\widehat b(n)\overline{\rho(u)}\tau(u)$. If its integral is nonzero,
translation by each unit forces $\tau(u)=\rho(u)$. For $\tau=\rho$ the
integral is $\widehat b(n)$ by probability normalization. Finally
`character_eq` expresses the trace as the lattice series, and
`hasSum_torusFourierCoeff_mul_conj_of_isSmooth` from
`TorusFourierInversion` sums it with the inverse power of $z(*)$.
