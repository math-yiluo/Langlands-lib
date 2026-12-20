# A summable bound for the GL₂ cutoff

`GeometricKernel.GLTwo.CutoffStatement` concerns the strict condition
on the Borel translates occurring in the ordinary rank-one instance of
Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 2898–2903, 5641–5656 and 9513–9519.

For $G=\mathrm{GL}_{2/\mathbb Q}$, set $A=G(\mathbb A)$ and write $\Gamma$
for the principal rational subgroup. The statement identifies `borel` as
a subgroup of $\Gamma$ corresponding to the upper triangular rational
matrices under the matrix comparison. Denote the left coset space by
$X=B(\mathbb Q)\backslash\Gamma$. The simple-root height $h$ of `GLTwo`
is continuous and left invariant by the rational Borel and the positive
split centre. For every real $t$, the indicator of $h>t$ is measurable,
bounded on compacta and left invariant by the rational Borel.

For every compact $C\subset A$ there is a summable $W:X\to\mathbb R$ with

$$
 \exp(2h(rx))\le W(r) \qquad (r\in X,\ x\in C),
$$

using the chosen representatives. For each $t$, only finitely many cosets
have $h(rx)>t$ somewhere on $C$.

This bound is derived from the spherical weights of
`Global.PrimitiveAdelicHeight`. In rank two $\rho=(1/2,-1/2)$, so
$\lambda=(3/2,-3/2)$ satisfies the gap condition in `adelicBorelWeight_summable`.
The weight with exponent $\lambda+\rho$ is $\exp(2h)$ by
`iwasawaWeight_eq_exp_sum`. The rational Borel invariance comes from the
product formula, and scalar multiplication changes both logarithmic
coordinates equally. The comparison `GeneralLinearStandardFamily.parabolicCosetsEquiv`
allows use of the rational matrix sum. The bound
`exists_iwasawaWeight_mul_le_of_isCompact` supplies one multiplier for all
$x\in C$. Finally, on the active cosets $W(r)>\exp(2t)>0$, which explains
the finite support assertion. This estimate concerns the cutoff alone.
