# Gradient identities for a standard parabolic height

Fix a standard parabolic $P$, an Iwasawa decomposition with maximal
compact $K$, and a family of smooth one-parameter subgroups at infinity.
Write $Y_i$ for their right derivatives, $H$ for the Iwasawa height and
$h=\ell\circ H$ for a scalar pairing. Let $\eta$ be evaluation at the
rational character $\det(\operatorname{Ad}|_{\operatorname{Lie}P})$,
so $\eta=2\rho_P$ in logarithmic coordinates.

`HasSplitHeightGradient` asks for a positive split path $a(t)$ of
logarithm $tv$ such that for every smooth adelic function on the
parabolic quotient $U(\mathbb A)M(F)\backslash G(\mathbb A)$,
$$
 \sum_i (Y_i h)(g)(Y_i\varphi)(g)
 =\left.\frac d{dt}\right|_0\varphi(a(t)g).
$$
The path enters $G(\mathbb A)$ through the given parabolic inclusion.
The two conclusions below assume this first-order identity and that the
curves are `DirectionalFlow`s with the given tangents.

Every real linear height pairing has smooth archimedean slices by
`realParameterPairing_surjective` and
`IsIwasawaCompact.hasSmoothHeightPairings_of_maximalCompact`.
The finite projection of $K$ is open and its finite embedding lies in
$K$. Thus all the pairings have a common level, which is preserved by
`realFlowDeriv`. Applying the gradient identity to the complexification
of $h$ gives `HasSplitHeightGradient.squared_speed`,
$\sum_i(Y_i h)^2=\ell(v)$.

For `HasSplitHeightGradient.divergence`, put
$$
 b_i=Y_i h,\qquad d_i=Y_i b_i,\qquad
 W=\exp(\eta(H))\left(\sum_i d_i+\eta(v)\right).
$$
Left translation by a parabolic element adds a constant to $h$, so
$b_i,d_i$ are left parabolic invariant. By the adelic modular character
formula for the smooth connected parabolic, $W$ transforms by the full
modular character. It is smooth at the common level and invariant under
$U(\mathbb A)M(F)$. Its split translate is $e^{t\eta(v)}W$, hence
$\sum_i b_iY_i W=\eta(v)W$. The compact factorization and unimodularity
of $G(\mathbb A)$ now allow `divergence_eq_neg_of_modular` to give
$\sum_i Y_i^2h=-\eta(v)$ everywhere. The argument requires no
assumption that the height space is one-dimensional.
