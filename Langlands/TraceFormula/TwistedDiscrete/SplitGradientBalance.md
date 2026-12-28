# Cancellation of the radial first derivatives

Let $H$ be the Iwasawa height for a standard parabolic $P$ with maximal
compact subgroup $K$. Write $v$ for a vector in the parabolic height
space. `IsNormOneHeightAxis` means that $H(G(\mathbb A)^1)$ lies in
$\mathbb R v$. This definition allows the image to be zero.

`isNormOneHeightAxis_corootHeight` proves this property when there is
at most one relative simple root and $v$ is a nonzero scalar times the
sum of the relative coroots. It assumes an Iwasawa decomposition for
the minimal parabolic with the same $K$. The minimal height of a
norm-one point belongs to the ambient coroot span. Its image under
`splitDual` is $H$, and `splitDual_eq_sum_relativeCoroot` expresses
this image in relative coroot coordinates. A function on the index set
is constant, including when the set is empty.

`HasSplitHeightGradient.balanced` assumes the split gradient identity
for $h=\ell\circ H$, the axis property, $\ell(v)=1$, and directional
flows $c_i$ in the norm-one subgroup, embedded at infinity. For $g$ fixed,
put $q_i(t)=h(gc_i(t))-h(g)$. Iwasawa decomposition expresses the
height increment as $H(kc_i(t))$ with $k\in K$. This is a multiple of
$v$ because $K$ lies in the norm-one subgroup. Applying $\ell$ identifies
the multiple as $q_i(t)$.

Smoothness follows by pairing $H$ with a real parameter and taking the
real part of the smooth complex pairing on the archimedean slice.
Translation of the flow parameter identifies the second derivative of
$q_i$ at zero with the iterated right derivative of $h$. Thus
`HasSplitHeightGradient.squared_speed` gives $\sum_i q_i'(0)^2=1$,
and `HasSplitHeightGradient.divergence` gives
$\sum_i q_i''(0)=-2\rho_P(v)$. For a split-equivariant automorphic
section $\varphi$, positive split translation of logarithm $tv$ acts
by $\exp(t\rho_P(v))$. The gradient identity therefore gives
$\sum_i q_i'(0)Y_i\varphi(g)=\rho_P(v)\varphi(g)$, where $Y_i$ is the
right derivative along $c_i$. The two drift contributions cancel by
`RadialPathBalance.of_gradient`, giving `BalancedHeightFlows`.
