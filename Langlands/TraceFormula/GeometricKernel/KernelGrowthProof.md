# Proof of the uniform growth of restricted rational sums

The module `Langlands.TraceFormula.GeometricKernel.KernelGrowthProof` proves
`Adelic.KernelGrowthStatement` (page [KernelGrowth](KernelGrowth.md)) as the
theorem `Adelic.kernelGrowthStatement`. The counting estimate it uses is
`Adelic.rationalSum_average_bound` in the module
`Langlands.TraceFormula.GeometricKernel.KernelGrowthBound` (page
[KernelGrowthBound](KernelGrowthBound.md)).

## Notation

$G$ is an affine connected reductive group scheme over the number field $F$,
smooth of relative dimension $d$; $A=G(\mathbb A_F)=G_\infty\times G_f$ with
`pair F G a b` the point with infinite part $a$ and finite part $b$. $Z$ is the
full positive split centre with the measure `positiveCentreHaarMeasure`, and
$h^1(g)=\int_Z h(zg)\,dz$ is the central average. For an automorphism $\theta$
of $G$, $\theta_A$, $\theta_\infty$, $\theta_f$ are the induced maps on $A$,
$G_\infty$ and $G_f$ (`adelicPointsIso F θ` and `G.affinePointsTarget θ.hom`
on the two adele rings). $\Gamma=G(F)$ is `rationalSubgroup F G`. The module
defines
$$
\texttt{twistedSum}\,h\,s\,x\,(y)=\sum_{\gamma\in\Gamma}\mathbf 1_s(\gamma)\,
h^1(x^{-1}\gamma\,\theta_A(y)),
$$
and `twistedSum_eq` identifies it with
`rationalSum Γ θ_A 1 (average hG h) s x y 1`, the function
$\Phi_{s,x}$ of the statement. For $X$ in the model space of $G_\infty$, $D_X$ is
`adelicDirectionalValue`: the derivative at $t=1$ of
$t\mapsto h(g\,t)$, $t\in G_\infty$; $D_w$ is the iterate along a word $w$.

Throughout, a function $h$ on $A$ is said to have *smooth slices* if
$a\mapsto h(\mathrm{pair}(a,b))$ is $C^\infty$ on $G_\infty$ for every
$b\in G_f$, and *right level* $L$ if $h(g\,l)=h(g)$ for $l$ in the open
subgroup $L\le G_f$.

## Elementary facts on right derivatives

- `continuous_of_slices`: continuous slices and an open right level give
  continuity on $A$. Near $g_0$ the class of $g_f$ in the discrete quotient
  $G_f/L$ is constant, so $h(g)=h(\mathrm{pair}(g_\infty,(g_0)_f))$ there.
- `directional_slices`: $D_X$ preserves smooth slices and the right level
  (the slice of $D_Xh$ is the left-invariant derivative of the slice, by
  `contMDiff_groupDirectionalValue`).
- `directional_congr`, `mvfderiv_congr`: $D_Xh(g)$ depends only on the germ
  of $h$ at $g$.
- `support_directional_subset`: the support of $D_Xh$ lies in the closed
  support of $h$. `iterated_slices` iterates the last three facts along a word.
- `directional_add`, `directional_sum`: $D_X$ is additive on finite sums of
  functions whose right orbits $t\mapsto\varphi(y\,t)$ are smooth
  (`orbit_smooth` gives this from smooth slices).

## The twist by $\theta$

`theta_pair` shows
$\theta_A(\mathrm{pair}(a,b))=\mathrm{pair}(\theta_\infty a,\theta_f b)$ (from
`Automorphic.GroupSchemeFunctions.map_pair`). Hence $\theta_f$ is continuous
(`continuous_thetaFinite`), so $L'=\theta_f^{-1}(L)$ is open, and
$y\mapsto k(u\,\theta_A(y))$ has smooth slices when $k$ does (`theta_slices`),
since $\theta_\infty$ is smooth
(`InfiniteAdelicGroupPoints.contMDiff_affinePointsTarget`). The chain rule
`directional_theta`,
$$
D_X\bigl[y\mapsto k(u\,\theta_A y)\bigr](y)=
 D_{d\theta_\infty(X)}k\,(u\,\theta_A y),
$$
follows from `groupDirectionalValue_comp_hom` for the smooth homomorphism
$\theta_\infty$, with $d\theta_\infty(X)$ the differential `mfderiv` of
$\theta_\infty$ at $1$ applied to $X$.

## Differentiation under the central integral

`central_slices` proves: if $h$ has smooth slices, right level $L$ and support
in a compact set $C$, then $h^1$ has smooth slices and
$D_X(h^1)=(D_Xh)^1$ for every $X$; `central_rightInvariant` gives the right
level $L$ for $h^1$.

Fix $b\in G_f$ and $a_0\in G_\infty$. By
`CentralAverageProof.compact_multipliers`, applied to a compact
neighbourhood of $\mathrm{pair}(a_0,b)$, there is a compact $B\subseteq Z$
such that for $a$ near $a_0$ and every function $w$ supported in $C$,
$w(z\,\mathrm{pair}(a,b))=0$ for $z\notin B$. Near $a_0$ the central integrals
of $h$ and of $D_Xh$ (whose support is again in $C$) are therefore integrals
over the compact space $B$ with the finite restricted measure. To
differentiate under this integral the module uses
`compactManifoldVectorIntegral`. It needs a smooth integrand on a product of
manifolds and a continuous parameter map from $B$. The finite part is
handled by the discrete quotient $T=G_f/L$, a zero-dimensional manifold. Put
$k(t,(a,\tau))=h(\mathrm{pair}(a\,t,\ \tau^{\mathrm{out}}))$ on
$G_\infty\times(G_\infty\times T)$ and
$e(z)=(z_\infty,\ \overline{z_f\,b})$ for $z\in B$. Then $k$ is smooth: it is
locally constant in $\tau$ and smooth in $(t,a)$ by the slices of $h$. The
right level makes $k(a,e(z))=h(z\,\mathrm{pair}(a,b))$. The result gives
smoothness of $a\mapsto\int_B k(a,e(z))\,dz$ and computes its derivative at
$a_0$ in the direction $X$ as $\int_B D_X h(z\,\mathrm{pair}(a_0,b))\,dz$. The
local equalities with $h^1$ and $(D_Xh)^1$ and germ-dependence of the
derivative give the two claims.

## Locally finite sum

`twistedSum_local`: for compact $C$, a subset $s$ and $x,y_0\in A$ there is a
finite set $S\subseteq\Gamma$ and a neighbourhood of $y_0$ on which, for every
$w$ supported in $C$, the sum defining `twistedSum w s x y` is the sum over
$S$. It is `CentralAverageProof.finite_indices` (applied to $\theta_A$, the
compact set $\{x\}$ and a compact neighbourhood of $y_0$): a term with
$\gamma\notin S$ has $w(z\,x^{-1}\gamma\,\theta_A y)=0$ for all $z\in Z$, so its
central average vanishes. The finite set does not depend on $w$, so the same
finite sum serves for $h$ and for all its derivatives.

`twistedSum_slices` combines the pieces. Near $y_0$ the sum is the finite sum
over $S$. Each term $y\mapsto\mathbf 1_s(\gamma)\,h^1(x^{-1}\gamma\,\theta_Ay)$
has smooth slices by `central_slices` and `theta_slices`. So the twisted sum
has smooth slices and right level $L'$. By germ-dependence, `directional_sum`,
`directional_theta` and $D_X(h^1)=(D_Xh)^1$,
$$
D_X\,\texttt{twistedSum}\,h\,s\,x=
\texttt{twistedSum}\,(D_{d\theta_\infty(X)}h)\,s\,x .
$$
`iterated_twistedSum` iterates this along a word $w$:
$D_w\Phi_{s,x}$ is the twisted sum of $D_{w'}h$, where $w'$ applies
$d\theta_\infty$ letter by letter.

## Assembly

In `kernelGrowthStatement`, let $f$ be the test function, with open right
level $L$ (part of `IsAdelicTestFunction`) and compact support $C=\mathrm{tsupport}\,f$.
Its slices are smooth by `isPlotSmooth_iff_contMDiff`.

- *Level, continuity and smoothness.* The common level is
  $L'=\theta_f^{-1}(L)$, open by `continuous_thetaFinite`. For each $s,x$,
  `twistedSum_slices` gives smooth slices and right level $L'$, and
  `continuous_of_slices` gives continuity.
- *Directional estimates.* `rationalSum_average_bound` gives the exponent $e$
  and, for the compact set $C$, a constant $M\ge0$. For a word $w$ the function
  $D_{w'}f$ is continuous (by `iterated_slices` and `continuous_of_slices`) and
  supported in $C$, hence bounded by some $c\ge0$. By `iterated_twistedSum`,
  $D_w\Phi_{s,x}(y)$ is the restricted rational sum of $(D_{w'}f)^1$, so
  $$
  |D_w\Phi_{s,x}(y)|\le M\max(c,0)\,H_\rho(x)^e
  $$
  for all $s,x,y$. The exponent $e$ is the same for every word, and the
  constant $B_w=M\max(c,0)$ depends only on $w$.
