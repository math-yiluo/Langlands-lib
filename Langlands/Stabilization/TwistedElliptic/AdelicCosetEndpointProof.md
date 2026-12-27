# Proof of the twisted endpoint statement

`Langlands.Stabilization.TwistedElliptic.adelicCosetEndpoint` proves
[`AdelicEndpointStatement`](AdelicCosetEndpoint.md) by applying
`existsUnique_endpoint`, which proves that every
adelic point `c : AdelicCoset (stableι hG θ p)` of the fppf quotient $I\backslash G$
has exactly one twisted endpoint in the sense of `AdelicCoset.HasEndpoint`.
This is a point
$\delta\in G(\mathbb A_F)$ whose pullback along every local representative $x$ of $c$
over $u:U\to\operatorname{Spec}\mathbb A_F$ is $x^{-1}\,p\,\theta(x)$. This is the
construction of Labesse (2004), V.2, p. 524, of the element attached to an adelic
point of the homogeneous space. The argument uses only that $I$ is fixed by
$\operatorname{Int}(p)\circ\theta$, so neither quasi-semisimplicity of $p\theta$ nor
connectedness of $I$ enters.

Here $G$ is a group scheme over a number field $F$ with
`hG : IsConnectedReductive G`, $\theta$ an automorphism of $G$, $p\in G(F)$, and
$I$ the stable centralizer with its inclusion `stableι hG θ p`.

## Helper results

* `AdelicCoset.twistedConjugate θ p x` is the point $x^{-1}\,p_U\,\theta(x)$ of
  $G$ over a test $U$, where $p_U$ is the constant point `G.constantPoint p U`.
  `comp_twistedConjugate` shows that it commutes with change of test scheme. The
  group operations on points are natural, and so are constant points
  (`constantPoint_naturality`).
* `AdelicCoset.comp_adelicPoint` shows that for every $u:U\to\operatorname{Spec}\mathbb A_F$,
  the pullback of `adelicPoint p` is the constant point $p_U$. Both are $p$
  precomposed with a morphism into the terminal object `Over.mk (𝟙 _)`, using
  that `rationalCoeffEquiv` is precomposition with `ringTestSelfIso`.
  Consequently (`AdelicCoset.hasEndpoint_iff`) `c.HasEndpoint θ p δ` says exactly
  that $\delta\circ u$ equals `twistedConjugate θ p x` for every local
  representative $x$ over $u$.
* `AdelicCoset.stableι_fixed` shows that every point $h$ of the stable centralizer satisfies
  $(\operatorname{Int}(p)\circ\theta)(h)=h$. Indeed `stableι` is
  `AffineHomImage.inclusion` followed by the closed representative
  `Centralizer.full`, whose range is `endomorphismFixedSubgroup (adjointAt θ p).hom`.
* `AdelicCoset.twistedConjugate_mul_of_mem` shows that if $h$ is a point of $I$, then
  $(hx)^{-1}p_U\theta(hx)=x^{-1}p_U\theta(x)$. By `comp_innerIso_hom` the fixed
  point condition reads $p_U\,\theta(h)\,p_U^{-1}=h$, that is
  $h^{-1}p_U\theta(h)=p_U$, and the identity follows since $\theta$ is
  multiplicative on points.
* `AdelicCoset.twistedConjugate_eq_of_mem` shows that two local representatives $x,y$ of
  $c$ over the same $u$ have the same twisted conjugate, because $yx^{-1}$ is a
  point of $I$ by the `coset` field and $y=(yx^{-1})x$.
* `AdelicCoset.cancel_left_epi` shows that a morphism of `Over S` whose underlying scheme
  morphism is an epimorphism can be cancelled on the left.

## The proof

Write $fg$ for $g\circ f$, following the order of Lean's `≫`.
The `localSection` field gives $u_0:U_0\to\operatorname{Spec}\mathbb A_F$ flat,
surjective and locally of finite presentation, and a local representative $x_0$
over $u_0$. A flat surjective morphism of schemes locally of finite presentation
is an effective epimorphism (an instance in Mathlib), so the underlying morphism of
$\varphi_0=$ `twistedConjugate θ p x₀` descends along $u_0$ once it equalizes
every pair $g_1,g_2:Z\to U_0$ with $g_1u_0=g_2u_0$. For such a pair, regard $Z$
as an object over $\operatorname{Spec}F$ through $g_1$. Both $g_1$ and $g_2$
become morphisms to $U_0$ with the same composite to
$\operatorname{Spec}\mathbb A_F$, the `pull` field makes $g_1x_0$ and $g_2x_0$
local representatives over that composite, and their twisted conjugates
$g_1\varphi_0$ and $g_2\varphi_0$ agree by `twistedConjugate_eq_of_mem`. The
descended morphism `EffectiveEpi.desc` is a morphism over $\operatorname{Spec}F$
(checked after cancelling the epimorphism $u_0$), giving $\delta$ with
$u_0\delta=\varphi_0$.

To see that $\delta$ is an endpoint, let $x$ be a local representative over
$u:U\to\operatorname{Spec}\mathbb A_F$. On the fibre product
$W=U\times_{\mathbb A_F}U_0$ with projections $p_1,p_2$, the points $p_1x$ and
$p_2x_0$ are local representatives over the same morphism $p_1u=p_2u_0$, so
$$
p_1\,(u\delta)=p_2\,u_0\,\delta=p_2\,\varphi_0=p_1\,\text{twistedConjugate}(x).
$$
The projection $p_1$ is a base change of $u_0$, hence flat, surjective and locally
of finite presentation, hence an epimorphism, and cancelling it gives
$u\delta=$ `twistedConjugate θ p x`.

Uniqueness follows because two endpoints $\delta,\delta'$ satisfy
$u_0\delta=\varphi_0=u_0\delta'$, and $u_0$ is an epimorphism.

## Source

J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
Jussieu 3 (2004), V.2, p. 524.
