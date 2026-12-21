# A summable bound for the GL₂ cutoff: proof

`GLTwo.cutoffStatement` proves [CutoffStatement](GLTwoCutoff.md), the
strict Borel cutoff for $G=\mathrm{GL}_{2/\mathbb Q}$ in the ordinary
rank-one instance of Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, file `1204.2888.tex`,
lines 2898–2903, 5641–5656 and 9513–9519. The proof follows the route
sketched on the statement page. It first proves some lemmas about the
Iwasawa norms of `GL_n` over any number field $F$, in the namespace
`Langlands.Global.PrimitiveAdelicHeight`, and then applies them in rank two.

## Iwasawa norms under rational and scalar translation

Write $\|g\|_i$ for the diagonal Iwasawa norm `iwasawaNorm F n i g` of
an adelic matrix $g$, and $\log\|g\|_i$ for its logarithm `iwasawaLog`.

- `upperTriangularNorm_rationalUpperTriangular`: for a rational upper
  triangular matrix $b$, each diagonal entry is a rational unit. By the
  product formula `IdeleAbsoluteValue.full_diagonalUnits` its idele norm
  is $1$.
- `iwasawaNorm_rational_mul`, `iwasawaLog_rational_mul`,
  `iwasawaWeight_rational_mul`: `iwasawaNorm_mul_left` multiplies
  $\|g\|_i$ by the idele norm of the $i$-th diagonal entry of an adelic
  upper triangular left factor. For a rational upper triangular $\beta$
  this factor is $1$. So $\|\beta g\|_i=\|g\|_i$, and the logarithms and
  the spherical weights `iwasawaWeight F n s` are left invariant too.
- `iwasawaWeight_rational_out_mk`: let $d$ be the chosen representative of
  the coset of a rational $g$ in $B(F)\backslash\mathrm{GL}_n(F)$. Then
  $d=(gd^{-1})^{-1}g$, and `BlockShape.singletons_mem_parabolic_iff` shows
  that $(gd^{-1})^{-1}$ is upper triangular. Hence the spherical weight
  at $d$ equals the weight at $g$.
- `scalar_mem_upperTriangularSubgroup`, `iwasawaNorm_scalar_mul`,
  `iwasawaLog_scalar_mul`: the scalar matrix `AdelicGL.scalar F n a` of
  an idele $a$ is upper triangular with every diagonal entry $a$. Thus
  $\|ag\|_i=|a|\,\|g\|_i$, and every logarithmic coordinate shifts by
  $\log|a|$.
- `continuous_iwasawaLog_apply`: each logarithmic coordinate is continuous,
  from `continuous_iwasawaNorm` and positivity of the norms.

## The rank-two statement

In the namespace `Langlands.TraceFormula.GeometricKernel.GLTwo`, each conjunct of
`CutoffStatement` is a separate lemma.

- `borel_le_principal`: `borel` is the image of the rational points of
  the standard Borel parabolic. Naturality of the rational point map,
  `AdelicGroupPoints.rational_naturality`, applied to the inclusion of that
  parabolic into $\mathrm{GL}_2$, places this image in the principal
  rational subgroup.
- `mem_borel_iff`: `mem_parabolicRationalSubgroup_blockIndex_iff` for the
  shape `BlockShape.singletons 2` identifies membership in `borel` with
  membership of the comparison matrix in the parabolic subgroup of that
  shape. `BlockShape.singletons_mem_parabolic_iff` identifies that subgroup
  with the upper triangular matrices.
- `exists_rational_of_mem_borel`, `rootHeight_borel_mul`: an element $b$
  of `borel` maps under `adelicHomeomorph` to the adelic image of a
  rational upper triangular matrix, by `adelicEquiv_rationalSubgroupEquiv`.
  The height $h=\log\|\cdot\|_0-\log\|\cdot\|_1$ is therefore unchanged by
  left multiplication with $b$.
- `rootHeight_centre_mul`: by `GeneralLinearGroupPoints.mem_splitCentre_iff`
  an element of the canonical split centre is a scalar matrix
  `AdelicGL.scalar ℚ 2 a`. Both logarithmic coordinates shift by
  $\log|a|$, so their difference does not change.
- `continuous_rootHeight`: the difference of two continuous logarithmic
  coordinates, composed with the homeomorphism `adelicHomeomorph`.
- `cutoff_isLocallyBoundedInvariant`: the indicator of $h>t$ is measurable
  because $\{h>t\}$ is open. It takes only the values $0$ and $1$, so the
  constant $1$ bounds it on every compact set. It is left invariant under
  `borel` by `rootHeight_borel_mul`.

## The majorant and finiteness

Take $\lambda=(3/2,-3/2)$, the definition `cutoffExponent`. Its two
coordinates differ by $3>1$, which is the gap condition `cutoffExponent_gap`
of `adelicBorelWeight_summable`. With $\rho=(1/2,-1/2)$ (`borelRho 2`),
$s=\lambda+\rho=(2,-2)$. By `iwasawaWeight_eq_exp_sum` the weight with
exponent $s$ at the image of $x$ is
$\exp(2\log\|x\|_0-2\log\|x\|_1)=\exp(2h(x))$; this is
`exp_two_mul_rootHeight`.

`exists_summable_majorant`: let $C$ be compact. Its image under
`adelicHomeomorph` is compact, and `exists_iwasawaWeight_mul_le_of_isCompact`
gives one $M$ with $w_s(\gamma y)\le M\,w_s(\gamma)$ for all adelic $\gamma$
and all $y$ in that image. Here $w_s$ is the spherical weight with exponent
$s$. For a coset $c$ in $B(\mathbb Q)\backslash\Gamma$ set
$W(c)=M\,w_s(d)$, where $d$ is the chosen representative of the coset that
`GeneralLinearStandardFamily.parabolicCosetsEquiv` assigns to $c$ in
$B(\mathbb Q)\backslash\mathrm{GL}_2(\mathbb Q)$. The function $W$ is
summable: `adelicBorelWeight_summable` sums $w_s(d)$ over these cosets,
and composition with an equivalence keeps summability. Let $r$ be the
comparison matrix of the representative of $c$. By
`iwasawaWeight_rational_out_mk`, $w_s(d)=w_s(r)$. Hence for $x\in C$
$\exp(2h(rx))=w_s(rx)\le M\,w_s(r)=W(c)$.

`finite_active`: since $W$ is summable it tends to $0$ along the cofinite
filter, so $W(c)<\exp(2t)$ for all but finitely many $c$. If the cutoff
is nonzero at $rx$ for some $x\in C$, then $h(rx)>t$, so
$W(c)\ge\exp(2h(rx))>\exp(2t)$. Hence the active cosets lie in that
finite set.

`cutoffStatement` assembles these lemmas.
