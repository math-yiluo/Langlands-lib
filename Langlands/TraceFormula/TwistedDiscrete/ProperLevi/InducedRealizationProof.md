# Right translation on the full discrete inducing space at zero

`inducedRealization` proves `InducedRealizationStatement`. Fix the inducing
parabolic $X$ and put $H=G(\mathbb A_F)$, $\Gamma_P=U(\mathbb A_F)M(F)$.
Write $V$ for the ambient $L^2$ space on $K\times M(F)\backslash M(\mathbb A_F)$
with measure `X.measure`, and $W$ for its closed subspace `X.Space`. Denote
Iwasawa restriction by $r$, so that $rv(k,[m])=v(mk)$ with the prescribed
choice of representative. A section of $h\in W$ is a continuous left
$\Gamma_P$-invariant function $v$ satisfying the split half-modulus law and
representing $h$ by restriction. The half modulus is already in $v$, so the
translation at zero is $R_yv(g)=v(gy)$.

## Discrete membership of translates

By `inducedRestrictionMemLp` and `toLp_mem_inducedHilbertSpace`, each
square-integrable inducing form $v$ gives a section of a vector in $W$.
For any section $v$ of $h$, `inducedSectionNorm` gives the continuous map
$u(y)=[r R_yv]$ into $V$ with $\|u(y)\|=\|h\|$. To prove $u(y)\in W$ for a
generating form, `translate_mem` tests against $w\in W^\perp$.

For each `IsLeftFiniteTestFunction` $\varphi$, the convolution
$$
 v_\varphi(g)=\int_H \varphi(y)v(gy)\,dy
$$
is an inducing form. In `convolution_form` the two height powers in the
integrated action at parameter zero are both one. We use the preservation
argument of `AdelicInducedConvolutionFiniteSpanReduction` at this single
parameter. Compact data give the finite level and archimedean compact
finiteness. Continuity, smooth slices and moderate growth follow from the
corresponding convolution results. `inducedConvolutionUniformCenterIdeal`
applies because left invariance under $\Gamma_P$ includes invariance under
the unipotent image. Its cofinite ideal gives centre finiteness. Parabolic
covariance and the weighted square estimate supply the remaining conditions.
This argument uses neither a minimality condition on $P$ nor cuspidality.

With the inner product conjugate-linear in its first variable,
`pair_convolution` gives
$$
 \int_H \overline{\varphi(y)}\,\langle u(y),w\rangle\,dy
   = \langle [r v_\varphi],w\rangle=0.
$$
Indeed $f(y,x)=r R_yv(x)$ is continuous in $y$ for fixed $x$. For fixed
$y$ it descends continuously in $x$ by rational left invariance, so the
uncurried function is strongly measurable. This avoids any continuity
assumption on the coset representative. Cauchy–Schwarz applied to the
absolute values in real $L^2$ bounds the integral over $x$ of
$|w(x)\overline{\varphi(y)f(y,x)}|$ by
$|\varphi(y)|\,\|w\|\,\|h\|$. Compact support and continuity of the test
make this integrable in $y$, which justifies Fubini.
`eq_zero_of_forall_leftFiniteTestFunction` now implies that the continuous
coefficient $\langle u(y),w\rangle$ vanishes at every $y$. Since $W$ is
closed, $W^{\perp\perp}=W$ gives the desired membership.

## Extension and action law

The vectors admitting a section form a submodule $B$. It contains the
restrictions of the generating forms, hence is dense in $W$ by the
definition of `inducedHilbertSpace`. The faithfulness part of
`inducedSectionNorm` applied to a difference gives uniqueness of the
section $v_h$ of $h\in B$. Consequently $h\mapsto [r R_yv_h]$ is linear
on $B$ and isometric into $V$. `ambient_isometry` extends it by density
using `LinearMap.extendOfIsometry`. The preimage of $W$ under this
extension is a closed submodule containing every generating restriction
by the preceding calculation. Thus `translation_isometry` obtains an
isometry $T_y$ of $W$ into itself.

On $B$, translation preserves the two transformation laws and continuity,
so $R_yv_h$ is a section of $T_yh$. The identities $T_1=1$ and
$T_yT_z=T_{yz}$ follow there from $v_h((gy)z)=v_h(g(yz))$ and extend by
continuity. Orbits on $B$ are continuous by the ambient norm theorem.
For general $h$ choose $b\in B$ within $\varepsilon/3$ of $h$. The orbit
of $b$ approximates that of $h$ uniformly to the same accuracy by isometry,
which proves continuity for all $h$. This constructs `X.IsRightAction`.
For any other such action $\rho$ the equality submodule of $\rho(y)$ and
$T_y$ contains the generators and is dense. Both maps are continuous, so
they agree everywhere. In particular the section formula holds for every
such $\rho$ on all of $B$.

## Twisted graph

Identify the given subgroup with $\Gamma_P$ by the assumed equality.
For $b\in B$ set $E(b)(g)=\xi(g)v_b(g)$. Triviality of $\xi$ on $\Gamma_P$
gives left invariance. Section uniqueness gives linearity, and cancellation
of the nonzero character values recovers the section from its evaluation.
This proves injectivity and both implications of the graph condition.
The twisted action sends $b$ to a vector with section $\xi(y)R_yv_b$, so
$B$ is invariant and $E((\rho\otimes\xi)(y)b)(g)=E(b)(gy)$. For $a$ in
the split component of $M$ with image $z$ in $H$, evaluation at $zg$
multiplies the value at $g$ by $\xi(z)\delta_P^{1/2}(a)$, with the modulus
read after mapping $a$ to $P$.

Finally `norm_characterTwist` gives isometry. Continuity of $\xi$ and of
untwisted orbits gives continuity of the twisted orbits. Second countability
of $H$ makes these orbits almost everywhere strongly measurable for every
measure on $H$, including when expressed via `boundedAction`.
