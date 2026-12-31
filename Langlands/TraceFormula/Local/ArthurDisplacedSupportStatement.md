# Uniform support for the test after displacement

`ArthurDisplacedSupportStatement` concerns the fixed factor $V$ in
`ArthurDisplacedDescentStatement`. Work over a nonarchimedean local field
of characteristic zero with the field and schemes in universe zero. Use
`ArthurData` with `HasAdjointWeights`, the given Jordan decomposition
$u\eta$ in the Levi and a model for its full centralizer. Write $Z$ and
$H$ for the embedded neutral Levi centralizers of $u\eta$ and $\eta$,
respectively, and $K$ for the neutral ambient centralizer of $\eta$.
Let $U$ be the intersection of the base radical with $K$. Use the orbit
measure $\nu$ on $Z\backslash H$ with subgroup measure matching the one
on $Z$ used for $Z\backslash G(F)$.

For any continuous character $\omega$ into $\mathbb C^\times$, any
Schwartz–Bruhat test $f$ and any compact set $Y\subset G(F)$ of translates,
there are compact sets $S\subset G(F)$, $D\subset U$ and a constant $b\ge0$
with the following properties. Take any measurable section $A$ of
$H\to Z\backslash H$ and put $r(v)=A(v)^{-1}u A(v)$, using the embedding of
$u$ into $G(F)$. For $y\in Y$ define
$$
 V_y(v,x)=\omega(A(v))f\big(y^{-1}r(v)x s\,\theta(y)\big),
$$
where $s$ is the group coordinate of the embedded twisted point $\eta$ and
$\theta$ is the ambient twist. Set $V_y=0$ instead if $\omega$ is nontrivial on $Z$. Then
$|V_y|\le b$ and $V_y$ vanishes outside $r^{-1}(S)\times D$. The set
$r^{-1}(S)$ has finite $\nu$-measure. For any Haar measure $dn$ on $U$,
the rectangle has finite product measure and $V_y\in L^1(\nu\times dn)$.
Compactness is in the ambient orbit coordinate $r(v)$ and radical coordinate
$x$. The assertion allows $r^{-1}(S)$ to be noncompact.

This is a derived twisted version of the compactness argument following
(6.4) in Arthur, *The local behaviour of weighted orbital integrals*, §6,
pp. 251–252, for the perturbation in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.2 (2), pp. 185–186. Use the
closed product chart of `ArthurMiddleRadicalStatement`, the local mass
bound of `ArthurUnipotentStatement` and the character bound on compact
orbital regions from `TwistedOrbitModulusStatement`. The varying weights
in the corrected sum require separate estimates.
