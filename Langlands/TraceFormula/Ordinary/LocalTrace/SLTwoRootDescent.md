# Lower root descent of split orbital integrals on SL₂

Let $F$ be a locally compact nontrivially normed ultrametric field. Use
$|\cdot|_F$ for `normalizedAbs` and $\|\cdot\|$ for the given norm.
Take $G=\mathrm{SL}_2(F)$ with diagonal torus $D$, integral subgroup $K$
and lower shear $n(v)$. Choose Haar measure $dg$ on $G$ and Haar measure
$dt$ on $D$ giving the diagonal units mass one. Let $dq$ be the Weil
quotient measure on $G/D$, and $dv$ the additive `rootMeasure` giving
the closed unit ball mass one.

For $t=\operatorname{diag}(a,d)$ with $a\ne d$, put $s=a(a-d)$
(`rootSlope`). For a real multiplier $b$ on the width and a complex
function $f$ on $G$, `rootDescent` is

$$
 |d|_F \int_{K\times F} f(k t n(v) k^{-1})\,
   b\bigl(\log \max(\|s^{-1}v\|,1)\bigr)\,dg(k)\,dv.
$$

`singleOrbital_eq_rootDescent` identifies this with `singleOrbital` with
weight $b\circ\mathrm{quotientWidth}$. It assumes integrability on the
quotient of the product of the orbit function and that weight and proves
integrability of `rootIntegrand` for the product measure.

The proof derives the formula from `measurePreserving_lowerQuotient` and
`quotientWidth_lowerQuotient` of `SLTwoLowerCoordinates`. Direct matrix
multiplication gives $n(u)t n(-u)=t n(su)$. Thus `rootQuotient` sends
$(k,v)$ to $k n(s^{-1}v) D$ and the orbit map on this point gives
$k t n(v) k^{-1}$. The dilation formula for additive Haar measure gives
the pushforward $|s|_F\,dq$ for this parametrization. The scalar
$|d|_F |s|_F=|a-d|_F$ is precisely the square root of the absolute Weyl
discriminant by `Uniformizer.sqrt_discriminant`. This computation explains
the lower triangular normalization and works for either the constant or
the scaled width multiplier whenever the stated integrability holds.
