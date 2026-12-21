# Faithfulness and right translation in the weighted induced norm

`inducedSectionNorm` proves [InducedSectionNormStatement](InducedSectionNormStatement.md).
The proof works in the ambient weighted $L^2$ space of
`AdelicSpectralTransformSpaces`. It requires no compact finiteness and makes
no assertion about membership in the closed discrete inducing space.

## The norm as a quotient integral

Write $H(g)$ for the Iwasawa height in the given coordinates, so that
$H(mg)=H(m)+H(g)$ for $m\in M(\mathbb A_F)$, with the Levi inclusions
understood. For $y\in G(\mathbb A_F)$ put
$f_y(k,[m])=\varphi(mky)$. Left $M(F)$-invariance gives a continuous
function on $K\times M(F)\backslash M(\mathbb A_F)$. Expanding the density
of `inducedL2Measure` and using Tonelli gives `restriction_sq`,

$$
\|f_y\|_2^2=\int_K\int_{M(F)\backslash M(\mathbb A_F)}
 \beta(H(m))N(m,ky)\,dm\,dk,\qquad
 N(m,g)=\delta_P(m)^{-1}|\varphi(mg)|^2.
$$

All nonnegative integrals here may take the value $+\infty$. To use
`InducedPairingCompactChange.quotientIwasawa` in this setting,
`lintegral_quotient` applies its complex integral identity to the real
integrand embedded in $\mathbb C$. The formula includes equivalence of
integrability on the two sides. For integrable functions one can therefore
pass to the nonnegative integrals by taking the corresponding real values.
In the other case both nonnegative integrals are infinite. This use of
integrability in `lintegral_of_complex_integrals` is essential because the
Bochner integral in Lean is zero for a nonintegrable function.

Set $w(g)=\beta(H(g))|\varphi(g)|^2$. Both the height and the section
are left invariant under $U(\mathbb A_F)M(F)$, so $w$ descends continuously
to the discrete subgroup quotient $P(F)\backslash G(\mathbb A_F)$ modeled
by `principalParabolic`. Unimodularity of the ambient group gives right
invariance of `principalParabolicMeasure`. Translating the whole function
$w$ by $y$ on that quotient and applying the compatible Iwasawa formula gives

$$
\int_{P(F)\backslash G(\mathbb A_F)} w(g)\,dg
 = \int_{P(F)\backslash G(\mathbb A_F)} w(gy)\,dg
 = \int_K\int_{M(F)\backslash M(\mathbb A_F)}
    \beta(H(m)+H(ky))N(m,ky)\,dm\,dk.
$$

Fix $k$. The homeomorphism `InducedInnerProductGram.torusCoordinateHomeomorph`
for the canonical split component supplies a central $b\in A_M$ with
$H(b)=H(ky)$. The Levi quotient measure is preserved by $m\mapsto mb$,
using unimodularity of the Levi. Since $mb=bm$ and the section transforms
by $\delta_P(b)^{1/2}$, the two half moduli in the square cancel the factor
$\delta_P(b)^{-1}$. Thus $N(mb,ky)=N(m,ky)$ by
`normWeight_splitComponent_mul`. The inner integral agrees with the one
in `restriction_sq` by this change of variables. The proof of `shift_inner`
uses only the single shift for that $k$, so no measurable selection is needed.

Consequently `norm_sq_on_quotient` identifies $\|f_y\|_2^2$ with the same
integral of $w$ for every $y$. Taking $y=1$ gives the asserted isometry and
transfers the assumed square integrability to every translate.

## Detecting the zero section

If $f_1$ vanishes almost everywhere, the integral of $w$ is zero. The
quotient measure charges every nonempty open set by
`isOpenPosMeasure_discreteQuotientMeasure`, so continuity and nonnegativity
give $w(g)=0$ everywhere. Choose $z$ with $\beta(z)\ne 0$, which exists
because the integral of $\beta$ is one. For any $g$, choose $b\in A_M$
with $H(b)=z-H(g)$. Then $w(bg)=0$ forces $\varphi(bg)=0$. The half
modulus is nonzero, hence $\varphi(g)=0$. This proves `section_eq_zero`.

## Continuity of the orbit

For $y_j\to y$, the chosen restrictions $f_{y_j}$ converge pointwise to
$f_y$. Write $r$ for their common $L^2$ norm. Fatou's lemma in the form
`Lp.eLpNorm_lim_le_liminf_eLpNorm` gives

$$
  2r \le \liminf_j\|f_{y_j}+f_y\|_2
     \le \limsup_j\|f_{y_j}+f_y\|_2 \le 2r,
$$

where the last inequality is the triangle inequality. After passage to the
finite real norms of the $L^2$ classes, the parallelogram law yields
$\|f_{y_j}-f_y\|_2^2=4r^2-\|f_{y_j}+f_y\|_2^2\to 0$.
This is `continuous_toLp_of_constant_norm`. Sequential continuity suffices
on the adelic group.
