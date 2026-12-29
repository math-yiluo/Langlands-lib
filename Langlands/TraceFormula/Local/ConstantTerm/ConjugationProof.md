# Compact conjugation of the normalized constant term

`Langlands.TraceFormula.Local.ConstantTerm.constantTermConjugation` proves
`ConstantTermConjugationStatement` from [Basic](Basic.md). For a twisted Levi chart
`P`, a character $\omega:G\to\mathbb C^\times$, $f:X\to\mathbb C$ and $k_0\in K$,
put $f'(x)=\omega(k_0)f(k_0^{-1}xk_0)$. The normalized constant terms of $f'$ and
$f$ agree as functions on the Levi space $Y$ for the same Haar measures on $G$ and $M$.

## The change of variables

Fix $y\in Y$. The factor $\delta_P(y)^{1/2}$ is the same on both sides. Write
$q=(u,k)$ and $p=j(y)u$. The integrand for $f$ is
$F_y(q)=\omega(k)f(k^{-1}pk)$. Under the measurable equivalence
$e(u,k)=(u,kk_0)$ it becomes

$$
\begin{aligned}
 F_y(e(q))
 &= \omega(kk_0) f((kk_0)^{-1}p(kk_0)) \\
 &= \omega(k)\omega(k_0) f(k_0^{-1}(k^{-1}pk)k_0) \\
 &= \omega(k) f'(k^{-1}pk).
\end{aligned}
$$

The second equality uses `map_mul` and `Units.val_mul` for the character and
`TwistedSpace.conj_mul` for the order of the two conjugations.

The proof checks that $e$ preserves `IwasawaChart.radicalMeasure dg dm` directly
from its definition. When a product satisfying the Iwasawa formula exists, the
chosen measure is $du\times dk$. The identity preserves $du$, and right translation
by $k_0$ preserves $dk$ by `Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace`.
`MeasurePreserving.prod` combines these facts. In the other branch the definition
returns the zero measure, which $e$ also preserves. Thus the argument requires no
separate existence or uniqueness theorem for the Iwasawa measure.

`MeasurePreserving.integral_comp'` now equates the integrals of $F_y\circ e$ and
$F_y$ on the whole product. This identity for the total Bochner integral needs no
measurability or integrability hypothesis on $F_y$. In particular, neither $f$ nor
$\omega$ needs to be continuous.

## Normalization and sources

The formula for $F_y$ and the square root of the modulus follow J.-L. Waldspurger,
*La formule des traces locale tordue*, §5.4, p. 125, arXiv:1205.1100v2
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, §I.3.1, pp. 56–57 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
specify the measure on $U\times K$ on p. 56 and use the same character convention
for the normalizer action on Levi test functions on p. 57. Here the action is on
the ambient function, so $k_0$ need only belong to $K$. As explained in `Basic`,
the constant term display on p. 56 has $\omega(k)^{-1}$ and $k^{-1}u^{-1}j(y)uk$.
The identity proved here uses Waldspurger's $\omega(k)$ and $k^{-1}j(y)uk$.
