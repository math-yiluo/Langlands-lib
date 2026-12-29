# Absolute convergence and compact support of the normalized constant term

`constantTermCompact` proves `ConstantTermCompactStatement` from
[Basic](Basic.md) for a twisted Levi chart `P`. The groups $G$ and $M$ are
locally compact, second countable Hausdorff topological groups with their
Borel σ-algebras and Haar measures $dg$ and $dm$. The twisted spaces $X$
and $Y$ are Hausdorff. For every continuous character
$\omega$ and every continuous compactly supported $f$ on the ambient twisted
space $X$, the integral in

$$
 f_{P,\omega}(y) = \sqrt{\delta_P(y)}
   \int_{U\times K} \omega(k) f(k^{-1}j(y)uk)\,d\nu(u,k)
$$

converges absolutely for **every** $y\in Y$. The resulting function is
continuous and compactly supported on $Y$.

The integrand and prefactor follow Waldspurger, *La formule des traces locale
tordue*, §5.4, p. 125 (`waldspurger-2012-formule-traces-locale-tordue`,
SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
The measure $\nu$ is `P.radicalMeasure dg dm`, defined using the Iwasawa
integration formula of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, §I.3.1, pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
[Basic](Basic.md) explains the difference between the two printed formulas
for the constant term. Waldspurger treats smooth tests. The Lean conclusion
here concerns continuity for continuous tests on the abstract chart.

## A common compact bound

For compact $S\subseteq X$, `LeviChart.compact_bounds` takes the image of
$K\times S$ under $(k,x)\mapsto kxk^{-1}$. This is compact by
`ParabolicChart.continuous_conj` and continuity of inversion. The closed
embedding $(y,u)\mapsto j(y)u$ is proper, so the preimage $Q$ of this image
is compact. Write $T$ and $U_0$ for the two compact projections of $Q$.
If $k^{-1}j(y)uk\in S$, conjugating back by `ParabolicChart.conj_inv_conj`
puts $(y,u)$ in $Q$. Thus $y\in T$ and $u\in U_0$ independently of $k$.

## Integration and normalization

Apply the bound to $S=\operatorname{tsupport}(f)$. The integrand
$F(y,(u,k))=\omega(k)f(k^{-1}j(y)uk)$ vanishes outside
$T\times(U_0\times K)$. It is jointly continuous by continuity of the
character, the product embedding, conjugation and $f$.

`IwasawaChart.isFiniteMeasureOnCompacts_radicalMeasure` proves the measure
property needed here directly from [the definition](Iwasawa.md). If a product
of Haar measures satisfies the Iwasawa formula, the chosen measure is such a
product, hence finite on compact sets. The fallback value of the definition
is the zero measure, also finite on compact sets. This argument leaves the
existence and uniqueness of an Iwasawa measure separate from the analysis
of the integral.

The subgroups $U$ and $K$ inherit second countability from $G$, so their
product Borel structure makes the continuous slices measurable. For every
$y$ the slice $F(y,\cdot)$ has compact support in $U_0\times K$, giving integrability
by `Continuous.integrable_of_hasCompactSupport`. The same compact set works
for all $y$, so `continuousOn_integral_of_compact_support` applies on all of
$Y$.

A left orbit homeomorphism `C.chartHomeomorph` transfers local compactness
from $M$ to $Y$. The continuity clause of `modulusStatement` therefore
applies. Taking the nonnegative square root and embedding in $\mathbb C$
gives a continuous prefactor. Multiplication preserves continuity, and for
$y\notin T$ the whole slice is zero. Since $Y$ is Hausdorff, this proves
compact support of the normalized constant term.
