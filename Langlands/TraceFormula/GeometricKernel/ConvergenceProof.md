# Absolute convergence on a rational twisted space

`Adelic.absoluteConvergence` proves
[`AbsoluteConvergenceStatement`](Convergence.md) for a rational twisted
space `B` on any `X : Type v` by specializing
[`Adelic.fixedConvergence`](FixedConvergenceProof.md). The left chart
$g\mapsto g\delta_0$ lets us use the automorphism `B.theta` throughout.
The fixed-data bound requires
preservation of the minimal pair. It needs no further information from
the direct sum condition on $\mathfrak a_G$ in the target.

## Common choices

`TwistedParabolic.based` gives a based action $b$ and proves that it
transports the standard subgroups. `relativeRootReflectionExistence`
supplies the relative reflection data $D$. Applying
`bijective_restrictToTorus_empty` to `parabolicSpacesComparison` gives
the bijective character restriction $h_\rho$ at the minimal parabolic.

`arthurSiegelSets` supplies one maximal compact Iwasawa subgroup $K$.
At $D,h_\rho$ we take the compact factors $C$ with compact subgroup $K$,
the covering parameter $T_1$, the covering and the relative partition.
Thus the height and cutoffs in the fixed-data bound use precisely the
choices returned in the conclusion.

For each compact $\Omega\subset G(\mathbb A_F)$, the fixed-data bound
now gives $c$ and a finite set $S$ of coarse classes. We pass to the
underlying set of $S$ before introducing the character $\omega$, the
test $f$ supported in $\Omega$, or the truncation parameter $p$. This
preserves uniformity, including the weak inequalities $\alpha(p)\ge c$
for all simple relative roots.

## Measures and the class sum

The [fixed-data statement](FixedConvergence.md) and the twisted-space
statement use the same [adelic kernel](Adelic.md). The average
$f^1(g)=\int_Z f(zg)\,dz$ uses `positiveCentreHaarMeasure` on the full
positive split centre $Z=\mathfrak A_G$, with scale determined by the
ambient and norm-one Haar measures as in
[the principal quotient decomposition](../../Global/AdelicPrincipalQuotientProduct.md).
The integral of the rational sum on
$N(F)\backslash N(\mathbb A_F)$ uses `normalizedRationalQuotientHaarMeasure`,
which divides [quotient Haar measure](../../Global/AdelicSubgroupHaarMeasure.md)
by its total mass. The outer integral on $X_G=ZG(F)\backslash G(\mathbb A_F)$
uses `canonicalMeasure`, the [pushforward](../../Global/AdelicRestrictionSplitCentreQuotient.md)
of the norm-one rational quotient measure by inclusion of representatives.

In `fixedConvergence`, every nonzero rational summand belongs to exactly
one class in $S$ by `jordan` and `classFiniteness`. Thus summing the class
restrictions over $S$ recovers the full summand. `parabolic_combination`
passes this finite sum through the summable rational series and then the
integral of the integrable functions on the radical quotient.
`modified_combination` passes it through the summable series over rational
cosets with the cutoff and commutes the two finite sums over parabolics
and classes. The same steps with the empty sum give vanishing off $S$.

For the full set and for each class, the fixed-data conclusion gives
measurability, the pullback identity at every representative, and
integrability on $X_G$. Write $k_o$ and $k$ for the class and full
quotient diagonals. The global bound on each signed diagonal and finite
volume of $X_G$ give integrability. The pointwise sum and vanishing off $S$ give
$k(x)=\sum_{o\in S} k_o(x)$. Each $k_o$ is integrable, so linearity of
the integral and integrability of each norm give
$$
\int_{X_G} k(x)\,dx=\sum_{o\in S}\int_{X_G} k_o(x)\,dx,
\qquad
\sum_o\int_{X_G}|k_o(x)|\,dx
=\sum_{o\in S}\int_{X_G}|k_o(x)|\,dx<\infty .
$$
The Lean proof takes the corresponding `HasSum` and `Summable` conclusions
directly from the fixed-data bound. All rational sums and radical integrals
inside each diagonal stay in their original order. In particular the
absolute value is taken after the signed parabolic sum, preserving its
cancellation. The integrated linearity clause is unnecessary here.

This is the order of operations in Labesse–Waldspurger,
*La formule des traces tordue*, Theorem 9.1.2. See
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
`1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9217–9220, 9444–9456, 9513–9519, 9567–9586 and 9864–9921.
