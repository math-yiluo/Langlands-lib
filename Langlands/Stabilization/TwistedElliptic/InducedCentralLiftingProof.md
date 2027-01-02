# Correcting geometric adelic lifts by an induced torus

`inducedCentralLifting` proves [InducedCentralLiftingStatement](InducedCentralLifting.md)
for a central exact sequence $K\xrightarrow{k} B\xrightarrow{\pi} H$ with
$K$ induced. The argument uses [both first cohomology vanishings](InducedTorusVanishingProof.md).
Write $\delta x(\sigma)=x(\sigma x)^{-1}$ and denote the diagonal map by
$\Delta$.

## Lifting a representative

Take a geometric adelic point $y$ of $H$ and a locally constant cocycle
$z$ with $\delta y=\Delta z$. By the [geometric lifting lemmas](CocenterPoints.md)
choose a geometric adelic lift $x$ and locally constant pointwise lifts
$b_\sigma$ of $z_\sigma$. The latter come from a set-theoretic section on
geometric points. Exactness defines geometric adelic points $m_\sigma$ of
$K$ by

$$
 k(m_\sigma)\Delta b_\sigma=\delta x(\sigma).
$$

They vary locally constantly by injectivity of $k$ and local constancy of
the orbit of $x$. The cocycle identity for $\delta x$ and centrality of $k$
give

$$
 k(m_\sigma\,\sigma m_\tau\,m_{\sigma\tau}^{-1})
   =\Delta\bigl(b_{\sigma\tau}(b_\sigma\,\sigma b_\tau)^{-1}\bigr).
$$

The [diagonal criterion for a closed subgroup](RationalGeometricFactors.md)
shows that $m$ is a cocycle modulo diagonal points of $K$. Take a primitive
in its class group and lift it to a geometric adelic point $v$ of $K$.
Then $v^{-1}m_\sigma\,\sigma v$ is diagonal. Consequently
$w=k(v)^{-1}x$ projects to $y$ and $\delta w$ is diagonal. Injectivity
of the diagonal gives a locally constant cocycle $c$ lifting $z$ with
$\Delta c=\delta w$. This proves surjectivity on `ShaOne`.

## Comparing lifts and descending points

If two cocycles in $B$ have equal projections, their pointwise ratio is
a locally constant cocycle in $K$ by centrality. Vanishing for geometric
points writes this ratio as a coboundary. If the projections are merely
cohomologous, first lift the element relating them and change one of the
cocycles by that lift. This proves injectivity on `ShaOne`.

For an adelic point take its geometric extension as $y$ and the trivial
cocycle as $z$. Comparing $c$ with the trivial cocycle of $B$ supplies a
geometric point $a$ of $K$ with $c=\delta k(a)$. Thus
$\Delta k(a)^{-1}w$ is invariant and [descends](AdelicChartDescentProof.md)
to an adelic lift. Finally, [rational point surjectivity](../../GroupScheme/Torus/InducedQuotientPointSurjectivityProof.md)
and naturality of the principal embedding give equality on principal
subgroups.
