# Continuous descent of the restricted parabolic kernel

`Langlands.TraceFormula.GeometricKernel.parabolicDescent` proves
[`ParabolicDescentStatement`](Descent.md). Write $A=G(\mathbb A_F)$, $\Gamma$
for the rational image and $Z$ for the positive split centre. The closed
immersion $j:U\to G$ gives the adelic subgroup $N$ and its rational lattice
$\Lambda$. With $\Lambda\subseteq P\subseteq\Gamma$ and the hypotheses of the
statement, the formula

$$
S(x,y,\Lambda n)=\sum_{p\in P\cap s}\omega(y) f^1(x^{-1}p\theta(ny))
$$

defines a continuous function on $A\times A\times(\Lambda\backslash N)$.
Its integral $K(x,y)$ against the intrinsic quotient probability $dq$ is
continuous in both arguments jointly. The proof uses the two membership
conditions on the set $s$ as given. Verifying them for a particular class
is a separate question.

## Local finiteness and the quotient

`ParabolicDescent.summable_continuous_rationalSum` first lets $n$ vary in
all of $A$. For a fixed $p$ the summand is either the continuous product
shown above or identically zero. Thus no regularity of $s$ is needed.
Take a compact neighbourhood of $(x,y,n)$ and its compact images under
projection to $x$ and the map $(x,y,n)\mapsto ny$. For these two images,
`Endoscopy.Truncation.KernelFinitenessProof.finite_support` bounds the
possible nonzero indices in $\Gamma$ by a finite set, using connected
reductivity and the support of $f^1$ modulo $Z$. Pulling back under the
inclusion $P\hookrightarrow\Gamma$ gives local finiteness of the supports.
Pointwise finiteness gives summability and identifies the series with the
`finsum` to which `continuous_finsum` applies.

In `quotientSum_mk`, let $m$ be the representative chosen for $\Lambda n$.
The left coset relation gives $r=mn^{-1}\in\Lambda$. As $\theta(r)\in P$,
right multiplication by $\theta(r)$ permutes $P$. The first membership
condition preserves the mask under this permutation. Since $my=r(ny)$,
`rationalSum_reindex` with $t=1$ and $u=r$ identifies the sums at $m$ and
$n$. This change fixes the quotient point and hence its measure.

`continuous_quotientSum` takes the product of the open quotient map
$N\to\Lambda\backslash N$ with the two identity maps of $A$. The pullback
of $S$ along this open quotient map is the continuous sum restricted to
$n\in N$, so $S$ is jointly continuous. No continuity of the choice of
representatives is required.

The closed immersion makes $N$ closed. The smooth connected affine
unipotent hypothesis gives compactness by
`AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent`.
The quotient has its Borel structure, and
`normalizedRationalQuotientHaarMeasure_isProbabilityMeasure` gives total
mass one. In `compact_average` each continuous slice has compact support
and is integrable. Applying `continuous_parametric_integral_of_continuous`
with parameter $(x,y)$ and compact domain the whole quotient proves
continuity of $K$.

## Translation laws and the normalization

For $z,w\in Z$, centrality and $\theta(w)\in Z$ give

$$
(zx)^{-1}p\theta(nwy)=z^{-1}\theta(w)\,x^{-1}p\theta(ny).
$$

The trivial central character in `KernelTest` removes both factors, and
$\omega(wy)=\omega(y)$. Thus `rationalSum_central` yields equality before
integration, with $n$ unchanged, giving $K(zx,wy)=K(x,y)$.

For $t,u\in P$ put $a(n)=u^{-1}nu$. Conjugation by $u^{-1}$ and its
inverse preserve $N$ and $\Lambda$ by the two normalization hypotheses.
`ConstantTermAverage.conjEquiv` and `mem_rationalSubgroup_conjEquiv_iff`
therefore give a topological group automorphism of $N$ carrying $\Lambda$
onto itself. It induces the homeomorphism $e(\Lambda n)=\Lambda a(n)$
via `QuotientIntegration.quotientAutomorphism`. The identity
$n(uy)=u(a(n)y)$ gives

$$
(tx)^{-1}p\theta(nuy)=x^{-1}(t^{-1}p\theta(u))\theta(a(n)y).
$$

The index map $p\mapsto t^{-1}p\theta(u)$ is a permutation of $P$ by
left and right multiplication in $P$. When it preserves membership in
$s$, `rationalSum_reindex` and $\omega(u)=1$ give
$S(tx,uy,q)=S(x,y,e(q))$ for all $q$.

The measure used here is exactly `normalizedRationalQuotientHaarMeasure`
for the range of $j$. The proof applies
`AdelicSubgroupPoints.measurePreserving_rationalQuotientAutomorphism`
from `Langlands.Global.AdelicConstantTermTransitivity`. To see why the
normalization is preserved, let $R_h$ denote right translation by $h\in N$.
Then $R_h\circ e=e\circ R_{a^{-1}(h)}$. Since $dq$ is right invariant,
$e_*dq$ is also right invariant. Both are regular probabilities, so
uniqueness of right-invariant probability on this homogeneous space
(`LeftCosetSpace.eq_of_rightInvariant_probability`) gives $e_*dq=dq$.
Thus `MeasurePreserving.integral_comp` gives $K(tx,uy)=K(x,y)$ without a
scalar factor. This argument uses no normality of $\Lambda$ in $N$.
