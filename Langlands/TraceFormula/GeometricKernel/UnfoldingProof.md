# Unfolding the rational parabolic sum over the adelic radical

`Langlands.TraceFormula.GeometricKernel.radicalUnfolding` proves
[`RadicalUnfoldingStatement`](Unfolding.md). The two kernel formulas are
those of Labesse–Waldspurger, *La formule des traces tordue d'après le
Friday Morning Seminar*, `labesse-waldspurger-2012-friday-morning-seminar`,
folder SHA-256 `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
`1204.2888.tex` SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
§8.2, first display, and §10.1, lines 10267–10271. In left coordinates the
rational argument is $x^{-1}p\theta(by)$ and the unfolded argument is
$x^{-1}n^{-1}m\theta(y)$. Both have the same weight $\omega(y)$.
The rational Levi decomposition and the automorphisms $a_m$ preserving the
lattice are hypotheses. The proof only uses continuity and support modulo
the positive split centre from `KernelTest` and concerns the full sum.

## Normalization and change of variables

Write $N$ for the actual adelic subgroup of $G(\mathbb A_F)$ associated to
`SubgroupFunctor.range j`, and $\Lambda$ for its rational image. The closed
immersion gives a closed subgroup. Its rational quotient is compact by
`AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent`, using
smoothness, connectedness and unipotence. The rational image is discrete
and countable.

Start with Haar measure on $N$ and its left quotient measure using counting
measure on $\Lambda$. The quotient has finite positive mass. Multiplying
both measures by the reciprocal of that mass gives $dn$ and $dq$. Thus
$dq$ is a probability, $dn$ is Haar and the chosen fundamental domain has
$dn$-mass one (`normalizedHaarMeasure_fundamentalDomain`). Compactness of
the quotient gives right invariance of Haar by
`haar_isMulRightInvariant_of_compactRationalQuotient`. The normalized
measures satisfy the counting-measure Weil formula by
`normalizedRationalQuotientHaarMeasure_isCompatible`.

`RadicalUnfolding.measurePreserving_inv_apply` works for any such closed
adelic subgroup with compact rational quotient. A topological automorphism
$a$ satisfying $n\in\Lambda\iff a(n)\in\Lambda$ preserves $dn$ by
`ConstantTermAverage.measurePreserving_of_preserves_fundamentalDomain`.
Indeed the inverse image of a fundamental domain is again a fundamental
domain, so the Haar scalar is one. Right invariance passes to $dn$, hence
inversion preserves it by `ConstantTermAverage.isInvInvariant_of_isMulRightInvariant`.
Composing gives preservation by $n\mapsto a(n)^{-1}$.

## Uniform support

The automorphism $a_1$ restricts to a bijection of $\Lambda$ given by
$\theta$. Composing it in the second variable with the supplied
multiplication bijection gives $d(m,r)=m\theta(r)$ from $M\times\Lambda$
onto $P$ bijectively. Put $t_m(b)=a_m(b)^{-1}$. Then

$$
x^{-1}t_m(rb)^{-1}m\theta(y)=x^{-1}d(m,r)\theta(by).
$$

Fix compact sets $C,D$ of $x,y$ and a compact $K\subset N$.
`KernelFinitenessProof.finite_support` applies to $C$ and the compact
image of $K\times D$ under $(b,y)\mapsto by$. Pulling the finite set of
rational elements back along the inclusion of $P$ and then along $d$
gives a finite set $T$ of pairs accounting for every nonzero test value
on the right (`finite_pairs`).

Choose $K$ with $N=\Lambda K$ by `EisensteinConstantTerm.exists_isCompact_mul_mem`.
For arbitrary $n$, write $a_m^{-1}(n^{-1})=rb$ with $b\in K$, so $n=t_m(rb)$.
A nonzero test value forces $(m,r)\in T$. Thus $S=\operatorname{pr}_1 T$
is a finite bound for $m$ and $B=\bigcup_{(m,r)\in T}t_m(rK)$ is a compact
bound for $n$, uniform on $C\times D$ (`support_bound`).

## Periodization and the integral series

Fix $x,y$ and use the bound for singleton parameter sets. Write

$$
F_m(n)=\omega(y)f^1(x^{-1}n^{-1}m\theta(y)),\qquad g_m=F_m\circ t_m.
$$

Each $F_m$ is continuous and supported in $B$, hence integrable for
$dn$. Each $g_m$ is continuous with compact support because $t_m$ is a
homeomorphism. Both functions vanish identically for $m\notin S$.

For **every** $b\in N$, the finite-pair argument with $K=\{b\}$ gives
finite support of the series of $g_m(rb)$ over $(m,r)$. Reindexing by
$d$ gives `rational_hasSum`. In `periodize`, `Summable.tsum_prod` splits
this sum into rows. Each row has summable norm, so `integral_countable`
identifies its sum with the counting average $W_m(\Lambda b)$ of $g_m$.
The rational sum therefore equals $\sum_{m\in S}W_m(\Lambda b)$ for every
representative. This proves independence of the representative and gives
a quotient formula without requiring measurability of `Quotient.out`.

In `unfold_rows` the compatible Weil formula gives integrability of each
$W_m$ and the first equality below. Measure preservation gives the second.

$$
\int_{\Lambda\backslash N} W_m(q)\,dq
=\int_N g_m(b)\,dn(b)=\int_N F_m(n)\,dn(n).
$$

Both kernel integrands are finite sums of integrable functions over $S$.
Termwise integration of these finite sums proves equality of the kernels.
The integrals of $F_m$ vanish outside $S$, so
`hasSum_sum_of_ne_finset_zero` also gives the asserted `HasSum` with
value `leviKernel`.
