# Measurable descent of the signed geometric diagonal

`Langlands.TraceFormula.GeometricKernel.diagonalDescent` proves
[`DiagonalDescentStatement`](Diagonal.md). The argument applies to both
forms of the diagonal described there, the full kernel and the kernel for
one class. It derives descent from the stated local finiteness, regularity
and invariance hypotheses. Global integrability is a separate question.

## One parabolic

Write $A=G(\mathbb A_F)$, $\Gamma$ for the rational image and $Z$ for the
canonical positive split centre. Fix $P\leq\Gamma$ and put
$f(y)=\mathrm{cut}(y)K(y,y)$. For $c\in P\backslash\Gamma$ let $r_c$ be
the representative `c.out` and put $T_c(x)=f(r_c x)$.

For fixed $x$, the map $g\mapsto f(gx)$ on $\Gamma$ is left invariant
under `P.subgroupOf Γ` by the two invariance hypotheses on $P$.
`LeftCosetSpace.out_mk_of_invariant` therefore gives $f(gx)=T_{[g]}(x)$.
Local finiteness on the singleton $\{x\}$ gives a finite set outside
which $T_c(x)$ vanishes. The resulting `HasSum` has value
`parabolicDiagonal Γ P cut K x`. Replacing $r_c$ by any representative
preserves each term, so `HasSum.congr_fun` gives the same assertion for
every section of the projection.

Joint continuity gives continuity of $y\mapsto K(y,y)$. Thus $f$ is
measurable, as is each translate $T_c$. The coset space is countable as
a surjective image of the [countable rational subgroup](../../Global/AdelicGroupRationalTopology.md),
so `Measurable.tsum` applies. For a compact $C\subseteq A$, choose the
finite set $E$ of cosets whose translated cutoffs are nonzero somewhere
on $C$. The set $R=\{r_c\mid c\in E\}C$ is compact. If $B$ bounds the
norm of the cutoff on $R$ and $D$ bounds the norm of the continuous
kernel diagonal there, then for every $x\in C$,

$$
\left\|\sum_c T_c(x)\right\|
=\left\|\sum_{c\in E} T_c(x)\right\|\leq\sum_{c\in E} BD.
$$

For $z\in Z$, `RestrictionSplitCentre.canonicalSubgroup_le_center`
gives $r_czx=zr_cx$. Invariance of both factors under $Z$ gives
$T_c(zx)=T_c(x)$. For $g\in\Gamma$, the representative identity gives
$T_c(gx)=T_{cg}(x)$. The equivalence underlying
[`rightTranslateHomeomorph`](../../Global/LeftCosetSpace.md) permutes the
cosets by $c\mapsto cg$, which preserves the sum. `LeftCosetSpace.invariant_sup`
combines the two invariances into invariance under $H=Z\vee\Gamma$.

## The signed sum and the quotient

The finite sum $k$ of the parabolic contributions with coefficients
$(-1)^{d_i}$ is measurable and $H$-invariant. Each coefficient has norm
one, so the sum of the compact bounds is a bound for $k$ on the same
compact set. This proves `IsLocallyBoundedInvariant H k`.

The subgroup $H$ is `RestrictionSplitCentre.canonicalRationalSubgroup F G`.
The [quotient lemmas](../../Global/AdelicInducedInnerProductIntegrable.md)
`out_mk_of_invariant` and `measurable_out_of_invariant` show that
$q\mapsto k(q.\mathrm{out})$ pulls back to $k$ everywhere and is measurable
on the [canonical quotient](../../Global/AdelicRestrictionSplitCentreCanonical.md).
The measurability test is on the pullback along the projection, so the
proof requires no measurable choice of representatives.
