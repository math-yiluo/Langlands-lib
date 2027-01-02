# Compact tests in fundamental-weight coordinates

`QuasiSplitGaugeBoxesStatement` isolates a mass calculation for the two
opposite unipotent groups in `QuasiSplitGaugeOrbitStatement`. The theorem
`quasiSplitGaugeOrbit_of_boxes` proves the implication using
`QuasiSplitBasedCellStatement` and `FundamentalWeightRayStatement`. The box
calculation itself is a hypothesis of this theorem.

## Coordinates and measures

Let $G$ be simply connected and quasi-split over a number field $F$, with a
product-normalized gauge level. Fix a maximal torus $T$ and a finite Galois
splitting field $L$ with pinning data whose base is stable under the ordinary
Galois action. The positive roots sum to twice the sum of the fundamental
weights. The cocharacter $\nu$ extends to the sum of the positive coroots.
Write $\chi$ for its composite with the torus inclusion and assume that this
inclusion represents its dynamic centralizer.

The hypotheses specify an isomorphism $q$ of $T$ with the restriction of
scalars of the multiplicative group for $\prod_l E_l$, with $F\subset E_l
\subset L$. The coordinates over $L$ indexed by embeddings of the $E_l$
are fundamental weights, equivariantly for Galois, and pair with $\nu$ to
give positive integers $w_l$ independent of the embedding. The equivalence
`weightTorusPoint` sends $(t_l)\in\prod_l E_l^\times$ to $T(F)$ by forming a
unit of the product, identifying that product with its tensor product with
$F$, using the affine-points description of the Weil group, and applying
$q^{-1}$. Denote the resulting rational point in $G(\mathbb A_F)$ by $b(t)$.

Write $U$ and $V$ for representatives of the dynamic unipotent groups for
$\chi$ and its inverse, respectively. Each Haar measure gives a rational
fundamental domain mass one. The gauge measure $m_G$ is the pushforward of
the level measure from the full subgroup. Its assumed product normalization
uses the local additive ball factors and the power of `unitBallCovolume F`
in `GaugeLevel.ProductNormalized`.

## Required calculation

`HasWeightBoxMass` is used for a compact continuity set $K$ of positive real
mass. Each point of $K$ is required to lie in the image of $V T U$ at some
archimedean place. Given $n\geq 0$, put $x_l=\exp(w_l)^n$ and $d_l=[E_l:\mathbb Q]$.
With $a$ the archimedean ray at parameter one, the real value of

$$\int_V\int_U 1_K(y^{-1}b(t)u a^{-n})\,du\,dy$$

on adelic points must vanish unless all $t_l$ are integral and their mixed
embeddings lie in $x_l\overline B(1,r_l)$ for specified $0<r_l<1$. Inside
this region it must be

$$\frac{\prod_v H_v(\operatorname{ord}_{p_v} t)}{\prod_l x_l^{d_l}}.$$

The finite prime blocks $p_v$ are pairwise disjoint in each field and of
uniformly bounded total size. With $q_c$ the reciprocal absolute norm of a
prime in a block and $s(e)=\prod_c(1-q_c)q_c^{e_c}$, the local series
$\sum_e H_v(e)s(e)$ must sum to positive $m_v$ whose product converges to a
nonzero $M$. For all but finitely many $v$, the values are nonnegative,
$H_v(0)\geq1$, $q_c\leq (Nv)^{-1}$ and
$q_c(1-H_v(\mathbf 1_c))\leq (Nv)^{-2}$. The same $M$ must give

$$m_G(K)=M\prod_l\frac{r_l^{d_l}}{\operatorname{unitBallCovolume}(E_l)}.$$

This is the normalization for additive lattice counting in the mixed
embedding, with the measure of the additive unit ball absorbed into the
covolume. The field factors can form an empty family.

## Proof of the implication

Apply the two structural hypotheses in order. The positive-coroot sum pairs
nontrivially with every root, so the geometric Borel conclusion applies.
Use the affine representatives for both unipotent groups. They are smooth,
connected and unipotent, and hence have compact rational quotients by
`unipotentRationalQuotientCompact`. A compact set of representatives gives a
relatively compact measurable fundamental domain by
`LeftCosetSpace.relativelyCompactFundamentalDomain`. Its Haar mass is finite
and nonzero, so scaling Haar measure by the reciprocal gives the claimed
normalization.

Apply the box calculation to these measures. The theorem `rationalTripleCell`
gives an injective rational factorization indexed by $T(F)$ and the two
rational unipotent subgroups. Reindex by `weightTorusPoint`. The open cell
condition at one place supplies the support assertion of `rationalTripleCell`
even after the unipotent translations and the ray shift. This supplies the
remaining clauses of `HasGaugeOrbitalFormula` without any change in mass.
