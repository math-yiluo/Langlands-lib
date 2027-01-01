# A criterion in terms of unipotent orbital integrals

`QuasiSplitGaugeOrbitStatement` formulates a sufficient geometric input to
`QuasiSplitGaugeCellStatement`. Its origin is the factorization of the open
cell of a quasi-split group into two unipotent factors and a torus. The
module proves the reduction `quasiSplitGaugeCell_of_orbit` assuming
`ShellDeviationStatement` and `ShellIdealProfileStatement`. The existence of
the orbital data is a hypothesis of this reduction.

## Test and coordinates

For a simply connected quasi-split group $G/F$ and a product-normalized
`GaugeLevel` $a$, write $\mu=a.m.\mathrm{map}(\mathrm{Subtype.val})$.
Choose a cocharacter $\chi$ with geometric Borel dynamic parabolic and
represented dynamic unipotent subgroup $U$. A second closed subgroup $V$
is intended for the opposite unipotent. Its only required properties are
the ones in the statement. The adelic Haar measures $du,dv$ have relatively
compact rational fundamental domains $S,T$, each of measure one. The
compact test $K$ has positive real $\mu$-mass and $\mu$-null frontier.

`HasGaugeOrbitalFormula` requires the following data. Take finitely many
number fields $E_l$, radii $0<r_l<1$ and positive integer weights $w_l$.
Write $a_n$ for the $n$-th power of the inverse of `ray F χ 1`,
$x_{nl}=\exp(w_l)^n$, and $d_l=[E_l:\mathbb Q]$. For
$t\in\prod_l E_l^\times$ choose $b(t)\in G(\mathbb A_F)$. Suppressing the
subgroup maps, $(t,y,x)\mapsto y^{-1}b(t)x$ for rational $y\in V$, $x\in U$
is an injection into the principal subgroup of $G$. Its image must contain
every rational $g$ for which $y^{-1}gx a_n\in K$ for some $n$ and **adelic**
$y\in V$, $x\in U$.

For each finite place $v$ of $F$ take a finite block of primes of the
$E_l$, tagged by the coordinate $l$. These blocks are pairwise disjoint
and uniformly bounded in size. Let $q_{vi}$ be the reciprocal absolute
norm of the prime in position $i$ of the block at $v$, $P_v(e)$ the mass
$\prod_i q_{vi}^{e_i}(1-q_{vi})$, and $H_v$ a real function on the vectors
of nonnegative orders. Require the sums $\sum_e H_v(e)P_v(e)=m_v>0$ and
the unordered product $\prod_v m_v=L\ne0$ to converge. At all but finitely
many $v$, with $Q_v=1/Nv$, require $H_v\ge0$, $H_v(0)\ge1$, and

$$
 q_{vi}\le Q_v,\qquad q_{vi}(1-H_v(e_i))\le Q_v^2
$$

for every first order vector $e_i$. On integral $t$, let
$H(t)=\prod_v H_v(\operatorname{ord}_v t)$ using the tagged primes in each
block. The product here is Lean's `tprod`. Put $H(t)=0$ off the integral
tuples. Let $B_l$ be the closed mixed-space ball of radius $r_l$ about one.
The two formulas required are

$$
 \left(\int_{V(\mathbb A_F)}\int_{U(\mathbb A_F)}
  1_K(y^{-1}b(t)x a_n)\,du(x)\,dv(y)\right)_{\mathrm{real}}
 = \frac{H(t)}{\prod_l x_{nl}^{d_l}}
   \prod_l 1_{x_{nl} B_l}(t_l),
 \qquad
 \mu(K)_{\mathrm{real}}=L\prod_l\frac{r_l^{d_l}}{\operatorname{unitBallCovolume}(E_l)}.
$$

The first uses `ENNReal.toReal` of the double nonnegative integral, with
$t_l$ embedded in the mixed space on the right. The second uses the additive
covolume on the scale of the closed unit ball, as in `QuasiSplitGaugeCell`.

## Reduction to the ideal count

Push $dv$ restricted to $T$ into the adelic group. This gives a probability
supported on the compact image of the closure of $T$. Apply
`OpenCell.double_unfolding` using the rational injection. The parameter
set is countable by restricting that injection to $x=y=1$. The resulting
sum consists precisely of the real orbital integrals above.

Each prime has absolute norm at least two. The squares of $Q_v$ are summable
by `HeckeEulerProduct.summable_absNorm_rpow` at exponent two. Consequently
`ShellDeviationStatement` supplies the summable absolute deviations needed
for `ShellIdealProfileStatement`. This represents $H(t)$ by a signed sum of
ideal indicators and identifies the corresponding sum of masses with $L$.
The theorem `torusIdealSum` now gives the normalized weighted counts in the
archimedean windows. Substituting the sum of masses in the second formula
gives `HasIdealExpansion` with exactly the same coefficients. This argument
is `HasGaugeOrbitalFormula.hasIdealExpansion`. Closed subgroup inclusions
supply the affineness and finite type used for adelic unfolding in
`quasiSplitGaugeCell_of_orbit`.
