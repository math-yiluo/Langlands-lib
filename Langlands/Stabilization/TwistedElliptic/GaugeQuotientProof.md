# Additivity of gauge factors along a quotient

`gaugeQuotient` proves [GaugeQuotientStatement](GaugeQuotient.md) for a
closed inclusion $i:K\to B$ and the fppf quotient $\pi:B\to H$ by its
range. Write $l,m,n$ for the given gauge levels and $x,y,z$ for the
respective strip covolumes. The argument derives the comparison directly
from `QuotientIntegrates` and local gauge limits.

## Tangent spaces and the choice of places

The kernel of the differential of $\pi$ is the image of the differential
of $i$, and smoothness gives surjectivity of the former. The
[adapted basis](GaugeSplitting.md) extends the basis of $l$ by lifts of
the basis of $n$. Comparing its cardinality with that of the basis of $m$
gives $b=k+h$.

The [local tests](GaugeFibre.md) use this adapted basis on $B$. If $q$
and $q_m$ are the nonzero trace Gram determinants for it and for the
original basis of $m$, the local density correction is
$$
  a_p=\frac{\operatorname{gramFactor}(q,p)}
            {\operatorname{gramFactor}(q_m,p)}.
$$
For either determinant the finite moduli are one off a finite set.
Thus any finite set $s$ containing the support of the corresponding
`gramFactor` gives its full product. By `hasProd_gramFactor` that product
is one (`eventually_gram`). Take $s$ large enough for both equalities
and for [the fibre condition outside $s$](GaugeOutside.md). Then
$\prod_{p\in s} a_p=1$ exactly.

## Shrinking the tests for fixed $s$

Write $G_p(d,r)$ for `gaugeBall p d r`. For a level $L$ of dimension $d$
and covolume $v$, put
$$
  R_d(r)=\prod_{p\in s}\frac{G_p(d,r)}{G_p(d,1)},\qquad
  C(L,v)=\frac{v}{L.\mathrm{volume}(s)}
             \prod_{p\in s}G_p(d,1).
$$
Dividing by the unit ball mass cancels the scalar relating additive Haar
measure to product measure in split coordinates. Hence `reference_mul`
gives $R_{k+h}(r)=R_k(r)R_h(r)$ for $r>0$.

Patch each level's rectangle at the places in $s$ with its local tests of
radius $r$. By the [patch mass formula](GaugeIntegration.md), the patch
mass divided by $R_d(r)$ is $C(L,v)$ times the finite product of local
test masses divided by their respective $G_p(d,r)$. As $r$ tends to zero
from above these local ratios tend to one on $K,H$ and to $a_p$ on $B$.
Consequently `patch_limit` gives limits $C(l,x),C(m,y),C(n,z)$.

For all sufficiently small positive $r$, the finitely many local tests
are simultaneously open and satisfy the fibre condition. Together with
the condition outside $s$ this makes the middle patch mass the product
of the other two by `integrate`. Its indicator calculation uses zero off
the adelic image and needs no global surjectivity on adelic points.
The same product equality holds after division by the reference volumes.
Uniqueness of the limit now gives $C(m,y)=C(l,x)C(n,z)$. Each coefficient
is positive and `log_coefficient` identifies the corresponding `logFactor`
with its negative logarithm. This proves additivity for every sufficiently
large $s$, with the radius limit taken separately for each such $s$.
