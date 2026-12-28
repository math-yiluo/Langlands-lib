# Uniform conjugation bounds over compact elliptic sets in SL₂

Let $F$ be a locally compact, nontrivially normed ultrametric field and
$G=\mathrm{SL}_2(F)$. Write $R$ for `cartanRadius`, the maximum of the
entry norms. `exists_elliptic_lower_bound` proves that for a compact subset
$C$ of `ellipticSet F` there is a single $c>0$ with

$$
 R(y^{-1}xy)\ge c\,R(y)^2\qquad(x\in C,\ y\in G).
$$

Here ellipticity means that the characteristic polynomial has no root in
$F$. Trace cyclicity makes this property invariant under conjugation.
If the product of the two off-diagonal entries vanishes, the determinant
identity makes the first diagonal entry a root. Thus `offDiagonalMin`,
the minimum of the two off-diagonal norms, is strictly positive at each
elliptic matrix.

## Cartan estimate

By [SLTwoCartan](SLTwoCartan.md) write $y=ktl$ with integral $k,l$ and
$t=\operatorname{diag}(a,b)$. The integral factors do not change the
radius on either side of a matrix. Conjugating $k^{-1}xk$ by $t$ scales
the lower left entry by $a^2$ and the upper right by $b^2$ in
$t^{-1}(k^{-1}xk)t$. Since $R(y)=\max(\|a\|,\|b\|)$ this gives the
claimed inequality with the minimum for $k^{-1}xk$ in place of $c$.
Continuity and compactness of the product of $C$ and the integral
subgroup provide a uniform positive lower bound for these minima.

## Consequences for integration

If $y^{-1}xy$ belongs to a compact target, its radius is bounded. The
estimate confines $y$ to a common compact Cartan cutoff for $x\in C$.
With $C$ a singleton, closedness gives compactness of the preimage of a
compact set under the conjugation map. Thus `integrable_elliptic_orbit`
proves absolute convergence for the conjugated second test at **every**
elliptic argument when that test is continuous and compactly supported.

For two continuous compactly supported tests with the topological support
of the first contained in the elliptic set, take $C$ to be that support
and the target to be the second support. This bounds the support of
`ellipticDensity` by a compact product. The resulting product integral is
absolutely convergent for a Borel measure finite on compacts. Under
σ-finiteness, integration in the second variable and restriction to the
elliptic set yield `integrableOn_elliptic_of_support`. This last argument
requires the elliptic support hypothesis on the first test.
