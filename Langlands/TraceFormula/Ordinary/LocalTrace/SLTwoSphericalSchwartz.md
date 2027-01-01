# Geometric expansion on spherical Schwartz tests for SL₂

Fix a locally compact nontrivially normed ultrametric field $F$, uniformizer
$\pi$, and a circle character $\zeta$ of the center of $G=\mathrm{SL}_2(F)$.
Here “spherical” refers to the **weight**. The tests may have any compact
open level. `SphericalSchwartz` uses `CentralSchwartz` with the upper Borel
spherical function $\Xi$ and the Cartan level $n$ as length.
`SphericalProduct` uses $\Xi(x)\Xi(y)$, length $n(x)+n(y)$ and character
$\zeta\times\zeta^{-1}$ on the two centers.

By `SLTwoSphericalMeasure` and `SLTwoSphericalBound`, for the Cartan weight
$W(g)=|\pi^{n(g)}|_F$ one has

$$W(g)\leq\Xi(g)\leq 2(1+n(g))W(g).$$

The product comparison has upper factor $4(1+n(x)+n(y))^2$.
Applying `CentralSchwartz.changeWeightEquiv` gives the continuous linear
equivalences `sphericalEquiv` and `sphericalProductEquiv` to the Cartan
spaces. They preserve function values. In particular `sphericalTensor`
realizes $f(x)\overline{g(y)}$ on the product.

Use Borel Haar measure on $G$, diagonal Haar with unit subgroup of mass
one, and a quotient measure satisfying the Weil identity of `SLTwoGeometric`.
`π.sphericalDistribution` is the pullback of `π.productDistribution`.
Write $E$ for the elliptic integral of $h(x,y^{-1}xy)$ and $B_w$ for the
split integral of `productSplit` with weight $w$ on the quotient pair.
The latter evaluates $h$ on two conjugates of one diagonal element and
includes its absolute discriminant. Let $v$ be `orbitalWeight` of
`volumeWeight` for Lebesgue measure divided by the positive lattice step.
Then `sphericalDistribution_geometric` gives absolute convergence and

$$J(h)=E(h)-\tfrac12 B_v(h).$$

On conjugated tensors this is `volumeGeometricSide` by
`productDistribution_tensor` and `schwartzDistribution_eq_volumeGeometricSide`.
For smooth $\zeta$, `sphericalDistribution_of_heckePair` proves uniqueness
among continuous complex linear functionals with the prescribed values on
Hecke pairs, by applying `productDistribution_of_heckePair` after the inverse
equivalence. Every character of this finite center has the smooth lift
`smoothCenter`.

`sphericalDistribution_asymptotic` transports the kernel asymptotic of
`SLTwoProductTruncation` to these tests. The unweighted split integral is
absolutely convergent and for every $\delta>0$ the truncated kernel admits
constant coefficient $J(h)+\tfrac12 B_1(h)$ in the sense of `HasConstantTerm`.
For $0<\delta\leq 2$, `sphericalDistribution_correctedConstant` identifies
$J$ with the selected constant minus $\tfrac12 B_1$ under the explicit
hypothesis of constant-term uniqueness for the lattice at parameter one.
