# The right radical integral and the rational quotient kernel

`Langlands.TraceFormula.GeometricKernel.Adelic.comparison` proves
[`ComparisonStatement`](Comparison.md) for every standard twisted parabolic
indexed by a union of simple-root orbits. Write $A=G(\mathbb A_F)$,
$H=G(\mathbb A_F)^1$, $Z$ for the positive split centre and $\tau$ for the
adelic automorphism induced by $\theta$. Take a continuous compactly
supported test $f$ on $A$ and put $f^1(g)=\int_Z f(zg)\,dz$.

## Restriction to the norm-one group

`measurePreserving_canonicalNormOneQuotientHomeomorph` identifies the
rational quotient measure on $H$ with `RestrictionSplitCentre.canonicalMeasure`.
By [central averaging](CentralProof.md), $f^1$ is continuous and supported in
$ZC$ for some compact $C$. If $x\in H$ and $f^1(x)\ne 0$, write $x=zc$
with $c\in C$. Then $c=z^{-1}x$, so the second coordinate of $c$ under
[`centreCoordinates`](NormOne.md) is $x$. The image of $C$ under this
continuous projection is compact and contains the support of the restriction.

For the chosen based action, [`TwistedParabolic.based`](../TwistedParabolic/BasedProof.md)
gives transport of the standard subgroups. Apply the
[adelic structure theorem `kernelStructure`](StructureProof.md) at the given orbit index. In the
rational Levi decomposition, pairing $m$ with the identity of the radical
lattice puts $m$ in the rational parabolic, hence in $H$ by the product
formula. The whole adelic radical $N$ lies in $H$ by
`unipotentPoints_le_normOne`, and $\tau$ restricts to `normOnePointsIso`.
Thus $x^{-1}m\tau(ny)\in H$ whenever $x,y\in H$.

## The change of variables for one Levi point

Now fix arbitrary $x,y\in A$. With $m$ ranging over the rational Levi and
$n\in N$, set
\[
 L_m(n)=\omega(y) f^1(x^{-1}n^{-1}m\tau(y)),\qquad
 R_m(n)=\omega(y) f^1(x^{-1}m\tau(ny)).
\]
The rational decomposition and the action on the lattice allow
[radical unfolding](UnfoldingProof.md) for the test $f^1$. This gives
$K(x,y)=\operatorname{unfolded}(x,y)$ and the series of integrals of
$L_m$ with this sum. Each $L_m$ is integrable for the Haar measure $dn$
that gives the rational lattice covolume one.

The automorphism $a_m(n)=m\tau(n)m^{-1}$ preserves membership in the
rational lattice. The radical scheme is smooth, connected and unipotent,
so its adelic image has compact rational quotient. Consequently
`RadicalUnfolding.measurePreserving_inv_apply` applies to
$e_m(n)=a_m(n)^{-1}$. Preservation of the lattice gives preservation of
Haar measure by $a_m$, and unimodularity gives preservation by inversion.
Both preserve the same scalar multiple $dn$ of Haar measure. Since
\[
 x^{-1}e_m(n)^{-1}m\tau(y)=x^{-1}m\tau(ny),
\]
we have $R_m=L_m\circ e_m$. In particular $R_m$ is integrable and its
integral equals that of $L_m$.

## Exchanging the sum and the integral

Apply the support bound in radical unfolding to the singletons $\{x\}$
and $\{y\}$. It gives a finite set $S$ of Levi points outside which $L_m$
vanishes identically. The same $S$ works for $R_m$ even though $e_m$
depends on $m$. Thus the pointwise series is summable everywhere and
$\sum_m\int_N |R_m(n)|\,dn$ is finite. The sum is integrable by the finite
sum rule, which also gives
\[
 K(x,y)=\sum_m\int_N R_m(n)\,dn
       =\int_N\sum_m R_m(n)\,dn.
\]
The character occurs only as a scalar at $y$.

The [source conventions](Comparison.md#source-conventions) identify these
two orders. For the untwisted group over $\mathbb Q$ and trivial character,
the first is Arthur's formula on p. 924. With trivial character and a
rational twisted Levi point written as $m\delta_0$, the second is the
formula of Müller–Wakatsuki §12 in the chart $g\delta_0$. These comparisons
on $H$ use the restricted central average in the common test class.
The quotient formula and the left radical expression correspond to
Labesse–Waldspurger §§8.2 and 10.1.
