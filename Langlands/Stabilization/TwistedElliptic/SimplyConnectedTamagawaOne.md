# A single rectangle test for Tamagawa number one

These are internal statements for the simply connected ratio in
[RationalGaugeLevels](RationalGaugeLevels.md). They distinguish the
arithmetic computation for one choice of level from the freedom to change
that choice.

## Additive normalization

For a place \(p\) let \(u_{p,d}\) be the mass of the **closed** unit ball
in \(F_p^d\) with the sup norm, using the same additive Haar measure
that `gaugeBall` uses for open balls. This is `gaugeUnitMass d p`, defined
using `additiveUnitMass`. Dividing a gauge mass by \(u_{p,d}\) changes
the additive reference measure to one giving the closed unit ball mass
one. In particular it gives the product of the local integer rings in the
\(d\) coordinates mass one at a finite place.

Write \(r_1,r_2\) for the numbers of real and complex places. The constant
`unitBallCovolume F` is
\[
  c_F=\frac{\sqrt{|\operatorname{disc} F|}}{2^{r_1}(2\pi)^{r_2}}.
\]
Its origin is the mixed embedding of the ring of integers. The finite
integrality conditions pick out that lattice in the diagonal field.
With Lebesgue measure the lattice has covolume
\(2^{-r_2}\sqrt{|\operatorname{disc} F|}\) by Mathlib's
`NumberField.mixedEmbedding.covolume_integerLattice`. Giving the unit
interval \([-1,1]\) and the unit disc mass one divides this by
\(2^{r_1}\pi^{r_2}\). Taking \(d\) coordinates gives \(c_F^d\).

## Absolute and relative assertions

`SimplyConnectedTamagawaOneStatement` asks for each simply connected
semisimple group \(A/F\) over a number field to have **one** dimension
\(d\), level \(a\) of that dimension, and fundamental domain \(D\) for
left translation by the rational subgroup. Write \(m\) for the level's
adelic measure pushed forward from the top subgroup, \(K\) for its
compact rectangle, and \(m_p(K_p)\) for `sliceMass a.dm p a.K`. The
conditions are
\[
 m(D)=1,\qquad
 \prod_p \frac{m_p(K_p)}{u_{p,d}} = m(K)c_F^d.
\]
The product is `HasProd`, with finite sets ordered by inclusion. This
is the single rectangle version of the absolute volume computation.
Indeed, dividing the product measure by the additive covolume factor
should give the adelic measure of covolume one. The equality on \(K\)
requires both convergence and the value of the product.

`GaugeLevelIndependenceStatement` says that on a fixed connected
reductive group any two levels of the same dimension give exactly equal
`GaugeLevel.volume` for all sufficiently large finite sets of places.
The motivation is that a rational change of basis contributes the
moduli of a single rational determinant. Their product is one and only
finitely many differ from one. For a change of rectangle the outside
slices should coincide beyond a finite set, leaving the finite box
formula to compare adelic and local masses.

`SimplyConnectedGaugeRatioReductionStatement` asserts that the absolute
statement implies `SimplyConnectedGaugeRatioStatement`. The expected
calculation uses independence to pass to the indicated level for each
group. Semisimplicity makes the strip the full group with trivial
character torsion, so the strip covolume of each chosen level is one.
Dividing the finite volume by \(\prod_{p\in s} u_{p,d}\) should then
give limit \(c_F^d\) on both sides. Only these common factors cancel in
the ratio. The statements here include no proof of the arithmetic
computation.
