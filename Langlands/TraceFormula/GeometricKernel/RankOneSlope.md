# The rational centralizer weight in twisted rank one

Assume that the based action on simple relative roots has one orbit.
Write $w$ for the corresponding orbit weight and $W(p,x)$ for
`centralizerFlagWeight` at the trivial character, integrated against the
rational quotient measure of the norm-one centralizer. Here $p$ is the
truncation parameter and $x$ is a norm-one adelic argument. The result
combines the regular class count, signed length and ellipticity criterion.

## Compact support at every parameter

For a pair of opposite minimal Levi classes, use the right linear form as
a coordinate. The two strict inequalities have the form $t>b_+$ and
$t<b_-/r$, where $r<0$ is the left form evaluated at the normalized axis.
The pair exhausts the classes by `RankOnePair.exhaust`. Strictly below
both endpoints the set of satisfied inequalities consists of the left
class, and strictly above both it consists of the right class. In either
case the density is one minus one. Its support thus lies in the image
under the inverse coordinate of the closed interval with these endpoints
in either order. This set is compact. Applying the signed integral theorem
proves `FlagMeasures.heightWeight_rankOne` for every $p$ and $x$.

## Slope in the orbit weight

`rankOneUnit` is the fixed relative lift $u_1$ of the constant coordinate
one at the minimal type, so $w(u_1)=1$. Define the real number
$$
 c=\operatorname{Re}\big(W(u_1,1)-W(0,1)\big)
$$
by `regularSlope`. This definition only needs the original orbital
measures in addition to the truncation data, action and regular point.
If the class is elliptic, $W$ is the rational centralizer covolume and
$c=0$. Otherwise there is an opposite pair by the logarithm space
criterion. The signed length formula then gives $c$ as the product of
`FlagMeasures.covolume` and `FlagMeasures.rankOneSlope`, both positive.
In both cases `centralizerFlagWeight_rankOne_add` proves
$$
 W(p+u,x)=W(p,x)+c\,w(u)
$$
by applying the corresponding formula on the height quotient and
multiplying by the kernel covolume.
