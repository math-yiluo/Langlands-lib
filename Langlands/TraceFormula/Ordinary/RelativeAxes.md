# Orthogonal splitting of the relative twist axes

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 47–49, integrates the relative parameter of (3.14)
in stages before (3.15). For a chain $M\le K\le N$, write $U,V,W$ for
the corresponding Levi spaces in the real parameter model. In this
order $W\subset V\subset U$. The imaginary unit is suppressed in the
real coordinates.

`RelativeAxes.join` implements
$$
(U\cap V^\perp)\times(V\cap W^\perp)\longrightarrow U\cap W^\perp,
\qquad (x,y)\longmapsto x+y.
$$
The two summands are orthogonal, so addition preserves the Hilbert
product norm. To see surjectivity, project a vector $z$ onto $V$.
The difference $z-\operatorname{pr}_V z$ lies in the first space.
Subtracting this difference from $z$ shows that the projection is
orthogonal to $W$ and hence is in the second space. The resulting
linear isometry and the identification of the Hilbert product with
the ordinary measurable product both preserve volume.

`OutsideData.join` transports this equivalence to the Pontryagin duals
using the coordinate maps. `NormalizedAxes` specifies that each axis
measure becomes Euclidean volume in those coordinates. Under that
normalization `measurePreserving_join` proves the product measure
formula, and `axis_sFinite` gives s-finiteness.

`HeightPairing` specifies how the coordinates pair with reduced
heights through the circle exponential, including orthogonal projection
of the height under Levi inclusion. With this compatibility, the
second component pairs trivially on the smaller relative domain.
Thus `restrict_join` recovers the first component by character
restriction. On the full domain `join_pullback` shows that varying the
second component multiplies the character by the pullback from $K$.
The normalization and height compatibility are hypotheses on the
chosen coordinates.
