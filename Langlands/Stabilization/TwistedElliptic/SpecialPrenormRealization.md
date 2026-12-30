# A real twisted inner form with orthogonal centralizer

`SpecialPrenormRealizationStatement` specifies data over the real field for
the degree-four test in `SpecialPrenormUnitaryStatement`. The point is the
identity in a rational twisted chart, with a geometric Borel pair preserved
by the twist. In geometric coordinates the group is identified on points
with the determinant-one matrices. Write $P=\operatorname{diag}(1,1,1,-1)$
and let $J$ be the antidiagonal matrix with entries $1,-1,1,-1$ from top
to bottom. The prescribed Galois action is the unitary one for $P$ and
the full twisted centralizer consists of the matrices preserving $P$ by
ordinary congruence. The pullback of the group descent cochain at the
involution has matrix $aP J^{-1}$ with $a^4=-1$ and $\sigma(a)a=1$.

This is an internal example designed to test the specialness condition in
Labesse (2004), III.4.3 (p. 504), in the existence question of III.4.9
(p. 509). In particular `TwistedInnerForm` includes the pinned quasi-split
chart, a geometric group-scheme isomorphism and both descent laws of III.2.
The example is specified independently of the implication proved by the
matrix test.
