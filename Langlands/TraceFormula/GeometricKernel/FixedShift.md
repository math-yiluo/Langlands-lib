# Translation by a fixed split direction

For an upper index \(J\) and orbit weights \(y\), `fixedShift` is the
positive adelic split point with ordinary coordinates `splitSection J y`.
It converts addition to multiplication. `fixedShift_mul` factors the
split point at `splitEquiv J (y,v)` into this translation and the point
at the complementary coordinate \(v\). Both facts come from the group
isomorphism underlying the relative coroot coordinates.

`fixedShift_fixed` proves that the adelic automorphism fixes this point.
Indeed, `exists_torusPoint_relativeSplitAdelicPoint` lifts it to a positive
point of the maximal split torus. By `splitHeight_section` its character
logarithm is the functional of `fixedLift J y`, a vector fixed under
the torus action. Functoriality preserves positivity and gives the same
logarithm for the transformed point. Injectivity on the positive subgroup
and the commutative square of the based action give the assertion.

The corresponding minimal height increases by \(X=\texttt{fixedLift}\ J\,y\)
under left translation. `dual_add_fixed` proves the linear identity
behind `dual_fixedShift_mul`. For \(X\) in the fixed relative space of
\(J\), the fixed-height map is the identity on \(X\), by injectivity of
the orbit projection on the minimal fixed relative space. The level
projection at \(J\) also fixes \(X\), since the roots in \(J\) vanish
on it. Thus adding \(X\) leaves the difference of these projected
heights unchanged. Every strict weight test in the signed dual entry
from \(I\) to \(J\) is unchanged, including at its boundary. For
\(I\not\subseteq J\) both entries are zero.
