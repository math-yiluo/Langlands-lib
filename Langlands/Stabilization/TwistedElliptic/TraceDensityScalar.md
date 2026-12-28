# The common outside scalar

Fix two families `BoxMeasures` for closed adelic subgroups of affine groups
of finite type over a number field. A comparison \(e:S^s\to T^s\) in
`OutsideEquiv` satisfies `PreservesSlices` if its one-place restrictions
transport the specified local measures in real masses at every \(p\notin s\).
The choice of one-place measures is fixed as \(s\) varies.

`BoxMeasures.exists_common_scalar` gives a single \(c>0\) such that for
every such comparison and every subset \(A\subseteq S^s\),

\[
  \nu_s(A) = c\,\nu'_s(e(A))
\]

in real masses. The direction of the scalar agrees with the ratio of the
source box mass to the target box mass. This result does not assert the
existence of compatible local measures or comparisons.

For a fixed comparison `exists_scales` obtains a positive scalar from
uniqueness of Haar measure applied to the pushforward. `image_insertSlice`
uses multiplicativity to separate the action on a one-place set and on the
remaining outside group. Apply `BoxMeasures.away_insert` on both sides and
cancel the equal positive masses of a compact neighborhood and its image
at the new place. By finite induction `Scales.restrict` preserves the
scalar for any enlargement of the exceptional set.

To compare two scalars, take fixed compact identity neighborhoods in the
two ambient adelic groups. `OutsideEquiv.eventually_image` makes their
intersections with the outside groups correspond under both comparisons
after a common enlargement. The target intersection is a compact
neighborhood with finite positive mass, so the two scalars agree. If no
such comparison exists, the universal assertion holds with \(c=1\).

Finally, `Scales.tendsto_box_ratio` applies the two box formulas to a
compact outside neighborhood and its image. Their outside mass quotient
is \(c\). If each ratio of one-place masses has limit \(a_p\) as the radius
decreases to zero, continuity of finite products gives the box limit
\(c\prod_{p\in s}a_p\).
