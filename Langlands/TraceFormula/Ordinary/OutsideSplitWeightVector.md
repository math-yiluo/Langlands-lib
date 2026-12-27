# The coroot and its twist in the split rank-one calculation

This module relates the distinct-weight convention of `Satake.distinct` to
`SplitDual.normalizingCoefficient` for the split torus of SL₂, using the
order of the factors in Arthur, *A stable trace formula I. General expansions*,
§3, (3.7)–(3.8). The positive root is 2 in the chosen real coordinates, so
`rootScale` is one half and `axisWeight` is 1. Restriction to the whole axis
is the identity. Consequently the positive chamber gives one weight and its
membership in a scaled set of roots is equivalent to membership of 2 in the
original set.

`axisTest` uses the lower root with scale −1 in coroot coordinates. The signed
vectors are distinct by the chamber criterion, and compatibility with the
star operation follows from that of the upper test by inversion. For any
outside family in the split model, `axisTwist` evaluates the functional on
the coroot, applies the imaginary norm character
at a uniformizer and embeds the result into the dual torus. The formula
`twistAt_eq` gives exactly the exponential in the Euler block.

For the global comparison, let χ be a Hecke character of a number field K
and let V be a finite set of finite places containing every finite place
where χ ramifies. This condition ensures that the retained uniformizer
values give the unramified Euler factors of `family χ V h`. In `axis_order`,
the partial L-function of χ⁻¹ outside V gives finite order. Pulling the test back to
root coordinates changes the scale to −1/2. Since the chamber itself is a
transversal, `Satake.distinct_eq` and identification of the two partial
products with `lowerL` prove `distinct_normalizing` for each Levi space.
