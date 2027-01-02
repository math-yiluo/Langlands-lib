# Simultaneous regularity of the local normalizations

The comparison after (3.14) in Arthur, *A stable trace formula I. General
expansions*, §3, pp. 47–48, takes place on imaginary relative twists. This
module derives a common domain for the comparison of rank-one phases and
the normalized chamber families. The local rank-one coordinates are those
of the outside root system. The factors themselves are inputs.

`PairedFactors P q` requires `RegularScalar` for each positive factor in
$P$. Near each point where this factor is nonzero the opposite orientation,
expressed in the same coordinate, must be a nonzero constant times its
conjugate. `of_eq` suffices when there is exact equality at all such points.
The scalar estimates for gamma factors and rational functions of multiplicative
twists are given in `RegularScalar`.

For a chamber of the subsystem for $L\leq a$, `PairedFactors.centers` is
the open set where every positive scalar evaluates to a nonzero value. It
has full Haar measure on $a\cap L^\perp$ in the sense of inverse image
under the inclusion. Each coordinate is a linear functional on this space.
Its representing vector is the restricted root, which belongs to the
space and is nonzero by positivity. Surjectivity and Haar disintegration
therefore pull back the one-variable conull set. There are only finitely
many roots. The operator norm bound on each coordinate gives polynomial
growth of degree at most one, and `PhaseFactors.of_conjugate` supplies the
controlled phases on any retained subset.

`SectionFamily.LocalNormalization D N` specifies these pairs for each
spherical global label of each Levi below $N$. Its `domain` pulls the
regular sets back by `D.parameter` and intersects them with a measurable
conull domain on which the normalized matrix coefficients are families.
The measure comparison uses `D.haar`. The theorem `phase` then gives
`PhaseFactors` on this single domain for all directions, without choosing
an exceptional set for each ray. The local opposite relation and the
factorization of the actual intertwining operators are separate inputs.
