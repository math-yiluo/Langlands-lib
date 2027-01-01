# Simultaneous limits of the outside normalizing family

Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10),
uses the outside ratios together with the families at the places in $V$.
To split a product one needs parabolic limits for all Levi spaces at a
common parameter. The following results derive these limits in the
partial-product model and apply them to the diagonal torus in $SL_2$.

## Passing to each Levi

`Satake.chamber_hasLimits` assumes a root set, a Levi space $a$, a chamber
$P$, and a Levi $L$ below $a$. The two systems of weights have opposite
Euler blocks off $V$ and opposite scales. Both give partial products, with
finite order for the first system. At a twist $x$ regular for both systems,
the half-shift family on the subsystem for $L$ has limits at every Levi $M$
of that subsystem. The limit is the continued coefficient `Satake.r` at
the orthogonal projection of $x$ to $a\cap M^\perp$.

The proof normalizes the two half ratios using regularity on the roots
of the subsystem. `family_limits` then gives the raw projected values.
Regularity survives projection to $M$. The identity `extends_paired` for
the two opposite products and `Satake.r_eq` identify the raw value with
the continued one there.

## The full split twist axis

For a unitary Hecke character unramified off $V$, `outsideAt_eq_normalizing`
identifies the class value at each Levi with the projected normalizing
coefficient. It uses the determinant formula and `distinct_normalizing`.
`normalizing_hasLimits` specializes the simultaneous limits to the lower
and upper products in that order. `ae_normalizing_hasLimits` intersects
their two conull regular sets for any additive Haar measure on the full
twist axis. It makes no assertion about limits at exceptional twists.

`axisCoefficient χ V L` evaluates `outsideAt` for a fixed Levi $L$ at
the real coordinate of the full twist. This gives all the summands a
common domain of integration. `outsideAt_axis_estimate` proves
`AnalyticEstimate` there for each Levi. The ambient case uses
`outsideAt_estimate`. In the self case
the coefficient is constantly one for characters unramified off $V$ and
zero otherwise. These exhaust the subspaces of the real line.
