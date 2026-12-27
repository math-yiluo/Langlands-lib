# Splitting the outside coefficient into two determinant coefficients

This is an internal consequence of the ordered product construction of
Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.8),
and the splitting argument in `OutsideDeterminantChange`.

Fix a root set, a Levi space, a reference parabolic and positive root
scalings. Use one test per distinct scaled weight. Assume a unitary family
of classes outside V, star compatibility, injective signed vectors, central
twist maps and the indicated radical decompositions. For a finite set
of places disjoint from V, `finiteFamily` divides the finite ordered
ratio at the half shift by its base value. It uses the chamber and its
opposite. By `finiteRatio_eq` the family agrees on the chambers with
`pairFamily` for the finite Euler products, for every shift.

`finiteDeterminant_limit` applies `pair_limit` at regular base parameters
to the tests restricted to those places. `distinct_onPlaces` computes
the limit as `finiteCoefficient`. Regularity holds on a residual set by
`regular_weights`. Continuity from `distinct_estimate` therefore identifies
`finiteDeterminantCoefficient`, defined by the subsequent generic base
limit, on the entire quotient. `finiteDeterminants` collects these
coefficients on the Levi spaces and uses zero elsewhere. Each Levi term
is real analytic and integrable after division by some polynomial weight.
These finite statements use `order_onPlaces`.

Now assume also finite order of the original partial products. For V
contained in T, `determinants_split` expresses the original determinant
coefficient as `combine` of the determinant coefficient outside T and
`finiteDeterminants` on T minus V. It substitutes `finiteDeterminants_eq`
in the second sum of `determinants_change`, using `subsystem_levi` to
check the Levi indices. The splitting weights and projections are exactly
those in `OutsideRatios.combine` from `OutsideChange`.
