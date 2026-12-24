# Proof of the iteration and support statements

`iteratedSplitting` proves [`IteratedSplittingStatement`](IteratedSplitting.md)
for every `SplittingChain`. The first conjunct is `SplittingChain.expand` at
the depth; the second combines `SplittingChain.active` at the depth with
`transfer_bijective`. The proof uses only the finite algebra of the chain.

## The expansion

`SplittingChain.expand` proves the formula at every level up to the depth
by induction. The initial weights select the root. At the next level,
expand each coefficient as a sum over its predecessors, interchange the
two finite sums and apply the one-step equation at each predecessor.

## The support

`SplittingChain.active` shows by induction on the level that a partial
tuple with nonzero coefficient has a bijective diagonal. At level zero a
nonzero coefficient forces the root, whose diagonal is bijective by
`initial`. At the next level, a nonzero coefficient has a nonzero summand
in the recursion for coefficients. Its predecessor then has nonzero
coefficient and the edge exists with nonzero stable factor. In
`refine_bijective` the nonzero quotient $e=d/\mathrm{index}$ forces a
nonzero ordinary coefficient $d$, so the binary quotient map is bijective
by `support`. Take its product with the identity on the previously split
factors. The commutative square `square` identifies the next diagonal with
the preceding one followed by this equivalence, up to the changes of
coordinates `before`, `after` and `change`. `transfer_bijective` shows that
bijectivity passes along any change of coordinates (`Coordinates`), and in
particular to any final identification with the full tuple map.
