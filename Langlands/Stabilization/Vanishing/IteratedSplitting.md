# Iteration of stable splitting and support

Arthur, *On the transfer of distributions: weighted orbital integrals*,
§6, (6.1) and Theorem 6.1(b), splits a product over two nonempty blocks.
The coefficient of an ordered pair is
$$e_M^G(L_1,L_2)= d_M^G(L_1,L_2) /
 \big| (Z(\widehat L_1)^\Gamma\cap Z(\widehat L_2)^\Gamma)/
 Z(\widehat G)^\Gamma\big|.$$
The ordinary coefficient is supported on pairs for which the sum of
relative real Levi spaces is an isomorphism. Equivalently, in dual
coordinates the map from $E/U$ to $(E/W_1)\times(E/W_2)$ induced by the
two projections is bijective. Here $E$ models the space for the smallest
Levi, $U$ the space for the group being split and $W_i$ the pair of spaces
for the new Levi groups.

`BinaryStep` uses this support of $d$ as input. `index` is supplied as
the order in the denominator on the support. Zero terms can be omitted.
The map on previously split factors is the identity. `before`, `after`
and `change` are coordinate identifications, used only as equivalences of
sets. `square` says that in these coordinates one passes from the current
diagonal to the next by applying the binary projection on the last factor.

For the iteration on p. 116 of *A stable trace formula I. General
expansions*, `SplittingChain` allows any finite indexing of the partial
tuples at each level, with a distinguished starting point. The starting
diagonal is bijective (one unsplit block). `Recursion` is the family of
one-step equations with the already evaluated factors included. Missing
edges contribute zero. A one-place set has depth zero.

`IteratedSplittingStatement` asserts the sum over the last level with the
coefficients computed recursively from the root. In particular, different
paths to the same tuple are added. It also asserts that every nonzero
coefficient gives a bijective final diagonal, in any coordinates identifying
it with the full tuple map. This is the finite algebra of the iteration.
It leaves the two-block formula, its analytic hypotheses and the
identification of the spaces and values to applications.
