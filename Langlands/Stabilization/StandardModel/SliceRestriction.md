# Ambient roots and their restrictions

For a charted inclusion $A\le T$, `embedding` is the inclusion in point coordinates. `WeylCoordinates.pull` makes its pullback on characters an integral linear map `restriction`. An ambient weight space lies in the corresponding restricted weight space by substitution in the weight equation.

When the centralizer of $A$ in the neutral group is $T$, every ambient root restricts to a nonzero weight. Otherwise the exponential curve of a nonzero root vector commutes with $A$ and lies in $T$. Conjugating the curve by $T$ then fixes the vector by injectivity of the exponential curve construction. This contradicts the nontriviality of the root character.

`Ordered` asks that the chamber on $T$ be induced from the chamber used by `SliceSpectrum` on $A$. For each positive restricted weight, `ambient_card` counts the ambient positive roots above it. The two decompositions from `MatrixRootLine.decomposition` have equal span. Independence of the restricted spaces implies that a restricted space is the sum of precisely the ambient spaces above it, as shown by `refine_space`. The zero ambient weight has zero restriction and all nonzero summands have dimension one by `MatrixRootLine.line`. Thus their number equals the dimension of the restricted space, with the same scheme comparison hypotheses as in `MatrixRootLine`.
