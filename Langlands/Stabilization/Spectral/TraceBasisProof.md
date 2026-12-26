# Proof of extension by finite truncations

This is the algebraic step in the comparison of expansions in
Mœglin–Waldspurger, vol. II, X.5.4, pp. 1210–1211, under the hypotheses
in `TraceBasis`. The theorem `change_basis` proves `ChangeStatement`: the
two block finiteness equivalences are `Blocks.finite_iff` for each side,
and the private lemma `extend` gives the four remaining conclusions in
one direction. It is applied once to $M$ and once to $M^{-1}$, with the
roles of the two bases exchanged.

`Blocks.finite_iff` uses the two finite covers. The support inside a block
lies in a finite union of visible supports. Conversely the visible support at
a type lies in the union of the supports in the finitely many blocks seen
by that type.

First consider a finitely supported vector. Expand it as the sum of its
coordinates times the single-coordinate vectors. Applying a linear form
gives `linear_value`. Taking coordinate evaluations after the change gives
`change_finsupp`, while evaluation of the new traces on a fixed test and
the column identities give `Represents.finite_trace_eq`.

For an arbitrary family finite in each block, each output coordinate uses
only the support in the finitely many source blocks of its block. So
only finitely many summands of the coordinate formula at each output index
are nonzero, which is the first conclusion of `extend`. More
generally `truncate` keeps the support in all source blocks of a finite
list of output blocks, together with any specified finite list of input
blocks. On the latter the truncation is exact. On the former its ordinary
matrix image is the proposed coordinate formula, by equality of every
summand that can contribute.

Apply this with a singleton output block to see that the image has finite
support there. For inversion at $i$, keep the input block of $i$ and all
output blocks needed by the inverse at $i$. The calculation then reduces
to ordinary inversion on a finitely supported vector. For a test of a given
type, keep the blocks visible at that type on each side and use the finite
trace identity. The reverse calculation starts from the same finite trace
identity evaluated at the inverse image of a finitely supported vector.
