# Local and outside slices for the two special projections

`SpecialRationalBox` compares the masses of two pairs of adelic boxes with
one common kernel slice. This module gives sufficient conditions for those
boxes in terms of the factors of the adelic group.

`OutsideSlices` specifies the exceptional set $s$, both outside transport
maps and a comparison from the outside part of the rational target image
to that of $J$. The latter acts by conjugation at each place. Choose compact
identity neighborhoods $C,E$ in the outside parts of the two inner
stabilizers and $A$ in the outside factor of the kernel. The two projections
must have slice $A$ for the corresponding sets. On the rational side the
sets are transferred by the comparisons and pulled back by the inclusions.

`LocalSlices` uses two pairs of representations at a place $p$. It specifies
three chart ratios. The two inner groups are compared to their rational
models with ratios $a,b$, and the rational target is compared to $J$ with
ratio $a/b$. The target rational tube is the same in the last two comparisons.
For sufficiently small positive radii the two projections must have the same
slice $W_p(r)$, a neighborhood of the identity with compact closure, in
the kernel group over the completion. The local sets in these slice
conditions are the projections of the tubes to $p$, with the preimages
under the inclusions taken on the rational side.

## Assembly

`productBoxes_of_slices` uses matched representations and such data at
every place. It combines the local and outside comparisons into transport
tests and an image test. Multiplicativity of the finite product under
division gives the required factor. The kernel set is the rectangle with
factors $A$ and $W_p(r)$ for $p\in s$.

Finiteness of $s$ lets one impose the slice conditions and σ-compactness
from `RatioAt.eventually_isSigmaCompact` simultaneously for all $p\in s$.
`measurableSet_box` applies to the four boxes used in the projections.
The preimages of the rational boxes are measurable by continuity.
The neighborhood and compact closure properties follow from the two
corresponding rectangle lemmas. Finally `RatioAt.subsets` supplies the
support conditions for `factorsAt_box`. Use `FactorsAt.preimage` for the
rational sets and apply `fiberBox_of_slices` twice, once to each projection.
