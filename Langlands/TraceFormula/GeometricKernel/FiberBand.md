# Integrability of the weighted diagonal at zero

`Data.fiberBand` pulls the [band restriction](BandIntegral.md) through
the weighted Levi profile and the [splitting of the coroot coordinates](SplitDisintegration.md).
Its variables are a tuple $y$ of fixed orbit weights and a point $r$ in
`SplitFiber`. The latter comprises the kernel of the split projection,
the norm-one Levi and the compact subgroup. The weight includes the
inverse modulus from Levi integration.

`integrable_fiberDiagonal_of_bands` assumes absolute integrability on the
rational parabolic quotient for every natural number width, at the same
truncation parameter $t$. For a transporting based action it gives
absolute integrability of `fiberDiagonal` at $y=0$ against `fiberMeasure`.
The hypotheses on the character, compactly supported continuous function
and class set ensure rational parabolic invariance and adelic radical
invariance. In particular the class set is stable under rational twisted
conjugacy and right multiplication by the twisted rational radical in
each parabolic.

## Proof

`integrable_fiberBand` first transfers integrability to Levi coordinates
using measurability and rational parabolic invariance. The adelic radical
preserves the minimal height. Its character factor is trivial by
`LeviCoordinates.character_radical`, so the weighted profile comparison
applies. The measure-preserving split equivalence and reassociation of
products give the required integrability on the product with `SplitFiber`.

`exists_fiberBand_eq` shows that for each $y$ one natural number width
suffices for every $r$. In the projected height the norm-one Levi contributes
zero, the compact coordinate has height zero and the split component
projects to $y$. Thus the fixed level is the same as at the split section
of $y$, after subtracting $t$ in both cases. Bound the finitely many
absolute orbit weights there by one natural number.

For each natural width, Fubini gives integrability in $r$ for almost
every $y$. Intersect these countably many sets of full measure and choose
one $y$ in the intersection using nonvanishing of Haar measure. Choosing
the width for this $y$ gives integrability of the unrestricted diagonal
there. [Fixed-coordinate invariance](FiberInvariance.md) identifies that
function pointwise with the diagonal at zero.
