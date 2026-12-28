# Outside coefficients at the level of an adelic test

For the split diagonal Levi of $\mathrm{SL}_2$, the construction of the
outside factors in Arthur, *A stable trace formula I*, §3, (3.7)–(3.10),
uses an unramified parameter at every place outside $V$. This module derives
a convention for integrating these factors against a full adelic test on the
Levi. Here $V$ records the finite exceptional places. The archimedean places
are always excluded from the outside product.

`AtLevel V f` means left invariance under the standard integral level away
from $V$. If `testTransform χ f x` is nonzero, left translation of the integral
by any element of this level shows that the twisted character is trivial on
it. The logarithmic height vanishes on this compact subgroup, so the original
character is also trivial there (`trivial_of_transform`). Inserting one local
unit at a time proves `ramified_of_transform`.

For a class in the support of a discrete component at radius $t$, write $ψ$
for its `discreteCharacter`. By `selected_iff`, a family is selected exactly
when the ramification of $ψ$ lies in $V$ and the family is the one given by
$ψ$. One implication follows from `discreteFamily_iff` and the ramification
bound for a label. Conversely the character action makes a nonzero vector
from the support condition fixed by the outside level. Commutativity of the
outside algebra then gives a label, and `discreteFamily_iff` applies again.
Thus a nonzero transform at this level implies unique selection
(`selected_of_transform`).

`outsideAt` uses the ordered determinant coefficient on the twisted family
when the ramification lies in $V$ and zero otherwise. On selected families
this agrees with `axisOutside` on their translates (`outsideAt_of_selected`).
For $V\subseteq T$, `correctionAt` uses the finite factor on $T\setminus V$
with the same zero convention **at $V$**. Hence `outsideAt_split` follows
for unitary characters from `axisOutside_split` or the vanishing of every
correction term. The analytic estimate also extends by zero. Applying
`integrable_heightPairing` gives absolute integrability for a single supported
class against the transform of a smooth compactly supported test, with any
additive Haar measure on the quotient in orthogonal coordinates. This last
bound requires no level condition and asserts no sum over discrete classes.
