# Enumerating a finite normalizer quotient

`NormalizerEnumeration.exists_fibre` constructs a full `WeylFibre`
from a charted torus contained in the neutral subgroup and finiteness
of its normalizer cosets in the group.

If there are $k$ such cosets, among the powers of a normalizer element
from zero through $k$ two lie in the same coset. Hence the $k!$th power
belongs to the torus. Every larger torus normalizes the given one by
commutativity and has $k!$th roots for all its elements by its chart.
This proves maximality. `TorusChamber.based` supplies the positive
roots. Choose a normalizer representative from each coset and apply
`WeylCoordinates.change_exists` to its conjugation on the torus.
The integral matrix of the resulting character map satisfies the
required evaluation identity.
