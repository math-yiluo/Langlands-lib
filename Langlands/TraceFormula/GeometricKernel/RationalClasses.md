# Finite class decomposition of the rational diagonal

`rationalIntegral` integrates `quotientRationalDiagonal` against the
canonical quotient measure. This internal construction uses the
periodized rational kernel, summing over all rational parabolic points.

`rationalDiagonal_classes` gives a finite set of coarse classes depending
on a compact bound for the test support. For continuous tests with that
bound, all other class diagonals vanish and the full rational diagonal
is the finite sum over the given set. This pointwise identity holds at
every truncation parameter and for arbitrary circle characters.

The proof applies `classFiniteness` with radical element one. If the
central average contributes, a central translate of the test argument
lies in the prescribed compact set. The unique coarse class of the
rational index must therefore lie in the finite set. The predicate
`Splits` records both the decomposition and vanishing off this set.
The proof carries these facts through the rational sums using compact
support modulo the split centre, then through the coset sums using
finiteness of the cutoff support, and finally through the finite
alternating sum over parabolics.

`rationalIntegral_classes` assumes the Siegel covering and relative
partition, a continuous character trivial on the rational group and
canonical split centre, and a continuous test with topological support
in the compact set. For sufficiently deep parameters the full quotient
diagonal is integrable, the classwise integrals of its individual norms
are summable, and the class integrals sum to the full integral. The
depth threshold is independent of the compact support bound. Indeed
`quotientRationalDiagonal_integrable` applies to each coarse class. The
pointwise finite decomposition gives the same finite set at every
quotient point, so integration commutes with this sum.
