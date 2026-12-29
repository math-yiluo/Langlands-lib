# Extending the rational embedding

Assume the scales of natural numbers are unbounded. By `FieldRationalBound`
the field has characteristic zero and the rational unit interval in absolute
value has scales bounded by some \(D\). Enclose the sublevel set of \(D\) in
a compact set \(S\) by `FieldScaling`.

For each neighborhood \(U\) of zero choose a nonzero \(t\) with \(tS\subset U\)
using contracting powers and compactness. Choose a natural number \(n\) with
\(v(n)>1/v(t)\). For all sufficiently small rational \(q\), one has
\(|qn|<1\), hence \(v(q/t)\le D\). This puts the image of \(q\) in \(U\).
Continuity at zero gives continuity of the rational ring homomorphism.

Equip the target with the additive group uniformity. Local compactness gives
completeness, and the continuous additive map is uniformly continuous.
`IsDenseInducing.extendRingHom` extends it along the dense rational embedding
into the reals. The resulting continuous real scalar action makes the field a
locally compact real vector space, hence finite dimensional. The consequence
`Real.nonempty_algEquiv_or` of the fundamental theorem of algebra identifies
it with the reals or the complexes. The linear maps from these finite-dimensional
spaces are continuous, providing the ring equivalences in the direction needed
to transport compact subgroups.
