# Character-twisted isotypic trace factorization

This is the character-covariant variant of the isotypic factorization in
`IsotypicTrace.OccurrenceReduction`. The covariant map sends fixed vectors of
an open subgroup to fixed vectors in its intersection with an open subgroup
in the character kernel. Taking a nonzero component of the map between copies
of the local representation yields a bijective self-intertwiner with the
character covariance by irreducibility.

After factoring out this local intertwiner, the unweighted isotypic trace
factorization applies to the remaining map. It expresses the original trace
functional on changes of the distinguished test by a scalar multiple of the
twisted local trace, as asserted in
`exists_characterTwisted_trace_factorization`.
