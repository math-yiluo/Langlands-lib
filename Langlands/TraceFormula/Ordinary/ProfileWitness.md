# Irreducible witnesses for a compact profile

`infinitesimalCopies` selects the irreducible subrepresentations of a full adelic unitary representation with infinitesimal character $\nu$. It specializes `selectedIrreducibles` to the two trivial auxiliary subgroups and the trivial character, as in `MainProfiles` for isotypic parts.

`infinitesimalCopies_orthogonal` shows that copies at distinct characters are orthogonal. If their isotypic parts were equal, `isotypicPart_mem_selectedParts_iff` would transfer both central actions to one irreducible copy. Evaluating on a nonzero smooth vector would force the characters to agree. Orthogonality now follows from `isotypicDecomposition`.

`exists_infinitesimalCopy` detects a nonzero intersection of the selected closed span with `profileAtLevel` on an individual copy. Orthogonal projection to an invariant closed subspace preserves this profile. If all the intersections vanished, `inf_closure_sSup_of_finite` with zero bounding subspace and `selectedSubspace_eq` would force the original intersection to vanish.

For a trace term and its inflation along the canonical norm-one projection, `TraceTerm.exists_profileWitness` applies this argument to each character in `profileCharacters`. The comparison `profileSpace_le_adelic` gives the required nonzero intersection at the same compact subgroup, level and coefficient space. This conclusion gives a vector for each detected character without any finiteness assumption on the set of such characters.
