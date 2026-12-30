# Fixed torus on the simply connected cover

`fixedCoverTorus` proves `FixedCoverTorusStatement`.

`TorusResolution.FixedCover.split` concerns a connected reductive group
over an algebraically closed field with a simply connected derived cover.
Let an automorphism preserve a Borel pair. Suppose an automorphism of the
preimage of the maximal torus in the cover commutes with the projection
and this ambient action. A closed subgroup representing its full fixed
subgroup is a split torus. This supplies a geometric input for Labesse's
elliptic comparison in IV.1.3.

## Identifying the action

`aligned` starts with a split pinning and writes the group automorphism
as a pinned automorphism followed by inner conjugation, using
`PinnedTwist.exists_pinned`. Conjugate the pinned Borel pair to the given
one. Conjugating first or applying the automorphism first gives two
conjugators producing the same pair. Their discrepancy acts trivially on
the pinned torus by `PreservedPairCentre.pair_centralizes`. Transporting
the pinning by the conjugator therefore gives coordinates in which the
torus action permutes the simple coroots.

The pinning on the simply connected cover identifies its torus with the
preimage in the statement. Each simple coroot projects to the corresponding
simple coroot on the ambient side. Thus `permutes` verifies the permutation
identity after projection, cancelling the derived subgroup inclusion and
then the central isogeny on maps from the connected multiplicative group.

## Splitting the fixed subgroup

The argument by retraction adapts the fundamental-weight construction of
`EndoscopicTorusModelProof`. The simple coroots span the cocharacters of
the simply connected torus. The dual fundamental weights form a character
basis permuted by the automorphism. For each distinct restriction of a
basis character to the fixed group, choose one basis character with that
restriction. Sending each basis character to its chosen representative
defines an endomorphism of the character lattice, realized by a torus
endomorphism. Its image lies in the fixed group, because applying the
automorphism preserves these restrictions. It acts identically on the
fixed group by the choice of representatives. This makes the full fixed
group a retract of the split torus and proves the assertion.
