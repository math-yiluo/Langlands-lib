# First return at the prescribed geometric torus

`pinnedReturn` proves `PinnedReturnStatement`. Choose the pinned automorphism supplied by the quasi-split chart. Admissibility supplies a preserved Borel pair whose torus has the prescribed geometric image. Apply `SignedRoot.fixed_alignment` to obtain an ambient isomorphism commuting with the twist and identifying these torus images. The two closed representatives of that image give a torus isomorphism `e`. Cancelling the inclusion in the ambient group shows that `e` intertwines the two torus automorphisms.

Transport the pinned datum through `e` by `torusTransportRootDatum`. The indices and their permutation remain unchanged. Uniqueness of the root datum at a split maximal torus identifies its pairs with the geometric pairs, and a regular cocharacter for the prescribed torus completes the geometric model.

The period depends only on the permutation. The sum of the Cartan pairings over an orbit is unchanged by lattice transport. When that sum is one, the sum root `c` has the same index as before, since its root character is the sum of the initial character and its half-period translate. This proves that the predicate `long` is preserved.

Finally, pull a vector on the prescribed root line back to the pinned line by the inverse ambient isomorphism. Its differential commutes with powers of the differential of the twist. The return formula `pinned_sign` thus applies to the pulled back vector. Injectivity of the differential gives the claimed sign on the original vector.
