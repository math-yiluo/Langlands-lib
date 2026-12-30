# Recovering the lifted torus actions

The lemmas `stable_of_projected` and `ambient_of_projected` reduce the
action calculations in [the aligned commutator criterion](AlignedCommutators.md)
to identities on geometric points. The input in each case is a morphism
from an enlarged torus to the corresponding target covering torus.
Pull it back across the alignment and include the result in the source
simply connected cover.

For the ambient action, apply
[`LiftedConjugation.of_commutator`](ToralCommutator.md) with the derived
cover of the enlarged ambient group. The projected identity determines
the corrected point on the cover. The action law identifies this point
with the value of the lifted action. The comparison of the covers then
returns the right factor to the target torus.

For the stable action the relevant derived cover is that of the enlarged
stabilizer. The central factor description of the stabilizer supplies
this cover. Its projection followed by inclusion in the ambient group
is the stable cover map. As the inclusion is injective on geometric
points, the required identity can be checked in the ambient group.
After applying the toral commutator lemma inside the stabilizer, keep
the same local lift and compose the projection with the inclusion. The
image of a central element centralizes the included stabilizer, exactly
the ambiguity allowed in the stable action. The comparison on the
stable covering torus gives the asserted right factor.
