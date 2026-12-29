# Coroots under a simply connected derived cover

These lemmas supply a reflection for the stable centralizer in the proof of `StableCorootImageStatement`. They apply to a simply connected derived cover $C\to D\to H$ with a maximal torus $A$ of $C$ mapping into a split maximal torus $S$ of $H$ by $f$.

In `cover_coroot`, start with a split pinning of $H$ on $S$. The inclusion of $A$ and the map $f$ give a map from $A$ to the pullback of $S$ in $C$. This pullback is a torus and is closed in $C$, so maximality makes the map an isomorphism. Its composite with the projection to $S$ is $f$.

The derived cover pinning supplied by `SplitPinning.nonempty_derivedCoverPinning` identifies its torus with the same pullback. Transport the given root datum on $A$ through the resulting isomorphism of tori. Uniqueness of realized root data identifies its coroots with those of the cover pinning. The pinning's coroot equation then identifies each image under $f$ with a coroot of the original pinning of $H$.

`cover_reflection` constructs a pinning on the prescribed $S$ from a realized reduced root datum, an integral base and simple root vectors. For the coroot found above, the corresponding root pairs to two with it. `IsRootDatumOf.exists_normalizing_latticeReflectionIso` realizes the associated reflection by a normalizing point of $H$.
