# Passing from stable actions to the neutral model

`SignedWeyl.j` and `φ` are the geometric inclusion of the identity component of the stable model and the induced map on points in geometric coordinates. The latter is injective and takes values in the stable subgroup. `actions` collects the automorphisms carried by stable points into a subgroup using composition and inversion of carried actions.

`exists_iso` identifies the geometric neutral model with the identity component of the full twisted centralizer, compatibly with their maps into the ambient group. This follows by composing the comparison for the model with `exists_stableIdentityIso`.

`exists_neutral` uses `stable_points_product` to write a stable point as a central factor times a neutral point. The central factor commutes with the geometric maximal torus and hence belongs to it. Its action on the quotient is trivial. Removing it and applying the isomorphism gives a point of the neutral model with the same action.
