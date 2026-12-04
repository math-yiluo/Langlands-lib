# Open preimages in a covering over a discrete product

Throughout, `I` is a discrete space and `eB : X ≃ₜ I × Y` identifies a base
`X` with a disjoint union of copies of `Y` labelled by `I`.

## Opens on the copies

`productComponentOpen eB O i` is the open of `Y` cut out by an open `O` of
`X` on the copy labelled `i`, namely the set of `y` with `eB.symm (i, y) ∈ O`.

The following results assume that `O` is preconnected. The label
`(eB x).1` is then constant on `O`, because it is a continuous map to a
discrete space.

- `productComponentOpen_eq_bot_of_ne` states that the open on every other
  copy is empty.
- `productComponentOpenHomeomorph eB O x` identifies `O` with its open on the
  copy of a point `x` of `O`, by the second coordinate of `eB`.
  `productComponentOpenHomeomorphOfPoint` does the same starting from any
  point of the open on a copy.
- `preconnectedSpace_productComponentOpen` states that every
  `productComponentOpen eB O j` is preconnected. It is either empty or
  homeomorphic to `O`.

## Preimages in the cover

Suppose further that `eE : E ≃ₜ I × Z` and maps `p : E → X`, `q : Z → Y`
satisfy `eB (p x) = (id × q) (eE x)`. Then `p` keeps the label and applies
`q` on each copy. `productComponentPreimageHomeomorph eB eE p q h O` is a
homeomorphism from the preimage `p⁻¹ O` to the disjoint union over `i` of the
preimages `q⁻¹ (productComponentOpen eB O i)`. The map is `eE` on underlying
points (`productComponentPreimageHomeomorph_index`,
`productComponentPreimageHomeomorph_val`). Its inverse is continuous on each
summand. It is open because the image of an open set is a union of preimages
of open slices `{i} × V` of the discrete product.

## Locally constant functions

`locallyConstantSigmaEquiv R M` is the linear equivalence between locally
constant functions on a disjoint union `Σ i, V i` and families of locally
constant functions on the summands `V i`. It is given by restriction to the
summands and by gluing.
