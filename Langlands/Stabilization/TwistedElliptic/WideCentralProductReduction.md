# From connected to central-product decomposition

`wideCentralProductCoverTorus_of_wideCoverTorus` derives
`WideCentralProductCoverTorusStatement` from `WideCoverTorusStatement`.
These are the ambient and connected formulations of the geometric adelic
factorization into a simply connected cover point followed by a torus point.

For the given embeddings of `M` and `A` in `K`, use the local product
hypothesis to construct `CentralFactor.ofLocalProduct`. By
`CentralFactor.derivedCover` the cover of the derived subgroup of the open
subgroup `E` gives a cover of the derived subgroup of `A`. The torus in `K`
factors through `A` by containment of images. Its maximality in `A` follows
by composing each larger torus with the closed embedding `a` and applying
the supplied maximality condition in `K`. Apply connected decomposition in
`A` to a preimage of the specified point, then map the resulting product to
`K`. The two compatible inclusions give exactly the indicated composite
through `E` and `M`. This argument makes no connectedness assumption on `M`.
