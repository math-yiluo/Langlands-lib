# Covering maps from local homeomorphisms with transitive deck actions

`isQuotientCoveringMap_of_isLocalHomeomorph` states the following. Let a group
`G` act on `E` by homeomorphisms (`ContinuousConstSMul`), and let `p : E → X`
be a surjective local homeomorphism with `p (g • x) = p x`. Suppose that for
any two points of the same fibre a unique group element carries the first to
the second. Then `p` is a quotient covering map for `G`
(`IsQuotientCoveringMap p G`), and in particular a covering map.

A surjective local homeomorphism is an open quotient map. The torsor
hypothesis makes the relation "same image under `p`" the orbit relation. For
the disjointness condition, choose an open neighbourhood on which `p` is
injective. If its translate by `g` meets it, then some point `z` and `g • z`
both lie in it and have the same image, so `g • z = z`. Uniqueness in the
torsor hypothesis then gives `g = 1`.
