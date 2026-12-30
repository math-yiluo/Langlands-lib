# Conjugation and the empty exceptional set

When the exceptional set is empty the outside subgroup is the whole
subgroup. The empty product in the [box formula](TraceDensityInsertion.md)
shows that its real outside mass on any set equals the real mass of
the image for the global measure pushed to the ambient group. Both
use `ENNReal.toReal`, which sends infinity to zero.

`BoxMeasures.map_of_empty` concerns two closed subgroups of the adelic
points of an affine group scheme locally of finite type over a number
field. Each has a global Haar measure and a `BoxMeasures` family.
Suppose a topological group isomorphism is given by conjugation in
the ambient group. Conjugation preserves the condition that a given component is
trivial, so it defines an outside equivalence. If its outside scalar is
one, the image of a compact identity neighborhood has the same real
mass as the original neighborhood. This positive mass determines the
Haar scalar and hence gives equality of the pushed and target measures.
This is the global equivariance needed for adelic transport.
