# The norm-one projection on an adelic centralizer

A rational point belongs to the norm-one adelic group. The continuous
norm-one projection fixes it, so applying the projection to an element
commuting with it still gives a commuting element. The norm-one centralizer
includes into the full adelic centralizer, and this inclusion is a section
of the projection. Both maps agree with the principal point inclusions on
the rational centralizer.

The kernel consists of the positive real points of the split component in
the full centralizer. This follows by decomposing a full adelic point into
its positive and norm-one factors and testing whether the latter is the
identity. Rational subgroups are the images of the corresponding rational
point centralizers, using injectivity of principal point inclusion.

`canonicalCentralizerProjection` chooses the canonical split component and
supplies the projection, its section identity, its action on principal
points and its kernel identity.
