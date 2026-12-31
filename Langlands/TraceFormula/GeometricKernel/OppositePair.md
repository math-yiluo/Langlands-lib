# Opposite linear forms from compact support

For a family of affine cuts on a nontrivial real topological vector
space, suppose the homogeneous weak inequalities cut out zero. If the
facet weight has support in a compact set, `exists_oppositePair` gives a
coordinate on the space and identifies two distinct indices. The first
linear form is the coordinate, the second is a strictly negative multiple
of it, and all other forms vanish. The coordinate is a continuous linear
equivalence when scalar multiplication is continuous.

This internal lemma isolates the linear algebra behind a signed length
formula for the regular rank-one weight. It allows arbitrary levels,
including levels for which the core is empty.

If a form is positive on a vector, dilating the vector eventually exceeds
both the corresponding level and a bound for the form on the compact set.
The weight there is zero, so exactly one inequality is violated. Hence
two different forms cannot both be positive on any vector. This also
excludes a strict violation by a constant inequality.

Choose a vector on which one form is positive and normalize its value
to one. A nonzero vector in the kernel would make some other form positive.
Adding a large multiple of this kernel vector to the normalized vector
would make both forms positive. The kernel is therefore zero and the
normalized vector spans the space. Applying uniqueness in both directions
of the line gives the two indices and proves vanishing for all others.
