# Compact profiles on the identity component

`linear_profile_bound` starts with a closed invariant subspace of a unitary
representation of a real reductive group. Assume that each finite-dimensional
space of allowed scalar orbit profiles for the maximal compact cuts out a
finite-dimensional space of smooth vectors with the same prescribed
infinitesimal character. Then the dimension cut out is at most a constant
times the dimension of the allowed profiles. This is the representation
argument needed to make the qualitative finiteness theorem quantitative.

Restrict to the identity component. Its maximal compact is the intersection
with the original maximal compact, by the defining matrix equation. This
intersection is open, so finitely many left cosets suffice to cover the
original compact group. On each coset the functional in an orbit profile
changes by composition with a fixed group operator. Thus one space of
profiles on the identity component gives a common finite-dimensional space
on the whole compact, by taking a finite product and evaluating piecewise.

For a matrix representation, all images of intertwiners have profiles in
the space obtained by applying the dual of the matrix space to the matrix
function. Their common finite-dimensional target gives admissibility.
Likewise the dual of the span of a compact-finite orbit gives a finite space
of profiles, placing every such vector in the prescribed smooth eigenspace.
These are the two assertions of `admissible_of_profiles`.

The smooth inclusion of the identity component has bijective tangent map by
`component_tangent_bijective`. Transporting the character along it allows
`finiteLength_profile_bound` to apply, since the component is connected.
Finally, restricting the allowed functions to the smaller compact cannot
increase their dimension. Functionals on the invariant subspace extend by
orthogonal projection, so the resulting estimate holds with the original
ambient profiles.
