# Finite rank on one irreducible subrepresentation

`LeftCompactFinite K t` asks for the span of the left translates of the
test \(t\) by \(K_\infty\) to be finite-dimensional. Inversion turns this
into the right translate condition `IsInfiniteSubgroupFiniteFunction` on
\(g\mapsto t(g^{-1})\). Here \(K_\infty\) is the pullback of \(K\) along
the inclusion of the infinite adelic group.

Suppose \(K\) is maximal compact and a smooth dimension is given.
`LeftCompactFinite.finiteImage` puts the image of the integrated operator
on each irreducible subrepresentation \(W\) of the canonical quotient into a
finite-dimensional subspace of compact-finite vectors in \(W\). The subspace
can depend on \(W\).

The argument combines infinitesimal character selection with the effect
of convolution on matrix coefficients. `exists_selected_of_irreducible`
uses `existsUnique_infinitesimalCharacter` for the action on \(W\).
For both spherical subgroups trivial the only relevant double coset is
the identity. Selection by invariants therefore places \(W\) inside the
canonical selected subspace for this infinitesimal character.

`integrated_mem_translateSpace` transfers every finite linear relation
among left translates of the kernel to the translates of the output.
In particular the output is fixed at an open finite level. The functions
\(k\mapsto t(k^{-1}y)\), for all \(y\), lie in one finite-dimensional
space by `exists_finiteDimensional_profile`. The same holds for the compact
matrix coefficients of every output by `translateSpace_profile`. Intersect
the level and profile conditions with \(W\). The intersection has finite
dimension by `canonicalSelectedProfile_finite`, and orbit interpolation
shows that all its vectors are compact-finite.
