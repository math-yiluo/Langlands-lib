# The scalar split component of Weil-restricted general linear groups

For a finite separable field extension `L/K` and positive rank, the composition of the
scalar embedding of `GL_n` over `K` with the actual affine Weil unit is a split component
of `Res_{L/K} GL_n`. Every element of `Gal(L/K)` fixes this embedding. Both assertions
are recorded in `WeilGeneralLinearScalarTorusStatement`. The morphism
`weilGeneralLinearScalarMap` is defined for every finite extension `L/K`.

The ordinary scalar embedding and the Weil unit are closed immersions. In the point
functor of the restriction, extension of coefficients takes a scalar point to a central
point, which gives centrality of the composition. For the rank bound, the counit on
lattice point functors takes any closed central split torus in the restriction to a closed
central split torus of the same rank over `L`. This uses `counit_classify_surjective` and
`isCentralNat_counitTrans`. The scalar split component of `GL_n` over `L` bounds the
rank by one. A central split torus containing the displayed embedding therefore has
rank one. A closed immersion between split tori of equal rank is an isomorphism.

The Galois assertion is checked at the universal affine point of the base group.
`unitGroundPointsEquiv_unit` identifies the point of the restriction with extension of
coefficients, and `conjugate_extend` fixes that extension.
