# Fixed vectors over a restricted weight

`mem_roots_fixed` expresses the roots for a torus in a subgroup through the ambient weights fixed by a differential. It assumes the inclusion is monic on schemes and its differential has image the Lie algebra of the fixed subgroup. Injectivity of the differential identifies nonzero vectors and allows the torus weight condition to be tested after inclusion.

`exists_fixed_iff` concerns an endomorphism permuting root spaces according to a twist. Fix a nonzero restricted weight whose space is invariant, and assume that on each root space the first return is scalar. A nonzero fixed vector occurs in that restricted weight exactly when at least one root above it has return scalar one.

Indeed, if all return scalars differ from one, a geometric sum expresses every vector of each contributing root space as a difference `f y - y` in the restricted weight space. The decomposition into root spaces then makes the difference map surjective there. In finite dimension this excludes nonzero fixed vectors. Conversely, when the scalar is one, sum the iterates of a nonzero vector up to the first return. The sum is fixed by cyclic reindexing. The initial weight occurs only once, so independence of distinct weight spaces makes the sum nonzero.
