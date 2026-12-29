# Profile vectors in an inducing class

For a discrete class before central projection at radius $t$, `DiscreteComponent.profileVectors` is the subspace of the chosen irreducible model fixed by the finite level and satisfying the specified bound on archimedean matrix coefficients. The coefficient condition tests every algebraic linear functional on the representation space. Its nonzero vectors witness `DiscreteComponent.Visible`.

`finite_profileVectors` takes one occurrence of the irreducible class in the discrete family. The intertwining isometry back to that occurrence, composed with inclusion into the trace space, carries the vectors into `TraceTerm.profileSpace`. Indeed they belong to the selected isotypic part, inherit the finite level and pass every continuous coefficient test there by pullback. Injectivity gives finite dimension under `DiscreteComponent.FiniteProfiles`.

For a section satisfying the linear relations of the left translates of a test, `InducingSections.eval_mem_profileVectors` applies at each point covered by `ProfileBound`. The proof uses the translated finite-level invariance and interpolation of the compact orbit, then Levi covariance. This gives a common finite-dimensional target for the evaluations when the twist varies.

This internal refinement of the visibility argument in `InducingProfiles` is for bounding induced test operators in Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49, (3.14)–(3.15).
