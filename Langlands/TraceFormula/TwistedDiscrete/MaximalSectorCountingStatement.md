# Polynomial counting for sectors supported on maximal faces

`MaximalSectorCountingStatement` concerns the canonical norm-one quotient of a connected reductive group over a number field. Fix a maximal split torus, a generic cocharacter and induction data with `IsMaximalFaceCompact`. This condition puts the Iwasawa, positive torus and Levi compactness requirements on a single compact subgroup. `exists_maximalFaceCompact` in `MaximalFaceSections` supplies such data.

Assume either that the set of simple relative roots has cardinality at most two or that every maximal proper standard Levi satisfies `CanonicalDiscreteTraceClass`. There is one adapted frame for which the following holds at every compact open finite level inside the chosen compact subgroup.

Let the level-fixed discrete part of a subspace lie in the closed span of an orthonormal family of discrete eigenrows. Suppose each row has an automorphic representative in the sense of `RepresentsEigenrow` and its constant terms vanish along standard parabolics missing at least two simple roots. The subspace satisfies the polynomial estimate `EigenrowBoundOn`. The constants and degree can depend on the level and subspace.

The statement specializes the count of `MaximalFaceSector` by removing its analytic premises. In relative semisimple rank two, the vanishing condition still requires zero minimal constant term. In rank at most one it is vacuous.
