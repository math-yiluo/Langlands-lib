# Split orbit bounds on joint eigenvectors

`RealizesFiniteVector` records automorphy of the evaluated function,
invariance by the canonical rational subgroup and almost everywhere
agreement with the given quotient vector on representatives. Compact
finiteness of the vector and membership in one irreducible summand
are separate hypotheses. Under them `exists_realizesFiniteVector`
uses `adelicL2FiniteVectorRealization` and
`RealizesFiniteVector.smoothRational` gives a smooth rational center
eigenfunction.

`exists_constantTermDimensionBound_of_joint` fixes induction data and a
standard parabolic family. It gives one dimension bound for the split
translates of each proper constant term of every `RepresentsEigenrow`
representative of a vector in a joint finite block of a single irreducible
summand. The summand, level, frame and eigenvalue may all vary.

The proof combines `exists_constantTermDimensionBound_of_center` with
`isCenterEigenfunction_of_finite`. For the latter, the vector need only be
compact finite in the summand. Its smooth representative, invariant under
the canonical rational subgroup, agrees with the value of the linear map in
`adelicL2FiniteVectorRealization` by `eq_of_ae_eq_out` and injectivity of
evaluation. Restrict the unitary action to the closed irreducible summand.
`smoothDomain_center_scalar` gives scalar action on its smooth vectors.

The inclusion transports that action to the ambient smooth domain by
`smoothMap_envelopingAction`. This naturality identity follows by induction
in the enveloping algebra. For generators, tensor induction reduces it to
`SmoothIntertwiner.lieDerivative_map`, as in the transport argument of
`Langlands.Global.AdelicL2CuspidalJointAdmissibilityProof`. Finally the
covariance of the realization and `finitePlotSmoothSlice_actualEnvelopingAction`
transfer the same scalar to every infinite slice of the representative.
