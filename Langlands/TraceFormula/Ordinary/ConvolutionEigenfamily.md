# Orthonormal families reproduced by one test

Work on the canonical quotient in `InductionData` \(D\). For a compact
adelic test \(t\), let \(T\) be its integrated right action on \(L^2\).
`IsReproducedFiniteVector D t B x` means that \(x\) is compact-finite,
belongs to an irreducible subrepresentation and satisfies \(cTx=x\)
for some complex \(c\) of norm at most \(B\). For a unit vector this gives
a nonzero eigenvalue with inverse of norm at most \(B\).

`finite_of_reproducedFiniteVectors` proves that every orthonormal family of
such vectors is finite. The summand and the scalar may vary with the vector.
The hypotheses include a generic cocharacter of a maximal split torus,
Iwasawa and positive torus compatibility for the chosen maximal compact,
positive size of the closed matrix realization and a norm-one Lie atlas
for the smooth dimension in \(D\).

The proof specializes `finite_of_strictOrbitFamily` to one test per vector.
For each vector use `exists_realizesFiniteVector` to choose an automorphic
representative. `RealizesFiniteVector.reproduce` converts the \(L^2\)
identity to a pointwise convolution identity by continuity and invariance
on the quotient. `RealizesFiniteVector.restrict` identifies the restriction
to the norm-one quotient almost everywhere.

The finite adelic left invariance of \(t\) supplies a common compact open
right level by the convolution identity. Canonical smoothing supplies a
common growth exponent. The center acts by scalars on the finite vectors
of each irreducible summand, so `exists_constantTermDimensionBound_of_center`
gives one dimension bound for all the proper constant terms. Applying
`strictOrbitBound_of_dimension` to the square-integrable representatives
gives the length, degree and decay conditions used in the finiteness theorem.
