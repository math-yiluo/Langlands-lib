# Trace class from essential bounds after projection

Let $R$ denote the canonical right action on $L^2(A_G G(F)\backslash G(\mathbb A))$.
For a closed subspace $S$, write $J$ for its inclusion and $P=J^*$ for
orthogonal projection onto $S$. The condition `HasBoundedProjectedTests`
requires $JP R(f)v$ to be essentially bounded for every smooth compactly
supported adelic test $f$ and every $L^2$ vector $v$. The bound may depend
on both arguments.

This criterion adapts the factorization argument of `HilbertSchmidtCount` to
subspaces without translation invariance. Finite volume and
`isHilbertSchmidt_of_ae_bounded` give Hilbert–Schmidt operators $JP R(f)$,
hence also $P R(f)$. Conjugate inversion preserves the test space. The
adjoint identity for the integrated action with inversion-invariant Haar
measure then shows that $R(f)J$ is Hilbert–Schmidt as well.

`HasBoundedProjectedTests.traceClassCompressions` applies adelic
Dixmier–Malliavin to express a test as a finite sum of convolutions. For
each summand the compressed action factors as
$$
 P R(a*b) J = (P R(a))(R(b) J).
$$
Each product is trace class by the Hilbert–Schmidt product theorem, and
additivity of the integrated action gives the result for the original test.
This supplies `HasTraceClassCompressions` for use in the dimension estimate
of `CompressedFrameCount`.
