# Counting eigenrows in a subspace with trace-class convolutions

Let $H=G(\mathbb A_F)$ and let $E$ be the canonical quotient $L^2$ space, with ordinary right translation $\pi_0$. For a complex submodule $S$ of $E$, `HasTraceClassTests` requires closedness and a trace-class operator on $S$ for each smooth compactly supported adelic test $f$. On $y\in S$ the operator must give the actual ambient integral $\int_H f(g)\pi_0(g)y\,dg$.

`EigenrowBoundOn` restricts `EigenrowBound` to finite orthonormal families in $S$. It counts vectors in the level-fixed discrete smooth eigenblocks with absolute eigenvalue at most $R$, with a common bound $CR^b$ for all $R\ge1$. Finite index types are in the lowest universe.

`AgreesOnNormOne.exists_eigenrowBoundOn` proves the existence of such constants with $C\ge0$ from `HasTraceClassTests`. The action defining the eigenblocks may be any norm-preserving representation agreeing with $\pi_0$ on the norm-one subgroup. The tangent directions are the norm-one projections of a spanning family $X$ at infinity. The finite level $U$ is compact open.

The proof uses `HasSmoothFrameTests.polynomialBound` on the Hilbert space $S$. The predicate $P$ requires invariance under $U$ for the ordinary action. This holds for each counted vector since the embedded level lies in the norm-one group. Given a smooth compact test at infinity, `liftArchimedeanKernel_isTestFunction` and `integral_liftArchimedeanKernel` transfer its integral to the adelic action at level $U$. Pairing with the vector gives the required diagonal for the ordinary matrix coefficient.

For $n$ directions, choose $0<\varepsilon\le1/(2(n+1))$ using `exists_smoothFrameTests`. The short products of radius $\varepsilon/R$ at infinity, embedded with trivial finite component, lie in a frame ball of total time $n\varepsilon/R$. The displacement estimate `AgreesOnNormOne.frameBall_le` therefore bounds movement by $\sqrt R\, n\varepsilon/R\le1/2$. Cauchy–Schwarz gives the required real-part lower bound for unit vectors.

This is a derived criterion for the discrete spectral counting estimates motivated by Müller–Wakatsuki, Theorem 11.1 and (11.2). Its hypotheses concern the actual action on $S$ and allow a noncompact quotient.
