# Controlling the Euler factors by spherical Hecke functions

For the partial products used in Arthur, *A stable trace formula I.
General expansions*, §3, (3.7)–(3.10), one needs a half-plane of
convergence as well as continuation. This module derives the convergence
input from bounds on inverse Satake transforms. Its argument uses the
double-coset convention of `Satake.SphericalBounds`.

`Satake.HeckeExpansion K ev f b` expresses a function of a class \(c\)
as a finite sum \(\sum_j a_j\,\mathrm{ev}(c,g_j)\). If \(T_j\) is a
transversal for the double coset of \(g_j\), the required bound is
\(\sum_j |a_j|\,|T_j|\le b\). This is an upper bound for the absolute
mass with level volume one, even if double cosets repeat. For any class
satisfying the spherical bounds, the triangle inequality gives
\(|f(c)|\le b\). The representation of \(f\) works simultaneously for
all classes.

`Weight.CoefficientGrowth D V n k` asks at each good \(v\notin V\) for
weight space dimension at most \(n\) and such expansions of mass at most
\(q_v^k\) for the coefficients of the Euler polynomial in degrees one
through the dimension. Here \(q_v\) is the residue field cardinality.
The condition persists on enlarging \(V\).

`norm_eigenvalue_of_coeff` applies Cauchy's bound to the monic
characteristic polynomial. The Euler polynomial is its reverse. In
dimension \(d\), the Euler coefficient in degree \(d-i\) controls the
characteristic coefficient in degree \(i<d\), even if zero is an
eigenvalue. Thus `Weight.CoefficientGrowth.spectrum` bounds all the
eigenvalue norms by \(q_v^k+1\le q_v^{k+1}\) since \(q_v\ge2\).
Padding the factorization with zeros gives `BoundedSpectrum` of common
length \(n\). Its convergence theorem applies for \(\Re s>k+2\).

`Spherical.finiteOrder` uses these bounds separately for each weight.
It assumes `HasContinuation` for the corresponding partial products
and uses `HasContinuation.partialL` to obtain the meromorphic functions
of finite order. The inverse transforms and the continuations are
hypotheses of that result.
