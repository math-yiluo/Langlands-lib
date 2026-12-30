# Lifting a product by a smooth central cutoff

`CentralDatum.exists_project_of_product` gives a sufficient condition for the
image requirement in `CentralDatum.Level.mem_space` from `ProjectedTests`.
Let \(X=G(\mathbb A)\), let \(H\) be the norm-one subgroup and let
\(Z\) be the closed central subgroup of a central datum `A`. Write
\(N=Z\cap H\). Assume the height domain \(ZH\) is closed, `A.dz` is Haar
on \(N\), and the group scheme is smooth of the given relative dimension.

Suppose \(\varphi\) is a continuous test on \(ZH\), compactly supported
modulo \(Z\), transforming by the inverse of `A.ζ`. Suppose further that
on this domain it equals
\[
 F(x)=f(x_\infty)g(x_f),
\]
where \(f\) is plot-smooth and \(g\) is locally constant. For all \(y\), the
functions \(k\mapsto f(k^{-1}y)\) and \(k\mapsto f(yk)\) on `A.D.K` must
belong to a single finite-dimensional coefficient space. The conclusion is
that \(\varphi\) is the projection of a test in `A.D.normOne`.

## Compact representatives

The surjective homomorphism \(Z\times H\to ZH\) given by multiplication
is open by the open mapping theorem, using the factorization and continuity
in `Spectral.isQuotientMap_centralProduct`. Cover a compact set of support
representatives for \(\varphi\) by the images of interiors of compact
neighborhoods. A finite subcover gives a compact set upstairs. Project it
onto \(H\) and take its image in \(X\), denoted by \(C\). If \(x\in H\)
and \(\varphi(x)\ne 0\), then \(x=z z' h\) for \(z,z'\in Z\) and
\(h\in C\cap H\). Hence \((zz')^{-1}\in N\) sends \(x\) into \(C\).

## A cutoff and its integral

Choose a nonnegative smooth function supported in a compact set and
positive on the inverse of the archimedean projection of \(C\). Average
its right translates over `A.D.K`, compose with inversion and average on
the right again. The resulting function \(a\) is bi-invariant and positive
on the archimedean projection of \(C\). At each averaging step, positivity
at the identity of the compact group gives a positive integral. Compact
integration preserves smoothness by `contMDiff_weightedIntegral` in
`Langlands.Analysis.CompactManifoldVectorIntegral`.

Let \(b\) be the indicator of the product of the finite projection of
\(C\) with the compact open subgroup `A.D.Kf`. This product is compact
and open. Put
\[
 w(x)=a(x_\infty)b(x_f),\qquad m(x)=\int_N w(zx)\,d\mathrm z.
\]
Here \(d\mathrm z\) is exactly `A.dz`. Right invariance of this measure
gives \(m(zx)=m(x)\) for \(z\in N\). The function \(m\) is continuous and
smooth in its archimedean variable. Indeed, over a compact neighborhood
\(D\) of the argument, the integral reduces to the compact preimage in
\(N\) of \(\operatorname{tsupp}(w)D^{-1}\). This gives continuity by
parametric integration. For fixed finite coordinate, the finite factor
is a continuous weight on this compact space. Applying
`contMDiff_weightedIntegral` to \((y,t)\mapsto a(ty)\) proves smoothness
of the complexified integral on the corresponding neighborhood.

Since \(w\) is positive on \(C\), Haar positivity gives \(m>0\) there.
The compact set \(m(C)\) is disjoint from zero. Smooth separation gives a
function \(p\) with values in \([0,1]\), zero on \(m(C)\) and one at zero.
Thus \(r(t)=t+p(t)\) is positive for all \(t\ge 0\) and agrees with \(t\)
on \(m(C)\). This also handles an empty set of representatives.

## The Hecke test and its projection

Use the ambient function
\[
 \psi(x)=F(x)w(x)r(m(x))^{-1}.
\]
It is continuous, smooth at infinity and compactly supported. Centrality
of \(N\) carries left translation invariance of \(w\) over to \(m\), and
right invariance passes directly through the integral. Thus both families
of archimedean coefficients of \(\psi\) remain in the given coefficient
space. At finite places intersect `A.D.Kf` with the two-sided stabilizers
of \(b\) and \(gb\), viewing both as complex valued. These stabilizers are
open by `AdelicGroupPoints.isOpen_biStabilizer`, since the functions are
locally constant with compact support. This supplies the common level for
both translations of \(\psi\).

Restrict \(\psi\) by `A.D.toNormOne`. For \(x\in H\),
`CentralFibre.project_normOne` and inverse equivariance give
\[
 \int_N \psi(zx)\,\zeta(z)\,d\mathrm z
   =m(x)\varphi(x)r(m(x))^{-1}.
\]
The character here is `A.ζ` restricted by `CentralFibre.inclusion`. When
\(\varphi(x)=0\) the equality with the desired value is immediate.
Otherwise a translate by \(N\) lies in \(C\), so \(m(x)\in m(C)\) and the
normalizing factor cancels. Finally `CentralFibre.project_mul` transports
the equality to every point of \(ZH\) by the same inverse character.
