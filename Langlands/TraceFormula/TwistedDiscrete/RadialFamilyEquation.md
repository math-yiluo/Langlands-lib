# Recovering the radial equation in a subspace of functions

Let \(V\) be a complex subspace of functions on \(A\). For \(u:\mathbb R\to V\), `HasRadialFamily r n u` assumes that each scalar evaluation \(u(t)(g)\) is a finite exponential polynomial in \(t\), with common distinct rates \(r_j\) and common degree bound \(n\). The coefficient polynomials can initially be chosen separately at every \(g\).

`HasRadialFamily.exists_coefficients` produces coefficients \(b_{jk}\) in the span of the values of \(u\), zero for \(k>n\), such that in \(V\)
\[
 u(t)=\sum_j e^{-r_j t}\sum_{k=0}^n \frac{t^k}{k!}\,b_{jk}.
\]
The key is `finiteExponentialPolynomialSamples`. Its finite set of times and linear reconstruction map depend only on the exponents and degree bound. Expanding the reconstruction map on the coordinate vectors supplies scalar weights. The corresponding finite linear combinations of the functions \(u(t)\), multiplied by the factorials, give the required coefficients. Their pointwise evaluation and polynomial reconstruction prove the identity.

`radialExpansion_map` passes the finite sum through any linear map \(L:V\to (A\to\mathbb C)\). Suppose for each \(g\) and all sufficiently large \(t\),
\[
 (Lu(t))(g)=s\,u(t)(g)+\frac{d^2}{dt^2}u(t)(g).
\]
`HasRadialFamily.exists_recurrence` applies [RadialExpansionEquation](RadialExpansionEquation.md) at each point to the expansions obtained from \(L\) and from inclusion. This gives the identities of functions
\[
 Lb_{jk}=(s+r_j^2)b_{jk}-2r_j b_{j,k+1}+b_{j,k+2}.
\]
In particular the operator may be defined on the given subspace alone. The span conclusion lets the coefficients inherit linear conditions such as invariance at a fixed finite level.
