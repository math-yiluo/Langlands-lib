# Rational orbits on the twisted diagonal

Write $\Gamma=G(F)$, $\tau=\theta_{\mathbb A}$ and
$\Gamma_d=\{p\in\Gamma:p^{-1}d\tau(p)=d\}$. Then `RationalCosets θ d`
is $\Gamma_d\backslash\Gamma$. For $d\in\Gamma$, `orbitIndex` sends the
coset of $p$ to $p^{-1}d\tau(p)$. The rationality of the image follows by
naturality of principal points. `orbitIndex_mk` uses the left invariance of
twisted conjugation under the centralizer. The converse follows by taking
the quotient of two representatives giving the same conjugate.

For a compact support bound $\Omega$, a rationally twisted-conjugation
stable selection $s$ and an `OrbitRepresentatives` list $(d_j)$, let

$$
U_d(x)=\omega(x)f_1(x^{-1}d\tau(x)),\qquad
P_d(x)=\sum_{p\in\Gamma_d\backslash\Gamma}U_d(px),
$$

with $f_1$ the central average of a continuous $f$ supported in $\Omega$.
These are `orbitSummand` and `orbitPeriod`. Assume $\omega$ is trivial on
$\Gamma$. Then `OrbitRepresentatives.classSum_eq` proves, for $x$ of norm one,
that `classSum` is $\sum_j P_{d_j}(x)$.

This identity is a reindexing of `rationalSum`. The disjoint union of the
coset spaces injects into $\Gamma$ because the representatives are pairwise
inequivalent. Every nonzero summand has a nonzero integrand at some central
translate, so the covering condition places its index in the image. The
finite support assertion of `centralAverageStatement` at the singleton
$\{x\}$ justifies grouping the sum by its finitely many orbits. Finally
$\omega(px)=\omega(x)$ gives the period at each orbit. No exchange with an
integral over $x$ is involved here.
