# The inner comparison on algebras of geometric coefficients

Let $S$ be an $\overline F$-algebra with a map $\psi$ from the geometric
adeles. `Enlargement.Inner.transportAt` is the group isomorphism on
$S$-points given by the geometric inner isomorphism followed by conjugation
by $\psi(x)$. This extends the formula defining `localStabilizer`.

Suppose $u:S\to T$ is an $F$-algebra map with
$u\psi=\varphi\sigma$ for a second evaluation $\varphi$, where $\sigma$
acts on the geometric coefficients. Write $c_\psi$ for the comparison and
$d_\sigma=xj(u_\sigma)\sigma(x)^{-1}$ for the discrepancy. Then
`transportAt_map` gives
\[
 c_\varphi(u(g))=\varphi(d_\sigma)\,u(c_\psi(g))\,\varphi(d_\sigma)^{-1}.
\]

Indeed $u$ becomes linear over the algebraic closure on twisting the
coefficient structure of $T$ by $\sigma$. On this test algebra the
isomorphism acts as its descent conjugate on the original test algebra.
This follows by `galoisTestPoint_comp_of_descentPoint` and the base change
comparison. `galoisConj_inner` expresses that conjugate by the inner
automorphism associated with $j(u_\sigma)^{-1}$. Naturality of the constant
point and of transport now gives the displayed formula.

For an admissible representative, `enlargementCentre` gives commutation
of the central cochain with the stable subgroup on every test scheme.
The remaining factor of the discrepancy is a stable group point. Thus
$\varphi(d_\sigma)$ normalizes the stable subgroup on $T$-points, so that
membership of the left hand side is equivalent to membership of
$u(c_\psi(g))$. This is `transportAt_map_mem_iff`.
