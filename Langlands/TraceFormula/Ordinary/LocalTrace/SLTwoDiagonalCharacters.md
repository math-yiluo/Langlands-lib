# Unitary twists of the diagonal Levi in SL₂

`diagonalEquiv` identifies \(F^\times\) with the subgroup `SLTwo.diagonal F`
by \(a\mapsto\operatorname{diag}(a,a^{-1})\). The two diagonal entries
are mutual inverses by the determinant equation. They therefore define
the inverse map into field units. The proof checks multiplication and
continuity in the matrix entries.

For an ultrametric field and a `Uniformizer` \(p\) as in
`SLTwoDiagonalLattice`, let \(U\) be the subgroup of norm one. Write
\(\ell=-\log\|p\|\). The topological group isomorphism
`Uniformizer.diagonalSplit` sends \((n,u)\in\mathbb Z\times U\) to
\[
 m(n,u)=\operatorname{diag}(p^nu,(p^nu)^{-1}).
\]
`point` abbreviates this matrix and `embedUnits` includes \(U\) at
\(n=0\). `height_point` gives \(H_0(m(n,u))=-n\ell\) by the order
formula for the first entry.

For a subgroup \(Z\subseteq U\) and a homomorphism \(\zeta:Z\to S^1\),
`Uniformizer.characters` is a bijection from the product of
`CompactTorus.Param Z ζ` and one circle (`Unit → Circle`) to the
continuous unitary characters of the diagonal subgroup whose restriction
along \(m(0,-)\) is \(\zeta\). Its forward formula is
\[
 (\tau,z)\longmapsto\big[m(n,u)\longmapsto\tau(u)z^{-n}\big].
\]
The inverse takes the restriction to \(U\) and the inverse value at
\(m(1,1)\). Indeed \(m(n,u)=m(0,u)m(1,1)^n\). `twist_fourier` checks
that the complex lattice factor is the conjugate of `torusCharacter`.
No topology or measure on the set of parameters is required for the
bijection.

This is a derived parametrization for the split torus in the diagonal
spectral pairing of Arthur, *A stable trace formula III*, §6, (6.4).
The twist variable is dual to the integer order. The result concerns
characters of the Levi itself and does not identify a weighted character
of the ambient group.
