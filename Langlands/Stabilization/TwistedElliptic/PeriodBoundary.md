# The character boundary in torus coordinates

For a homomorphism \(r:X\to Y\) of abelian groups and a matrix endoscopic
datum \(D\), `TorusPeriods.boundary` and `TorusPeriods.exactness` give
\[
 0 \longrightarrow Y/r(X) \xrightarrow{\partial}
 \pi_0(C) \xrightarrow{\mathrm{projection}} \pi_0(U),
\]
exact at \(Y/r(X)\) and \(\pi_0(C)\). Here \(C\) is `centralQuotient D`,
\(U\) is `fixedG L`, and the last map is the one constructed in
[CentralDifference](CentralDifference.md). The result uses `GlobalData`,
`IsReductiveModel`, `HasDiagonalCartan` for the endoscopic dual group,
and a `TorusPeriods r D E` realization as described below.

The motivation is Kottwitz–Shelstad, *Foundations of twisted endoscopy*,
§6.4, (6.4.2) and the exponential sequence argument at (6.4.13),
pp. 88 and 99–100. The intended \(r\) is restriction from twisted
coinvariants to the rational characters of the stable centralizer. The
proof works directly with periods and central representatives. Constructing
the coordinate realization for a particular torus resolution and
identifying the image of the last arrow by adelic duality are separate
problems.

## Coordinate hypotheses

The model for \(E\) is the complex Lie algebra of the dual torus modulo
the periods of the moving torus, with the exponential mapping to the
full dual torus. The distinction between these periods and the full
period lattice retains torsion. Formally \(E\) is an additive abelian
group with a homomorphism to the matrix group, denoted by \(\exp\).
Write \(K=\ker\exp\). The three subgroups \(F,J,S\) of \(E\) represent
the Galois fixed part, the moving torus and the image of the Lie algebra
of \(U^\circ\), respectively. The following are hypotheses.

* \(S\subseteq F\) and \(\exp S=U^\circ\).
* The injective map \(i:Y\to E\) has image
  \(K\cap F\cap(J+S)\). The composite \(ir\) has image \(K\cap S\).
* A homomorphism \(\ell\) from the central lifts to \(E\) satisfies
  \(\exp\ell(z)=szs^{-1}z^{-1}\). Its kernel consists of the lifts in
  the endoscopic dual group \(H\), and its image consists of those
  \(e\in J\cap F\) with \(\exp e\) in the ambient dual centre.
* The images under \(\ell\) of the lifts in \(U^\circ\) form \(J\cap S\).

## Proof

For \(y\in Y\), write \(i(y)=m+t\) with \(m\in J,\ t\in S\).
Then \(m\in F\) and \(\exp m\in U^\circ\), so there is a lift \(z\)
with \(\ell(z)=m\). Send \(y\) to the component of \(z\).
By [CentralLift](CentralLift.md) that component is zero exactly when
\(z\) agrees modulo \(H\) with a lift in \(U^\circ\). In coordinates
this is equivalent to \(\ell(z)\in S\). Applying the test to differences
of lifts proves independence of the decomposition and additivity.
The map vanishes exactly when \(i(y)\in S\), hence exactly on \(r(X)\).
This gives `boundary_injective` after passing to the quotient.

The image lies in the kernel of the projection since \(\exp m\in U^\circ\).
Conversely, for any lift \(z\) representing a component in that kernel,
\(\exp\ell(z)\in U^\circ\), so \(\ell(z)=k+t\) with \(k\in K,\ t\in S\).
Now \(k\in F\cap(J+S)\) and hence \(k=i(y)\) for some \(y\).
The component of \(z\) is the boundary of the class of \(y\).
