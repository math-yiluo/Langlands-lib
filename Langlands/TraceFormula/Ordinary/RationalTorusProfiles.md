# Finite profiles for induction from a rational split torus

`SectionProfiles.finite_torus` concerns a realized action of an inducing
parabolic over \(\mathbb Q\), with split torus Levi \(M\) and trivial
twist. Write \(K\) for the maximal compact in the induction data and
\(K_\infty\) for its infinite factor. For any compact open finite level
\(J\) and finite-dimensional space of coefficients on \(K_\infty\), the
corresponding fixed profile in the induced Hilbert space is finite-dimensional.
There is no infinitesimal character restriction.

## Compact representatives

`leviCompactPoint` maps \((m,b)\) to \(j(m)b\) for the Levi embedding
\(j\), a norm-one point \(m\) and \(b\in K\). Given a compact subset
\(S\subset M(\mathbb A)^1\), `finite_cover` covers the image of
\(S\times K\) by finitely many translates \(r_i K_\infty J\).
Indeed, near a pair \((m,b)\) one may require both that the Levi infinite
component be unchanged and that the finite component of \(j(m)b\) stay
in its right \(J\)-orbit. These are open conditions by
`isOpen_infiniteKernel` and openness of \(J\). The remaining change at
infinity is in \(K_\infty\) by the factorization of a maximal compact.
Compactness gives a finite subcover.

## Separation in the induced space

Take \(S\) from `hasCompactNormOneRationalCover_of_isSplitTorus`.
If a realized section vanishes on the finitely many translates, it
vanishes at \(j(m)b\) for \(m\in S\) and \(b\in K\). Left invariance
under \(M(\mathbb Q)\) extends the vanishing to all norm-one points.
The canonical positive-centre decomposition and split-component
equivariance extend it to all Levi points, with the prescribed half
modulus in the equivariance formula.

These are precisely the values used in `inducedRestriction`. The
representing \(L^2\) class is therefore zero. This proves separation
on the section model, so `SectionProfiles.finite_induced` applies.
