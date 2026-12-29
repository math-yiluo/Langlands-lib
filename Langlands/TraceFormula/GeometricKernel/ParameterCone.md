# Local finiteness of the affine flag regions

Fix a strongly regular point with a model, a truncation parameter \(p\)
and an outer argument \(x\) in the norm-one group. For each incident flag
\(q\) of type \(I\), write \(t_q\) for its rational Levi representative.
`parameterCone` is the region of the relative centralizer space \(E\)
given by
\[
   \lambda_{I,q}(v)_o + \operatorname{pr}_I(H(t_q x)-p)_o > 0
   \qquad (o\notin I).
\]
Here \(\lambda\) is `flagLinear` and \(o\) ranges over the simple root
orbits. The region is independent of the torus section used for
\(\lambda\). It is an intersection of finitely many open half-spaces,
hence open and convex, with the empty family giving all of \(E\).

`parameterCone_cutoff` compares its indicator with the dual truncation
cutoff evaluated using the quotient representative of \(q\) and the
translated argument \(\sigma(v)x\). The proof changes representatives by
rational parabolic invariance and uses the centralizer translation law.
Consequently, on compact \(K\subset E\) and \(X\) in the norm-one group,
only finitely many flags of a fixed type have regions meeting \(K\) at
any \(x\in X\). Indeed, apply `CutoffBoundsProof.finite_active` to the
compact product \(\sigma(K)X\) and pull back along the inclusion of
incident flags. This proves `finite_parameterCone` for every \(p\).

`parameterDensity_finite` writes the density as the signed sum of the
character on the section restricted by these indicators. One may use any
finite lists containing all contributing flags at the evaluation point.
This is a local consequence of rational cutoff finiteness and the affine
height formula. It makes no assertion of global finiteness of incident flags.
