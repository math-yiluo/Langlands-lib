# Removing the Weyl discrepancy of a torus transporter

`FixedWeylCorrectionStatement` assumes `FixedWeylStatement` in the same
universe. Let \(L\) be a quasi-split chart over a number field and \(S\)
an endoscopic torus satisfying `Geometric`. Write \(A\) for its image
`S.incl.range` on geometric points and \(\theta\) for the twist.

Suppose \(y\) is a geometric point of the ambient group such that every
\(n_\sigma=y^{-1}\sigma(y)\) normalizes \(A\) and satisfies
\(n_\sigma^{-1}\theta(n_\sigma)\in A\).
Then there is a single geometric point \(x\) fixed by \(\theta\) such that
\(n_\sigma\sigma(x)^{-1}x\in A\) for all \(\sigma\).
Thus the discrepancies of \(yx^{-1}\) belong to \(xAx^{-1}\).
Since \(x\) is twist-fixed, replacing \(y\) by \(yx^{-1}\) also conjugates
the twisted transform of any point by \(x\).

This internal implication combines the normalizer conclusion of
`PreservedPairTransportStatement` with the realization in
`FixedWeylStatement`. One can descend the conjugate by \(y\) of the
realizing subgroup's maximal torus and use `GeometricTorusTransferStatement`
in the quasi-split subgroup. Only the torus discrepancy is asserted here.
The innerness condition for identifying special points is separate.
