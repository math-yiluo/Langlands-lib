# Relative Hasse characters for connected reductive groups

Fix a morphism \(i:I\to G\) of connected reductive groups over a number
field. Write \(A_H\) for `Singular.DualCentreSha` of \(H\) and \(u:A_G\to A_I\)
for `Singular.dualCentreShaMap` of \(i\). The relative Hasse kernel \(R\)
is the fibre above the trivial class of the induced map on Hasse kernels.
In `HasseCharacters`, `relative_duality` gives a pointed bijection
\[
 R \simeq \operatorname{Hom}(A_I/u(A_G),\mathbb C^\times).
\]
Lean uses `AddChar` with complex values. `relative_order` proves finiteness
of \(R\) and the equality \(|R|=|A_I/u(A_G)|\). `relative_sha_order`
transports both conclusions to `ShaOne.Relative` via `ShaOne.relativeHasseEquiv`.

First, `exists_adjoint` chooses compatible pointed pairings for the given
\(i\). Take \(z\)-extensions of source and target. By
`zExtensionMorphismDomination`, refining the source gives projections
\(p:W\to I,\ q:T\to G\) and \(j:W\to T\) satisfying \(qj=ip\).
The derived subgroup of \(T\) is simply connected, so
`adjoint_of_simplyConnectedDerived` supplies pairings for \(j\).
Descend the two pairings along \(p,q\). Composition gives the adjunction
identity for \(qj\), and surjectivity of \(p\) on Hasse kernels lets us
cancel it from the identity for \(ip\). These choices depend on the diagram.

The restriction argument extends the one in
`Geometric.Descent.Parameter.HasseData.relative`. By adjunction and
injectivity of the target pairing, a source class belongs to \(R\)
exactly when its character is trivial on the range of \(u\).
`Adjoint.relative` therefore restricts the source bijection and applies
`Elliptic.charactersTrivialOnRange`. Evaluation on quotient representatives
recovers the source pairing and sends the trivial class to the trivial
character. The order calculation uses `finite_dualCentreSha` for \(I\)
and the cardinality of the character group of a finite abelian group.
