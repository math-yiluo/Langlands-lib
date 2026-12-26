# Lifts of the components of the central quotient

Write \(Z\) for the ambient dual centre, \(U=Z^\Gamma\) for `fixedG L`,
\(H\) for the endoscopic dual group and \(C\) for `centralQuotient D`.
The group of central lifts is \(Z\cap\operatorname{Aut}(D)\).
`CentralDifference.liftClass` is the surjection from this group to
\(\pi_0(C)\), written additively. The two successive tests on a lift
\(z\) have different meanings.

* `mem_ker_projection_iff` tests whether its class maps to zero in
  \(\pi_0(U)\). The condition is \(szs^{-1}z^{-1}\in U^\circ\).
* `liftClass_eq_zero_iff` tests whether the class itself vanishes in
  \(\pi_0(C)\). The condition is \(zn^{-1}\in H\) for some
  \(n\in U^\circ\). This result uses a `GlobalData` realization,
  `IsReductiveModel` for the ambient group and `HasDiagonalCartan`
  for \(H\).

These are representative calculations for the map in the discussion
after Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §6.4,
(6.4.13), pp. 99–100. They use the matrix model of the central quotient
and the automorphism group of §2.1.

## Proof

The first test follows by evaluating the map in
[CentralDifference](CentralDifference.md). For the second, the continuous
map \(C\to\operatorname{Aut}(D)/H\) induced by `centralMap` sends the
identity component into the identity component. By
`Coefficient.automorphismIndices` the representative therefore lies in
\(H U^\circ\). Normality of \(H\) inside the automorphism group gives
the two factors. Conversely `fixed_le_lifts` puts \(U\) in the group
of central lifts by the commutator criterion of the same theorem.
Its continuous map to \(C\) carries \(U^\circ\) into \(C^\circ\).
Multiplication by an element of \(H\) between two central lifts does
not change their class in \(C\).
