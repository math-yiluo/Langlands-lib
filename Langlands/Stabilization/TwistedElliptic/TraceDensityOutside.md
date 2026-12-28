# Comparing compact neighborhoods outside a finite set

For adelic subgroups \(S\) and \(T\), write \(S^s\) and \(T^s\) for the
subgroups trivial at a finite set \(s\). `TraceDensity.OutsideEquiv` is a
topological group isomorphism between them which preserves and reflects
triviality of each local component. This abstracts the support property
needed to compare the outside factors of the boxes in `SpecialTransport`.

The kernel condition restricts the isomorphism to \(S^t\to T^t\) whenever
\(s\subseteq t\). It also restricts to the subgroups supported at a single
place off \(s\). `restrict_trans` and `restrict_single` show that further
restriction agrees with the direct construction. These facts follow by
restricting both the forward and inverse homomorphisms using the same
membership equivalence.

For closed subgroups of adelic points of affine groups, fix arbitrary
compact identity neighborhoods \(C,D\) in the two ambient groups.
`OutsideEquiv.eventually_image` says that for all sufficiently large finite
\(t\supseteq s\), the restricted isomorphism maps \(C\cap S^t\) **onto**
\(D\cap T^t\). Indeed, remove the inverse image of the interior of \(D\)
from \(C\cap S^s\). The remainder is compact and excludes the identity.
Since local projections separate points, the open sets where one
component is nonidentity cover it. A finite subcover gives a finite set of
places whose simultaneous kernels avoid the remainder. Apply the same
argument to the inverse and impose both finite sets of conditions. This
also works simultaneously for finitely many comparisons by taking a
common enlargement of all the finite sets.
