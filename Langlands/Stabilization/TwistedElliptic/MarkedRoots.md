# Root pairs under a marked matrix equivalence

The comparison of Kottwitz–Shelstad equivalence (§2.1, pp. 17–18 and
§7.1, pp. 105–106) with Labesse’s geometric equivalence (Definition
IV.3.1, pp. 517–518) requires identifying the endoscopic root data.
This module proves that part of the comparison for `MatrixPairing.SectionMatch`
from `MarkedEquivalence`. Both matrix data use the same ambient cocycle.

For an elliptic endoscopy $A$, `A.IsMarkedCoroot` is the second projection
of the set of endoscopic root pairs on the geometric quotient torus
`A.Mark`. The proof of `MatrixPairing.coroot_iff` identifies this projection
with the matrix roots in the marked dual embedding. The torus is maximal
after base change. The root datum in the dual model and the pairs of the
realization of the endoscopic group agree by `WeylComparison.mem_pairs_iff`.
Conjugating the dual root subgroups now transports coroots along the marked
isomorphism $e$ by $\nu\mapsto e\circ\nu$
(`ν ≫ e.hom`). This is `coroot_transport`.

The following recognition argument is internal to the comparison.
Suppose $\nu$ occurs with $\psi$, that $\langle\chi,\nu\rangle=2$, and
that the reflection proposed by $(\chi,\nu)$ acts on points as an element
of the endoscopic Weyl group. Such an action preserves root pairs, and
its point values determine the underlying torus map. Applying the proposed
reflection and the reflection of $(\psi,\nu)$ to $(\psi,\nu)$ gives
$$
(\psi-2\chi,-\nu),\qquad (\psi-2\psi,-\nu).
$$
A coroot has a unique root by injectivity of the coroot map of the root
datum. The perfect pairing makes the character lattice torsion free, so
$\chi=\psi$. This proves `EllipticEndoscopy.pair_of_reflection`.

For `weyl_transport`, conjugate a matrix in the connected dual group
realizing the Weyl element by the matrix aligning the two marked tori.
Functoriality of dual pullback gives the transported torus action.
Conjugating the reflection $1-\nu\circ\chi$ gives the reflection of
`(e.inv ≫ χ, ν ≫ e.hom)`, whose pairing is still two. Recognition thus
transports each pair. Applying the same argument to the inverse matrix
and inverse marking proves `MatrixPairing.matchesRoots`, namely
`A.I.MatchesRoots A'.I (markPoints e)`. This result concerns the root
condition alone. The ambient conjugation, Galois discrepancy and
character conditions in the full comparison are separate.
