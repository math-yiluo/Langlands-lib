# Changing representatives of an endoscopic pair

The reindexing in Labesse, *Stable twisted trace formula* (2004), §IV.3 and Theorem V.4.2, uses equivalence of endoscopic pairs while retaining the character condition $[\kappa^*]=\omega$ and the coefficient $\lambda(E)$. This module isolates the naturality used in that change of representatives.

## Two naturality assertions

`EndoscopicChangeStatement` asks that an isomorphism over the ground field on the endoscopic groups send geometric elements of the stable centralizer to elements of the stable centralizer of the image. The groups here are the underlying quasi-split groups. The assertion only involves geometric points and applies before choosing a central form.

The second assertion concerns the inner form $D$. The map `edge` takes the ambient abelianization class to the adelic class group of the three-term pre-endoscopic complex by `ambientToClasses` followed by `toPre`. `CommonEdge` says that for any target presentation of the abelianization of $g\in G(\mathbb A_F)$ one can choose a source presentation of the same $g$ whose edge transports to the target edge. The transport is the one specified by `PreIndex.Transports`, including the Galois corrections. This is the compatibility of the ambient restriction with change of marked torus needed in IV.3.1 and V.4.2.

## Consequences proved in Lean

* Under these assertions `Stable.map` maps a stable conjugator by the group isomorphism. Its discrepancy maps to the new discrepancy by Galois equivariance. `Carries.matches` evaluates the two descended characters at the two edges. Applying it to the inverse transport as well proves `Carries.matches_iff` under `EndoscopicTransportStatement`.
* `Compatible.symm` and `Compatible.trans` compute the conjugators for an inverse isomorphism and a composite. They require no geometric existence statement.
* Under `EndoscopicTransportStatement`, conjugation by the comparison of marked tori gives `Carries.autEquiv` on the two automorphism groups. Using `EndoscopicWeylStatement` and `EndoscopicEquivalenceStatement`, `Carries.push_inner` represents an inner Weyl element by a normalizer element, maps it through the compatible isomorphism and conjugates back to the target marking. The same calculation for the inverse shows equality of the transported inner subgroups. `Carries.outerIndex_eq` follows by invariance of subgroup index under a group isomorphism.
