# The expansion at the selected place

`CriticalPlaceStatement` assembles the local inputs for Arthur, *The endoscopic classification of representations*, Assumption 5.4.1(c), p. 285, and the proof of Lemma 5.4.3, pp. 290–292, (5.4.7)–(5.4.10). The corresponding unitary argument is in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Assumption 6.4.1(c), p. 178, and pp. 183–184, (6.4.17)–(6.4.18). The argument concerns the component sum that occurs also in the doubled case.

## Hypotheses

Start with `ComponentForms` for the parameter and symmetric adelic Hecke space, satisfying `Identities`. The auxiliary finite place $p$ in that construction is separate from the place $q$ selected by condition (c). The two texts select an archimedean place. The calculation works at any distinct place admitting products of slices and the local hypotheses below.

* `CriticalPlace` provides the two `TwoPlaceForms` per component, the local Haar and `LiftedPacket` data, and localization to the local component group. `Realizes` identifies the two pairs of factors at $p$ with their contractions. At $q$ it identifies the operator test value with the sum of normalized intertwining traces, and the endoscopic value with the labeled constituent characters. `Spectrum` and `RelativeLabels` are the local decomposition and relative character hypotheses of `LiftedPacketStatement`. These are inputs at the selected place, as in Arthur pp. 291–292 and 305. No triviality of the sign relating the two labelings is required.
* The determinant description of the centralizer, finite fixed centre and `Rotations` give the global component calculation. In its coordinates the real space of the doubled planes has one axis per doubled block. `WeylRegular` says that the sign action fixes only zero. Inversion on a rotation coordinate acts by negation on that axis. `KernelCondition` is condition (c) in these coordinates, pulled back to representatives in the centralizer. It excludes such a regular action on the kernel of the composite of localization and projection to the local R-group.

## Output

For the sign characters obtained from the local labels, `CriticalPlace.expansion` has the four properties `Factorizes`, `Expands`, `TrivialOnlyAtOne` and `Regular` on the elliptic set of the actual component terms. Its local and complementary test spaces are `localTests` and `awayTests`, with `prodAt` as product. `CriticalPlace.atMember` gives the `FamilySystem.AtPlace` identification whenever those terms come from a member of a compatible family. It uses the identity maps on all three test spaces and the same Haar data and basis representatives.

The result is conditional on the displayed realizations of the factors and local packet. It does not assert existence of the selected place, prove the local classification, or give the spectral identity or supplementary vanishing theorem.
