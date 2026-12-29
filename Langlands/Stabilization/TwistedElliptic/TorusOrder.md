# Localization orders for tori and cyclic actions

Over a number field in `Type`, `shaOrder_torus` proves the order
comparison for every torus. The pointed equivalence
`ShaOne.torusCharacters` identifies the adelically trivial classes
with complex characters of the localization kernel of the dual centre.

The proof uses the torus duality of Kottwitz (1984), (3.4.5.1), in
the form `Elliptic.torusShaDuality`. For the identity morphism of
the torus \(T\), take as target coordinates the algebraic fundamental
group of \(T\) at the chosen maximal torus. The equivariant map
`Endoscopy.LocalDuality.torusToFundamental` is bijective by
`Endoscopy.LocalDuality.torusFundamental`. Its inverse provides the
coordinate map, and `Singular.centreTransport` provides the corresponding
pullback of characters. The target equivalence from torus duality then
has the desired coordinates. Composing it with `ShaOne.hasseEquiv`
preserves the distinguished point by `ShaOne.toHasse_neutral`.

For a connected reductive group \(G\) with simply connected derived
group, `exists_cocenterCharacter` supplies a map
\[
   K(G)\longrightarrow \operatorname{Hom}(C(G),\mathbb C^\times)
\]
whose fibre over the trivial character is the trivial torsor. Here
\(K(G)\) is the torsor Hasse kernel and \(C(G)\) is `DualCentreSha hG`.
The proof applies `Elliptic.regularTorusQuotient` to the chosen
maximal torus. The resulting cocenter torus has cocharacters identified
with the fundamental group of \(G\), compatibly with the projection
from the maximal torus. Applying torus duality to that projection
parametrizes the cocenter Hasse kernel. The map from \(K(G)\) to the
cocenter Hasse kernel detects the trivial class, which proves the
stated fibre property.

If \(C(G)\) vanishes, every such character is trivial, so \(K(G)\)
also vanishes. `shaOrder_of_subsingleton_dualCentre` concludes by
`shaOrder_iff_hasseOrder`. In particular `shaOrder_of_cyclic` applies
when the Galois action on the fundamental group has cyclic image, using
`Coefficient.kerOneFacts` for the required vanishing.
