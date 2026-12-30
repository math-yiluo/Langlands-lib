# From geometric translations to transfer on classes

`specialFactorGeometryReduction` deduces `SpecialFactorTransferStatement` from `SpecialFactorGeometryStatement`. Take the representatives, factorizations and comparison data given by the geometry. Descent gives the transporter condition for each chosen representative at its endpoint. The transporter class theorem supplies solutions of both defect equations for each of the chosen factorizations.

To verify `ToralExtension.Matches`, use `toral_classes` for the residual torus relation. For each of the two defect coordinates use the corresponding commutator witness, `stable_classes` or `ambient_classes`, and the description of the induced transport on geometric adelic representatives. The last coordinate is the given quotient comparison.
