# Probes for realizations of the discrete and companion traces

`familyHecke` proves `FamilyHeckeStatement`. The proof first checks
invariance under change of irreducible realizations. Equality of integrated
traces on each member gives equality of the characters on families and of
the weighted terms. This transfers both the presentation and the bound
on character support. It also permits the very same probes and triangular
coefficients to be used, since only the outside vanishing and the matrix
entries have to be rewritten. Interpolation and vanishing on the spectral
side do not depend on the realizations.

For an expansion with the chosen cofinal rows, apply
`HeckeSupplementaryStatement` at the trivial choice of relative characters.
It supplies the standard models and covers each index. For any other
choice the supplementary field of the localization is unchanged, since
the basis, trivial classes and tests are unchanged. Apply
`SupplementaryProductsStatement` to obtain the probes and, by surjectivity,
the presentation and standard models, the two vanishing conclusions.
Interpolation follows by prescribing the indicator of a single label
in the corresponding finite standard model.

On the ordinary side the counted resolutions and their bounds give
trace class and uniform support. `FamilyTracesStatement` supplies the
presentation and boundedness. Apply the product argument, then change
realizations by equality with the discrete character of each summand.

On the enlarged side, lifting gives surjectivity at the companion
coordinate. `FamilyCompanionStatement` supplies a bounded presentation
for some models of the negative eigenspace. Transport it to the models
with cofinal rows using equality with the traces of the double compressions.
Apply the same product argument there. Finally change the models of both
kinds of summands at once, using the discrete character for the original
indices and the compressed trace for the added indices.
