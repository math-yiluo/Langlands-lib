# A quasi-compact open with geometrically connected nonempty fibres

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.ConnectedFibreNeighbourhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a finitely presented flat morphism have geometrically reduced fibres, and assume the fibre over y is geometrically connected. Suppose a finite locally free scheme over the base has a point in its fibre over y and maps into the source over the base. Given the two inputs `Statement055P` and `Statement055R` on selected-component constructibility and openness (Tags 055P and 055R, propositions taken as hypotheses), there is a quasi-compact open of the source containing the entire fibre over y whose nonempty fibres are geometrically connected: `AlgebraicGeometry.ConnectedComponentSection.exists_isCompact_opens_geometricallyConnected_fibers`, Tag 057I granted those inputs, restated by `statement057I` as `Statement057I`.

The finite locally free base change turns the given map into section data. The selected-component loci there and their comparisons on the double base change are used to produce the open on the original source. The theorem is conditional on the two named inputs; it makes no nonemptiness claim for the other fibres.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/ConnectedFibreNeighbourhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
