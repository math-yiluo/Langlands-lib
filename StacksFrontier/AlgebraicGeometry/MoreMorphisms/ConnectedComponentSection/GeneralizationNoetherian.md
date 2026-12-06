# Generalization of a sectioned component on a locally Noetherian source

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.GeneralizationNoetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sectioned flat morphism of finite presentation whose source is locally Noetherian, `mem_locus_of_specializes_of_isLocallyNoetherian` proves that a generalization x′ of x in the sectioned locus is still in the locus, provided the fibre through x is geometrically reduced. Realize the specialization as the image of the generic-to-closed specialization on a discrete valuation ring spectrum mapping to the source. Base change the sectioned morphism to this spectrum. The closed fibre is reduced by geometric reducedness, so the discrete valuation ring result applies, and compatibility of the locus with base change transfers the conclusion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/GeneralizationNoetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
