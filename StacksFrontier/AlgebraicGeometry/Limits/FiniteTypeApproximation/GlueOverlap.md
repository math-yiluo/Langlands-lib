# The overlap in a gluing of two schemes

Module `StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeApproximation.GlueOverlap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For open immersions f : W ↪ X and g : W ↪ Y let i_X and i_Y be the two legs of the gluing. `AlgebraicGeometry.Scheme.preimage_opensRange_gluePairInl` gives i_Y⁻¹(im i_X) = im g; `preimage_opensRange_gluePairInr` gives i_X⁻¹(im i_Y) = im f. In the locally directed colimit two points in distinct outer schemes can have the same image only via a common point mapping to both; the common object must be W. Conversely the two images of each point of W agree by the gluing relation. The extensionality lemma for opens announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/GlueOverlap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.opens_ext_of_opensRange_sup`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
