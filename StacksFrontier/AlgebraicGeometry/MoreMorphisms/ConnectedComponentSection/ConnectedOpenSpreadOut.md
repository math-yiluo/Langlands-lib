# Spreading a geometrically connected fibre open after an étale refinement

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.ConnectedOpenSpreadOut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat morphism of finite presentation with geometrically reduced fibres, a geometrically connected open in one fibre can be realized as the distinguished fibre of a quasi-compact open with geometrically connected fibres after an affine elementary étale neighbourhood of the base point. The theorem `exists_elementaryEtaleNeighborhood_open_geometricallyConnected` proves this with `Statement0570` and `Statement057I` as inputs, and `statement055W_of_statement0570_statement057I` packages it as Tag 055W.

The construction chooses a closed Cohen–Macaulay point in the specified fibre, uses the regular quasi-finite slice input at that point, and applies the connected-component spread-out input. It also controls quasi-compactness of the pullbacks used to cut out the open. Neither imported statement is discharged in this formulation. The module docstring also announces a version with Tag 057I replaced by Tags 055P and 055R; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/ConnectedOpenSpreadOut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.statement055W_of_statement0570_statement055P_statement055R`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
