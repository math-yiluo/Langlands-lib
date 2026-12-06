# Base change of an absolute Segre embedding

Module `StacksFrontier.AlgebraicGeometry.SegreEmbedding.Reduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An absolute Segre morphism starts from the product over the terminal scheme of the integral models of projective n- and m-space and maps into the integral model of projective (nm+n+m)-space. `segreOver` base changes such a morphism along the map from an arbitrary scheme S to the terminal scheme. Its domain is the fibre product of the two relative projective spaces over S, and it is compatible with the structure maps to S through the first projection (`segreOver_comp_over`).

Closed immersions are stable under base change, so `segreOver` of a closed immersion is one (`isClosedImmersion_segreOver`). Consequently `exists_segreEmbedding_of_absolute` obtains the relative closed immersion over every S once the absolute closed immersion is supplied, as the hypothesis `AbsoluteSegre n m`. This is the reduction for Tag 01WD, not construction of the absolute embedding. The module docstring also announces an isomorphism of the fibre product of the two relative projective spaces with an iterated relative projective space; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreEmbedding/Reduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SegreEmbedding.isPullback_segreOver`, `Stacks.AlgebraicGeometry.SegreEmbedding.productIso`, `Stacks.AlgebraicGeometry.SegreEmbedding.productIso_hom_comp_over`, `Stacks.AlgebraicGeometry.SegreEmbedding.projectiveSpaceOver_over_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
