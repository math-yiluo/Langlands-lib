# Vanishing of a product of sections at a point

Module `StacksFrontier.AlgebraicGeometry.AmpleCharacterization.ClauseSixConverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A,G` be module sheaves on a scheme, and let `t,b` be sections of them on the same neighbourhood of a point `x`. The germ of the sectionwise tensor product depends on the right factor only through its germ (`germ_tensorSection_congr`): replace two representatives with equal restrictions to a smaller neighbourhood.

If the germ of `b` belongs to `𝔪_x G_x`, the germ of the product belongs to `𝔪_x (A ⊗ G)_x` (`germ_tensorSection_mem_maximalSmul`). For a generator of `𝔪_x G_x`, represent the scalar and stalk element locally, shrink to a common neighbourhood, and move the scalar out of the sectionwise product. Additivity gives the result for sums. This proof does not require an identification of the tensor sheaf's stalk with a tensor product of stalks. The converses of the clauses of Tag 01Q3 and the nine-clause equivalence announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleCharacterization/ClauseSixConverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 2 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The 8 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
