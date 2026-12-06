# Coherence under kernels, cokernels and extensions

Module `StacksFrontier.AlgebraicGeometry.ProperMapping.CoherenceClosure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For modules over a sheaf of rings on a space, `isCoherent_iff` identifies two coherence predicates, `_root_.SheafOfModules.IsCoherent` and `Stacks.SheafOfModules.IsCoherent`, both meaning finite type together with finite-type kernels of maps from finite free modules after restriction to every open. The comparison simply transfers these two fields, by `stacksIsCoherent` and `isCoherent_of_stacks`.

The closure results (Stacks, Tag 01BY) are stated for `_root_.SheafOfModules.IsCoherent`. `isCoherent_kernel`, `isCoherent_image`, and `isCoherent_cokernel` apply to morphisms between coherent modules. `isCoherent_X₂_of_shortExact` gives coherence of the middle term from the two ends, and `isCoherent_X₃_of_shortExact` gives coherence of the quotient from the first two terms. The kernel and short exact sequence results are transported through the predicate comparison; the image is finite type as a quotient and coherent as a finite-type submodule of the target. The cokernel then follows from the short exact sequence starting at the image. No locally Noetherian condition on the space is required.

The module docstring also announces finite direct sums and locality of coherence on the base, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperMapping/CoherenceClosure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 8 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProperMapping.isCoherentOn_of_isCoherent`, `Stacks.AlgebraicGeometry.ProperMapping.isCoherent_iff_isCoherentOn_of_coversTop`, `Stacks.AlgebraicGeometry.ProperMapping.isCoherent_of_coversTop`, `Stacks.AlgebraicGeometry.ProperMapping.isCoherent_sigma`, `Stacks.AlgebraicGeometry.ProperMapping.isFiniteType_kernel_of_isCoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
