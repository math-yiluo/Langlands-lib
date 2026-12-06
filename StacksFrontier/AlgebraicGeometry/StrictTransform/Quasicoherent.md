# Quasi-coherence of strict-transform quotients

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S`, `b : S' ⟶ S` and `E` an ideal sheaf on `S'`. `isRetrocompact_of_quasiCompact_ι`: an open with quasi-compact inclusion is retrocompact. `isClosed_exceptionalPreimage`: the inverse image of the support of `E` in `X ×_S S'` is closed. If the inclusion of its complement is quasi-compact, that complement is retrocompact (`isRetrocompact_compl_exceptionalPreimage`).

Under that hypothesis the instance `isQuasicoherent_supportedSectionsObj` gives that the sections of a quasi-coherent module supported in the inverse image form a quasi-coherent submodule (Stacks Tag 07ZP), and the instance `isQuasicoherent_sheaf` that the strict transform of a quasi-coherent `F`, a cokernel of that submodule in the pullback of `F`, is quasi-coherent. For the blowup in `I`, the instance `quasiCompact_ι_compl_support_exceptionalIdeal` says that the complement of the support of the exceptional ideal has quasi-compact inclusion: the exceptional ideal is an effective Cartier divisor, so that inclusion is affine.

The module docstring also announces a separate statement for the strict transform along a blowup; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.StrictTransform.isQuasicoherent_sheaf_blowUp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
