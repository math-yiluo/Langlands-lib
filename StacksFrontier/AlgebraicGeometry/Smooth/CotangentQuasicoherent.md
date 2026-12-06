# Pushforward along a scheme isomorphism

Module `StacksFrontier.AlgebraicGeometry.Smooth.CotangentQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme isomorphism w : Y ≅ Z, the pushforward on sheaves of modules along w is naturally isomorphic to pullback along its inverse (`pushforwardIsoPullbackInv`). Pullback in one direction and pullback in the other are inverse equivalences, so the inverse pullback is a right adjoint to the forward pullback. Uniqueness of right adjoints gives the comparison with pushforward. The module docstring announces quasi-coherence of the pullback of the sheaf of relative differentials and the results leading to it, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Smooth/CotangentQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Modules.isQuasicoherent_of_splitMono`, `Stacks.Modules.isQuasicoherent_pushforward_of_iso`, `Stacks.Modules.isQuasicoherent_specModules`, `Stacks.Smooth.isLocalizedModule_restrictₗ_pullbackCotangentSheaf`, `Stacks.Smooth.isQuasicoherent_pullbackCotangentSheaf`, `Stacks.Smooth.isQuasicoherent_pullbackCotangentSheaf_opens`, `Stacks.Smooth.isQuasicoherent_restrict_cotangentSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
