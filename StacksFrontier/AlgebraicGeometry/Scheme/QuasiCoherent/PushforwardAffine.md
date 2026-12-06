# Quasi-coherence under affine pushforward

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.PushforwardAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism q : P → Z, the pushforward of any quasi-coherent module on P is quasi-coherent on Z (`Stacks.Modules.isQuasicoherent_pushforward_of_isAffineHom`, with quasi-coherence of the module as an explicit argument). It restates a result proved elsewhere in the library. The instance `Stacks.Modules.isQuasicoherent_pushforwardStructureSheaf` applies it to the structure sheaf of P. The condition is on q, not that the source scheme alone be affine.

The module docstring also announces the case of two affine schemes and a comparison of pushforward with restriction to an open; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/PushforwardAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Modules.isQuasicoherent_pushforward_of_isAffine`, `Stacks.Modules.pushforwardRestrictFunctorIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
