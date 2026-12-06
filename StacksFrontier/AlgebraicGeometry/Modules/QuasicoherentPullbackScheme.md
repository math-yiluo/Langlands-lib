# Quasi-coherence under pullback

Module `StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an arbitrary scheme morphism f : X → Y and a quasi-coherent 𝒪_Y-module M, `Stacks.Modules.isQuasicoherent_pullback` proves that f*M is quasi-coherent. The scheme pullback is the module pullback on the underlying ringed spaces, so the general quasi-coherence theorem applies. `instIsQuasicoherentPullbackObj` supplies the same property as an instance. The induced functor between categories of quasi-coherent modules that the module docstring announces is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentPullbackScheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Modules.pullbackQcoh`, `Stacks.Modules.pullbackQcoh_comp_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
