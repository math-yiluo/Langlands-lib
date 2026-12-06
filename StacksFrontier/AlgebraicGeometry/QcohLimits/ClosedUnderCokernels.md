# Closure of quasi-coherent modules under cokernels

Module `StacksFrontier.AlgebraicGeometry.QcohLimits.ClosedUnderCokernels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme `X`, `isClosedUnderCokernels_isQuasicoherent` records closure of quasi-coherent 𝒪_X-modules under cokernels in the ambient category of sheaves of modules. The usual cokernel of a morphism between quasi-coherent modules is quasi-coherent by `isQuasicoherent_cokernel`. Any other cokernel is canonically isomorphic to it by the universal property, so has the same quasi-coherence property.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohLimits/ClosedUnderCokernels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
