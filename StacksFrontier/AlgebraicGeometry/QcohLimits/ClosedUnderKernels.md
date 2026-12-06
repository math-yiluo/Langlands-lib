# Closure of quasi-coherent modules under kernels

Module `StacksFrontier.AlgebraicGeometry.QcohLimits.ClosedUnderKernels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme `X`, `isClosedUnderKernels_isQuasicoherent` records closure of quasi-coherent 𝒪_X-modules under kernels in the ambient category of sheaves of modules. The usual kernel is quasi-coherent by `isQuasicoherent_kernel`. Uniqueness of the limit cone point up to isomorphism transfers quasi-coherence to any kernel of the same map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohLimits/ClosedUnderKernels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
