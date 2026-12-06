# The maximal ideal in an integral algebra

Module `StacksFrontier.RingTheory.Ideal.JacobsonIntegral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`map_maximalIdeal_le_jacobson`: for an integral algebra T over a commutative local ring R with maximal ideal 𝔪, the extended ideal `𝔪T` lies in the Jacobson radical of T. Each maximal ideal of T contracts to a maximal ideal of R, by integrality, hence to 𝔪, so it contains `𝔪T`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/JacobsonIntegral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
