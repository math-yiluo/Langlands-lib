# Finite relations and coherence on a basis

Module `StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType.Basis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with finite wide pullbacks, `isFiniteType_over_of_isFiniteType_over` transports finite type of M on the slice over U to the slice over V along V ⟶ U, using the equivalence between the iterated slice and the single slice.

For a sheaf of modules M over a ringed space, assume a family of opens forms a neighbourhood basis at every point and that all kernels of maps from finite free sheaves to M|_V are of finite type on its members V. `isFiniteType_kernel_free_of_basis` proves the same kernel condition on every open U; `isCoherent_of_basis` then gives coherence (`SheafOfModules.IsCoherent`) when M itself is of finite type. `isFiniteType_kernel_over_of_kernel_free` compares the restricted kernel with kernels on smaller slice sites, using exact restriction and a finite free surjection onto the transported source. Basis members give a covering family and finite type is checked on that cover.

`freeIsoUnit` identifies the structure sheaf with a rank-one free sheaf; `isFiniteType_unit` and `isQuasicoherent_unit` give its finite type and quasi-coherence, not its coherence on an arbitrary ringed space. Throughout, the space, the ring sheaf, the modules and the index types live in one universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentOfFiniteType/Basis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
