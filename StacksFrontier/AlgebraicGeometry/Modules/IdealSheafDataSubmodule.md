# An ideal sheaf as a submodule of the structure sheaf

Module `StacksFrontier.AlgebraicGeometry.Modules.IdealSheafDataSubmodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For I a quasi-coherent ideal sheaf on a scheme X, given as `X.IdealSheafData`, and i : Z ⟶ X the closed immersion of the subscheme it cuts out, `unitSubmodule` realizes I ⊆ 𝒪_X as the sectionwise kernel of 𝒪_X ⟶ i_*𝒪_Z. `unitSubmodule_obj_affine` identifies its sections on each affine open U with the ideal I(U): the closed-subscheme map on sections has exactly that kernel. `unitSubmodule_isQuasicoherent` transfers quasi-coherence from the categorical kernel along the comparison between it and the embedded kernel.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/IdealSheafDataSubmodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
