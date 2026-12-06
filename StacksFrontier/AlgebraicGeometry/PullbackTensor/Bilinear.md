# Pullback of bilinear maps of module sheaves

Module `StacksFrontier.AlgebraicGeometry.PullbackTensor.Bilinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X → Y` of ringed spaces and a bilinear map `β` on sections of module sheaves `A, B` with values in C, `ofBilinearSheaf` passes from the presheaf tensor product to the sheaf tensor product by adjunction. `ofBilinearSheaf_unit_tmul` computes the map on the image of `a ⊗ b` as `β(a, b)`.

`pullbackBilinearHom` composes the inverse tensor comparison `f^*A ⊗ f^*B → f^*(A ⊗ B)` with the pullback of that map. `pullbackBilinear` and `pullbackBilinearApp` read it as a bilinear operation on sections by applying it to pure tensors. `pullbackBilinear_pullbackUnit` states on `f⁻¹U` that the operation applied to the pulled-back sections from U gives the pullback of their original `β`-value. The tensor comparison computes on unit images of pure tensors, and naturality of the pullback unit gives the identity. No flatness assumption is involved.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackTensor/Bilinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 7 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.pullbackBilinearApp_add_left`, `Stacks.RingedSpace.pullbackBilinearApp_add_right`, `Stacks.RingedSpace.pullbackBilinearApp_naturality`, `Stacks.RingedSpace.pullbackBilinearApp_smul_left`, `Stacks.RingedSpace.pullbackBilinearApp_smul_right`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
