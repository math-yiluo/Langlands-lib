# The projection-formula comparison map

Module `StacksFrontier.AlgebraicGeometry.Duality.AffineProjectionFormula`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism of schemes h : T → S, a sheaf of modules G on T and a sheaf of modules H on S, `projectionFormulaMap` is the morphism h_*G ⊗_{𝒪_S} H → h_*(G ⊗_{𝒪_T} h^*H). It is the adjoint transpose of the pullback–tensor comparison of Tag 01CD followed by the counit h^*h_*G → G in the first factor. `projectionFormulaMap_eq` identifies it with the abstract comparison `adjunctionTensorMap` of an imported file, and `projectionFormulaMap_natural` (with its `_assoc` form) gives naturality in both arguments.

`projectionFormulaIso` packages this map as an isomorphism when the map is already known to be invertible (an `IsIso` instance argument); its forward map is unchanged (`projectionFormulaIso_hom`). No affineness assumption is needed to define the comparison. Invertibility for an affine morphism and quasi-coherent modules (Tag 0FZE), which the module title announces, is not proved in this file, and neither is the identification of the map's composite with the tensorized unit that the module docstring lists.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/AffineProjectionFormula.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 6 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjectionFormula.adjunctionTensorMap_unit_comp`, `Stacks.AlgebraicGeometry.ProjectionFormula.projectionFormulaIso_hom_natural`, `Stacks.AlgebraicGeometry.ProjectionFormula.projectionFormulaIso_hom_natural_assoc`, `Stacks.AlgebraicGeometry.ProjectionFormula.projectionFormulaMap_natural_unit`, `Stacks.AlgebraicGeometry.ProjectionFormula.projectionFormulaMap_natural_unit_eval`, `Stacks.AlgebraicGeometry.ProjectionFormula.tensorSheaf_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
