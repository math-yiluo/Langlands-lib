# The affine immersion of a quotient ring

Module `StacksFrontier.AlgebraicGeometry.Conormal.AffineModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal I of a commutative ring R, `quotImmersion` is the morphism Spec(R/I) → Spec R induced by the quotient homomorphism. The affine conormal-sheaf calculations discussed in the module docstring are not asserted here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Conormal/AffineModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.AffineConormal.conormalTildeIso`, `Stacks.ClosedImmersion.AffineConormal.conormalTildeIso_hom_unit_toOpen`, `Stacks.ClosedImmersion.AffineConormal.conormalΓIso`, `Stacks.ClosedImmersion.AffineConormal.conormalΓIso_unit_toOpen`, `Stacks.ClosedImmersion.AffineConormal.quotTensorEquivQuotSMul_one_tmul`, `Stacks.ClosedImmersion.AffineConormal.tildeIdealSheafIso`, `Stacks.ClosedImmersion.AffineConormal.tildeIdealSheafIso_hom_comp_idealSheafι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
