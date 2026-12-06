# The linear pairing of sections of a line bundle and its inverse

Module `StacksFrontier.AlgebraicGeometry.PicardBaseChange.InversePairingLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module sheaf L on a scheme X, `globalSectionsMulNegOneLinear` gives a Γ(X,𝒪_X)-linear map from Γ(X,L) ⊗ Γ(X,L⁻¹) to Γ(X,𝒪_X). Here `tensorPowerModule` names the integer tensor-power family. The construction first identifies L with its first tensor power, then applies the tensor sheafification unit, and finally evaluates the multiplication isomorphism of the two opposite powers. `globalSectionsMulNegOneLinear_tmul` identifies evaluation on a pure tensor with the existing product of sections. This constructs the pairing used in Tag 0CDX, without proving that it is an isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PicardBaseChange/InversePairingLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
