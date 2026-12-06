# Affine coordinates in a polynomial Proj chart

Module `StacksFrontier.AlgebraicGeometry.ProjPolyChart.Away`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Tᵢ be one of the coordinates of a polynomial ring in n+1 variables over a commutative ring R. `chartEquiv` identifies the homogeneous degree-zero localization at Tᵢ with the polynomial ring over R on the other n coordinates. Its forward map sends each affine variable Yⱼ to Tⱼ/Tᵢ and sends constants to constants.

The substitution Tᵢ ↦ 1 and Tⱼ ↦ Yⱼ extends to the localization because the image of Tᵢ is a unit. Restricting to the degree-zero localization gives a left inverse to `chartHom`. Surjectivity follows by writing homogeneous numerators as sums of monomials; in a monomial fraction of degree zero the denominator power is the total degree, and the resulting fraction is a product of the ratios. This concerns the degree-zero ring, not the full localization.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjPolyChart/Away.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
