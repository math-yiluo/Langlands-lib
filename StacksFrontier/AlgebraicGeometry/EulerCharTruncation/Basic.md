# Euler characteristic and line-bundle degree when higher cohomology vanishes

Module `StacksFrontier.AlgebraicGeometry.EulerCharTruncation.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If Hᵐ(X,F) over k vanishes for m ≥ 2, `finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero` reduces the alternating finrank sum to h⁰(F) − h¹(F): only degrees 0 and 1 can contribute. For F coherent and the structural morphism proper, `eulerCharacteristic_eq_sub_of_isZero` gives this formula for the Euler characteristic.

For an invertible module L on a proper scheme of dimension at most one, `invertibleCurveDegree_eq_sub_of_isZero` applies the same calculation to L and 𝒪_X. It gives the degree as (h⁰(L) − h¹(L)) − (h⁰(𝒪_X) − h¹(𝒪_X)). Vanishing in degrees at least 2 is an explicit input for both modules.

The inequality χ(X, ℱ) ≤ h⁰(ℱ) announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EulerCharTruncation/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.eulerCharacteristic_le_finrank_cohomologyOverField_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
