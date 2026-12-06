# Cohomology bounds and conditional additivity of Euler characteristic

Module `StacksFrontier.AlgebraicGeometry.Variety.EulerChar.ProperVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ Spec k proper over a field k, `AlgebraicGeometry.isZero_cohomologyOverField_of_affineCoverNum_le` says that `cohomologyOverField k f F n` vanishes for every quasi-coherent module F and every n at least the affine covering number `X.affineCoverNum ⊤`. Properness makes X compact and its absolute diagonal affine, so the vanishing theorem for the abelian-group cohomology `Hgroup` applies; it transfers to the k-module cohomology through `Stacks.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso`.

`eulerCharacteristic_add_of_shortExact_of_finiteDimensional'`: for a short exact sequence 0 → ℱ₁ → ℱ₂ → ℱ₃ → 0 of coherent modules on such an X, χ(ℱ₂) = χ(ℱ₁) + χ(ℱ₃), provided the cohomology of ℱ₁ and of ℱ₃ is finite-dimensional in every degree below `X.affineCoverNum ⊤`. These finiteness hypotheses are explicit; the vanishing above the bound is supplied by the first result.

The module docstring also lists the same vanishing read as a dimension; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/EulerChar/ProperVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finrank_cohomologyOverField_eq_zero_of_affineCoverNum_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
