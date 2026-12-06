# Flatness of a strict-transform scheme from its structure module

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.StrictTransformSchemeFlattening`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S and a centre I, `flat_strictTransformToBlowUp_iff` identifies flatness of the scheme strict transform over the blowup of S with relative flatness of the strict transform of 𝒪_X on the base-changed scheme. The proof compares the scheme strict transform with the blowup of X in the inverse-image centre and checks the composite to the blown-up base. The strict transform of the structure module for the identity on X is the structure module of its base change (`strictTransformSheafComapUnitIso`); the closed-immersion pushforward and the module criterion for flatness of a morphism then give the equivalence.

The existence results for a U-admissible blowup flattening the strict transform of X, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/StrictTransformSchemeFlattening.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isAdmissibleBlowup_flat_strictTransform`, `AlgebraicGeometry.exists_isAdmissibleBlowup_flat_strictTransform_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
