# Restriction of degree-one Rees elements

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesRestrictDegOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let U ⊆ V be affine opens and a a section of an ideal sheaf over V. `sheafRestrict_mem_ideal` puts its restriction in the ideal over U, since the latter is the image ideal under the restriction map. `reesRestrict_reesDegOne` says that restricting the degree-one Rees element of a gives the degree-one element of the restriction of a. In the polynomial model this is the coefficientwise map applied to the monomial of degree one.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesRestrictDegOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
