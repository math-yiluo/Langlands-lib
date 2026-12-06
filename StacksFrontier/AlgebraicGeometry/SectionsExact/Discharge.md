# Sections cohomology as a derived delta functor

Module `StacksFrontier.AlgebraicGeometry.SectionsExact.Discharge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Under the products, sheafification, enough-injectives and derived-category hypotheses of the file, `Stacks.CohomologyVanishing.isCohomologyDeltaFunctor_rightDerived` makes the `ℕ`-indexed right derived δ-functor of the sections functor `secF R U` on an open U a cohomology δ-functor (`IsCohomologyDeltaFunctor`). Its degree-zero part is identified with `Γ(U, -)` by left exactness of sections, and each positive-degree part is by definition the cohomology functor `Hⁿ(U, -)`, so there the identification is the identity. This gives the long exact cohomology sequence over U, not a vanishing criterion. The module docstring also announces a vanishing result for higher cohomology (Tag 01EW) deduced from it; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionsExact/Discharge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.CohomologyVanishing.higherCohomology_isZero_of_cechGaps`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
