# The derived associated-sheaf functor is triangulated

Module `StacksFrontier.AlgebraicGeometry.DerivedTilde`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and chosen derived categories of R-modules and sheaves of modules on Spec R, `derivedTilde_isTriangulated` proves that the derived associated-sheaf functor is triangulated. Its composite with the inclusion of the quasi-coherent-cohomology subcategory agrees with the derived functor of the exact associated-sheaf functor, so triangulatedness follows through that inclusion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTilde.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
