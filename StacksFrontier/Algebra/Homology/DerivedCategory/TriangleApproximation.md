# Cohomological approximation in a distinguished triangle

Module `StacksFrontier.Algebra.Homology.DerivedCategory.TriangleApproximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the first map of a distinguished triangle in the derived category, approximation in degree m means isomorphisms on cohomology above m and an epimorphism in degree m. The two theorems of the file show that this holds exactly when the third vertex is in degrees ≤ m−1 for the canonical t-structure (`IsLE (m - 1)`).

In one direction (`triangle_obj₃_isLE_of_approximation`), the cohomology exact sequence shows that the two maps adjacent to each cohomology object of the third vertex vanish from degree m onward, hence that object vanishes. In the converse direction (`approximation_of_triangle_isLE`), the vanishing of the relevant third-vertex cohomology gives epimorphy from degree m and monicity above it. The file describes the two theorems as the dual of Stacks Tag 05TC, read in the derived category. The transport of approximations along exact functors and the related bounds that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/TriangleApproximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `DerivedCategory.approximation_of_isLE_functor`, `DerivedCategory.epi_homologyMap_of_le`, `DerivedCategory.isLE_Q_obj_of_approximation`, `DerivedCategory.isLE_Q_obj_of_homologyMap_approximation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
